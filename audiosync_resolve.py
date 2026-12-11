import os
import re
import sys
import uuid
import json
import unicodedata
import threading
import subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
import xml.etree.ElementTree as ET
from xml.dom import minidom
import tkinter as tk
from tkinter import ttk, filedialog, messagebox

import numpy as np
from scipy.signal import fftconvolve
from scipy.ndimage import uniform_filter1d

# Cấu hình DSP: lấy mẫu 8000Hz, gộp mỗi 16 mẫu -> Envelope 500Hz (2ms / mẫu)
RAW_SR = 8000
HOP = 16
ENV_SR = RAW_SR // HOP  # 500 Hz

# Chuẩn thời gian nội bộ của Adobe Premiere Pro (1 giây = 254,016,000,000 ticks)
PPRO_TICKS_PER_SEC = 254016000000

VIDEO_EXTS = {".mp4", ".mov", ".mxf", ".mkv", ".avi", ".mts", ".m2ts"}
AUDIO_EXTS = {".wav", ".mp3", ".m4a", ".aac", ".flac", ".aif", ".aiff"}
MEDIA_EXTS = VIDEO_EXTS | AUDIO_EXTS

DRIFT_CACHE_FOLDER = "_DriftFixed_Audio"
WIN_NO_WINDOW = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0


def _resolve_bundled_bin(name: str) -> str:
    """Tự động tìm ffmpeg/ffprobe được nhúng trong file .exe hoặc cài trên máy."""
    exe = f"{name}.exe" if sys.platform == "win32" else name
    if hasattr(sys, "_MEIPASS"):
        p = Path(sys._MEIPASS) / exe
        if p.is_file():
            return str(p)
    beside = Path(sys.executable).resolve().parent / exe
    if beside.is_file():
        return str(beside)
    return name


FFMPEG_BIN = _resolve_bundled_bin("ffmpeg")
FFPROBE_BIN = _resolve_bundled_bin("ffprobe")

FPS_PRESETS = {
    "23.976": (24, "TRUE", 24000.0 / 1001.0),
    "24":     (24, "FALSE", 24.0),
    "25":     (25, "FALSE", 25.0),
    "29.97":  (30, "TRUE", 30000.0 / 1001.0),
    "30":     (30, "FALSE", 30.0),
    "50":     (50, "FALSE", 50.0),
    "59.94":  (60, "TRUE", 60000.0 / 1001.0),
    "60":     (60, "FALSE", 60.0),
}

NLE_TARGETS = {
    "Xuất cả 2 file: DaVinci Resolve + Adobe Premiere Pro": "both",
    "Chỉ xuất cho Adobe Premiere Pro (.xml chuẩn Premiere)": "premiere",
    "Chỉ xuất cho DaVinci Resolve (.xml chuẩn Resolve)": "resolve",
}

DRIFT_MODES = {
    "Auto: Micro-Cut Video + Resample WAV (Khuyên dùng)": "microcut",
    "Time Remap XML cho Video + Resample WAV": "timeremap",
    "Chỉ đo & báo cáo độ trôi (Không can thiệp clip)": "report_only",
}

SCRATCH_MUTE_MODES = {
    "Mute Track + Disable Clip (Resolve: D / Premiere: Shift+E)": "mute_and_disable",
    "Chỉ Mute đầu Track (Giữ Clip sáng bình thường)": "mute_track_only",
    "Loại bỏ hẳn Scratch Audio khỏi Timeline": "strip_scratch",
}

# Cấu hình phân tầng thứ tự Track & Màu Clip riêng cho DaVinci Resolve và Premiere Pro
ROLE_DEFS = {
    "MIXER": {
        "label": "Mixer / Soundboard",
        "v_prio": None,
        "a_prio": 10,
        "v_color_res": None,
        "a_color_res": "Green",
        "v_color_ppro": None,
        "a_color_ppro": "Forest",
        "default_audio": "clean",
    },
    "LAV": {
        "label": "Mic cài áo / Wireless",
        "v_prio": None,
        "a_prio": 20,
        "v_color_res": None,
        "a_color_res": "Teal",
        "v_color_ppro": None,
        "a_color_ppro": "Caribbean",
        "default_audio": "clean",
    },
    "AMBIENT_REC": {
        "label": "Recorder / Boom / Ambient",
        "v_prio": None,
        "a_prio": 30,
        "v_color_res": None,
        "a_color_res": "Purple",
        "v_color_ppro": None,
        "a_color_ppro": "Lavender",
        "default_audio": "clean",
    },
    "CAM_MAIN": {
        "label": "Máy quay chính (Cam A)",
        "v_prio": 10,
        "a_prio": 80,
        "v_color_res": "Blue",
        "a_color_res": "Tan",
        "v_color_ppro": "Cerulean",
        "a_color_ppro": "Tan",
        "default_audio": "mute",
    },
    "CAM_SUB": {
        "label": "Máy quay phụ (Cam B/C)",
        "v_prio": 20,
        "a_prio": 85,
        "v_color_res": "Orange",
        "a_color_res": "Tan",
        "v_color_ppro": "Mango",
        "a_color_ppro": "Tan",
        "default_audio": "mute",
    },
    "DRONE": {
        "label": "Flycam / B-Roll không tiếng",
        "v_prio": 30,
        "a_prio": 88,
        "v_color_res": "Yellow",
        "a_color_res": "Tan",
        "v_color_ppro": "Yellow",
        "a_color_ppro": "Tan",
        "default_audio": "strip",
    },
}

AUDIO_STATE_LABELS = {
    "clean": "Giữ tiếng (Clean)",
    "mute":  "Mute Scratch (Tắt tiếng)",
    "strip": "Bỏ Audio khỏi XML",
}


def strip_vn_accents(text: str) -> str:
    """Chuyển tiếng Việt có dấu thành không dấu để nhận diện tên thư mục chính xác."""
    text = text.replace("đ", "d").replace("Đ", "D")
    nfkd = unicodedata.normalize("NFKD", text)
    return "".join(ch for ch in nfkd if not unicodedata.combining(ch))


def classify_device_folder(folder_name: str, has_video_files: bool) -> tuple:
    """Tự động nhận diện vai trò thiết bị và trạng thái Audio dựa trên tên thư mục & loại file."""
    clean_ascii = strip_vn_accents(folder_name).lower()
    slug = re.sub(r"[^a-z0-9]+", "_", clean_ascii).strip("_")
    tokens = set(slug.split("_")) if slug else set()

    if not has_video_files:
        mixer_tokens = {"mixer", "mix", "soundboard", "board", "console", "line", "lineout", "pa", "foh", "banmix"}
        mixer_phrases = ("ban_mix", "line_out", "line_in", "master_audio", "main_audio", "am_thanh_ban")
        if (tokens & mixer_tokens) or any(p in slug for p in mixer_phrases):
            return "MIXER", "clean"

        lav_tokens = {
            "lav", "lavalier", "caiao", "dji", "rode", "hollyland", "lark",
            "saramonic", "sennheiser", "wireless", "tx", "tx1", "tx2", "rx",
            "mc", "host", "speaker", "lapel", "bodypack", "interview"
        }
        lav_phrases = (
            "cai_ao", "khong_day", "chu_re", "co_dau", "phat_bieu",
            "mic_1", "mic_2", "mic_3", "mic_4", "mic_a", "mic_b"
        )
        ambient_hint = {"boom", "ambient", "ambience", "room", "crowd", "shotgun"}
        if (tokens & lav_tokens) or any(p in slug for p in lav_phrases) or ("mic" in tokens and not (tokens & ambient_hint)):
            return "LAV", "clean"

        return "AMBIENT_REC", "clean"

    drone_tokens = {"drone", "flycam", "mavic", "air3", "mini3", "mini4", "fpv", "inspire"}
    if tokens & drone_tokens:
        return "DRONE", "strip"

    clean_cam_tokens = {"clean", "xlr", "nomute", "giutieng"}
    clean_cam_phrases = ("clean_audio", "keep_audio", "khong_mute", "giu_tieng")
    cam_audio_state = "clean" if ((tokens & clean_cam_tokens) or any(p in slug for p in clean_cam_phrases)) else "mute"

    main_cam_tokens = {"cama", "cam1", "maya", "may1", "main", "primary", "wide", "chinh", "toan", "center"}
    main_cam_phrases = (
        "cam_a", "cam_01", "cam_1", "may_a", "may_01", "may_1",
        "may_chinh", "goc_toan", "goc_chinh", "a_cam"
    )
    sub_explicit = (
        bool(tokens & {"camb", "camc", "camd", "cam2", "cam3", "cam4", "mayb", "mayc", "may2", "may3", "phu", "gimbal", "ronin", "close", "can"})
        or any(p in slug for p in ("cam_b", "cam_c", "cam_d", "cam_2", "cam_3", "cam_02", "cam_03", "may_b", "may_c", "may_2", "may_3", "may_phu", "goc_can"))
    )

    if not sub_explicit and ((tokens & main_cam_tokens) or any(p in slug for p in main_cam_phrases)):
        return "CAM_MAIN", cam_audio_state

    return "CAM_SUB", cam_audio_state


def probe_media(path: Path) -> dict:
    """Đọc thông số video/audio từ ffprobe và khử phần dư thời lượng AAC chống sọc chéo Premiere."""
    cmd = [
        FFPROBE_BIN, "-v", "error",
        "-show_entries", "format=duration:stream=codec_type,width,height,r_frame_rate,channels,sample_rate,duration",
        "-of", "json", str(path)
    ]
    proc = subprocess.run(
        cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        text=True, encoding="utf-8", errors="replace",
        creationflags=WIN_NO_WINDOW
    )
    info = {
        "path": path,
        "duration": 0.0,
        "has_video": False,
        "has_audio": False,
        "width": 1920,
        "height": 1080,
        "fps": 0.0,
        "channels": 2,
        "sample_rate": 48000,
    }
    if proc.returncode != 0 or not proc.stdout.strip():
        return info

    data = json.loads(proc.stdout)
    fmt_dur = float(data.get("format", {}).get("duration") or 0.0)
    vid_dur = 0.0
    aud_dur = 0.0

    is_audio_ext = path.suffix.lower() in AUDIO_EXTS
    for st in data.get("streams", []):
        ctype = st.get("codec_type")
        st_dur = float(st.get("duration") or 0.0)
        if ctype == "video" and not is_audio_ext and not info["has_video"]:
            info["has_video"] = True
            info["width"] = int(st.get("width") or 1920)
            info["height"] = int(st.get("height") or 1080)
            if st_dur > 0.0:
                vid_dur = st_dur
            r_fps = st.get("r_frame_rate", "0/1")
            if "/" in r_fps:
                n, d = r_fps.split("/", 1)
                if float(d) > 0:
                    info["fps"] = float(n) / float(d)
        elif ctype == "audio" and not info["has_audio"]:
            info["has_audio"] = True
            info["channels"] = max(1, int(st.get("channels") or 2))
            info["sample_rate"] = int(st.get("sample_rate") or 48000)
            if st_dur > 0.0:
                aud_dur = st_dur

    # Lấy min(vid_dur, aud_dur) để tránh lỗi sọc chéo (Zebra Lines) 1 frame cuối trong Premiere Pro
    if info["has_video"] and vid_dur > 0.5:
        if info["has_audio"] and aud_dur > 0.5:
            info["duration"] = min(vid_dur, aud_dur)
        else:
            info["duration"] = vid_dur
    elif aud_dur > 0.5:
        info["duration"] = aud_dur
    else:
        info["duration"] = fmt_dur

    return info


def extract_envelopes(path: Path, has_audio: bool):
    """Trích xuất đường bao gai âm thanh (onset_env) và năng lượng mượt (rms_env) ở 500Hz."""
    if not has_audio:
        return None, None

    cmd = [
        FFMPEG_BIN, "-v", "error", "-nostdin",
        "-i", str(path),
        "-vn", "-ac", "1", "-ar", str(RAW_SR),
        "-af", "highpass=f=200,lowpass=f=3400",
        "-f", "f32le", "pipe:1"
    ]
    proc = subprocess.run(
        cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        creationflags=WIN_NO_WINDOW
    )
    if proc.returncode != 0 or not proc.stdout:
        return None, None

    samples = np.frombuffer(proc.stdout, dtype=np.float32)
    n_chunks = len(samples) // HOP
    if n_chunks < ENV_SR:
        return None, None

    chunks = samples[:n_chunks * HOP].reshape(n_chunks, HOP)
    rms = np.sqrt(np.mean(chunks * chunks, axis=1) + 1e-12)

    med = float(np.median(rms)) + 1e-9
    log_env = np.log1p((rms / med) * 10.0).astype(np.float32)
    onset = (log_env - uniform_filter1d(log_env, size=max(3, ENV_SR // 2))).astype(np.float32)
    return onset, log_env


def parabolic_peak_index(arr: np.ndarray, idx: int) -> float:
    """Nội suy Parabol dưới mẫu đạt độ mịn ~0.2ms."""
    if 0 < idx < len(arr) - 1:
        y0 = float(arr[idx - 1])
        y1 = float(arr[idx])
        y2 = float(arr[idx + 1])
        denom = y0 - 2.0 * y1 + y2
        if abs(denom) > 1e-12:
            delta = 0.5 * (y0 - y2) / denom
            if -1.0 <= delta <= 1.0:
                return float(idx) + delta
    return float(idx)


def match_clip_to_master(master_env: np.ndarray, master_csum: np.ndarray,
                         clip_env: np.ndarray, z_threshold: float):
    """So khớp toàn cục Normalized FFT Cross-Correlation có nội suy dưới mẫu."""
    n_len = len(master_env)
    l_len = len(clip_env)
    if n_len < ENV_SR or l_len < ENV_SR:
        return None, 0.0, 0.0

    corr = fftconvolve(master_env, clip_env[::-1], mode="full")
    offsets = np.arange(n_len + l_len - 1) - (l_len - 1)

    m_start = np.maximum(0, offsets)
    m_end = np.minimum(n_len, offsets + l_len)
    c_start = np.maximum(0, -offsets)
    c_end = np.minimum(l_len, n_len - offsets)
    ov_len = m_end - m_start

    min_ov = max(int(1.2 * ENV_SR), min(int(3.0 * ENV_SR), l_len // 2))
    valid = ov_len >= min_ov
    if not np.any(valid):
        return None, 0.0, 0.0

    clip_csum = np.concatenate(([0.0], np.cumsum(clip_env.astype(np.float64) ** 2)))
    m_energy = master_csum[m_end] - master_csum[m_start]
    c_energy = clip_csum[c_end] - clip_csum[c_start]
    denom = np.sqrt(m_energy * c_energy) + 1e-9

    ncc = np.where(valid, corr / denom, -2.0)
    best_idx = int(np.argmax(ncc))
    best_ncc = float(ncc[best_idx])

    valid_scores = ncc[valid]
    mean_val = float(np.mean(valid_scores))
    std_val = float(np.std(valid_scores)) + 1e-9
    z_score = (best_ncc - mean_val) / std_val

    refined_idx = parabolic_peak_index(ncc, best_idx)
    exact_offset_samples = float(offsets[best_idx]) + (refined_idx - float(best_idx))
    offset_sec = exact_offset_samples / ENV_SR

    is_synced = (z_score >= z_threshold) and (best_ncc >= 0.16)
    return (offset_sec if is_synced else None), z_score, best_ncc


def local_window_match(master_slice: np.ndarray, win_env: np.ndarray):
    """So khớp cục bộ cửa sổ 45s trên vùng tìm kiếm hẹp của Master."""
    m_len = len(master_slice)
    w_len = len(win_env)
    if m_len - w_len < ENV_SR or w_len < ENV_SR:
        return None, 0.0, 0.0

    c_energy = float(np.sum(win_env.astype(np.float64) ** 2))
    if c_energy < 1e-6:
        return None, 0.0, 0.0

    corr = fftconvolve(master_slice, win_env[::-1], mode="valid")
    m_csum = np.concatenate(([0.0], np.cumsum(master_slice.astype(np.float64) ** 2)))
    m_energy = m_csum[w_len:] - m_csum[:-w_len]

    ncc = corr / (np.sqrt(np.maximum(0.0, m_energy) * c_energy) + 1e-9)
    best_k = int(np.argmax(ncc))
    best_ncc = float(ncc[best_k])

    mean_val = float(np.mean(ncc))
    std_val = float(np.std(ncc)) + 1e-9
    z_score = (best_ncc - mean_val) / std_val

    refined_k = parabolic_peak_index(ncc, best_k)
    return refined_k, z_score, best_ncc


def fit_drift_ransac(t_arr: np.ndarray, off_arr: np.ndarray, z_arr: np.ndarray):
    """Hồi quy tuyến tính kháng nhiễu RANSAC tìm hệ số trôi xung nhịp (ppm)."""
    k_pts = len(t_arr)
    if k_pts < 4:
        return None

    total_span = float(t_arr[-1] - t_arr[0])
    if total_span < 120.0:
        return None

    min_pair_span = max(90.0, 0.25 * total_span)
    inlier_tol = 0.016
    max_slope = 0.0025

    best_inliers = None
    best_count = -1
    best_err = 1e9

    for i in range(k_pts - 1):
        for j in range(i + 1, k_pts):
            dt = float(t_arr[j] - t_arr[i])
            if dt < min_pair_span:
                continue
            slope = float(off_arr[j] - off_arr[i]) / dt
            if abs(slope) > max_slope:
                continue
            off0 = float(off_arr[i]) - slope * float(t_arr[i])
            residuals = np.abs(off_arr - (off0 + slope * t_arr))
            mask = residuals <= inlier_tol
            cnt = int(np.sum(mask))
            if cnt > best_count:
                best_count = cnt
                best_inliers = mask
                best_err = float(np.mean(residuals[mask]))
            elif cnt == best_count and cnt > 0:
                err = float(np.mean(residuals[mask]))
                if err < best_err:
                    best_inliers = mask
                    best_err = err

    min_required = max(4, int(0.4 * k_pts))
    if best_inliers is None or best_count < min_required:
        return None

    t_in = t_arr[best_inliers]
    off_in = off_arr[best_inliers]
    z_in = np.maximum(1.0, z_arr[best_inliers])

    if float(t_in[-1] - t_in[0]) < 120.0:
        return None

    slope_ref, off0_ref = np.polyfit(t_in, off_in, 1, w=z_in)
    med_res_ms = float(np.median(np.abs(off_in - (off0_ref + slope_ref * t_in)))) * 1000.0

    return {
        "offset_0": float(off0_ref),
        "drift_slope": float(slope_ref),
        "inliers": best_count,
        "total_windows": k_pts,
        "residual_ms": med_res_ms,
    }


def analyze_clip_sync_and_drift(master_env: np.ndarray, master_csum: np.ndarray,
                                clip_env: np.ndarray, clip_rms: np.ndarray,
                                z_threshold: float, min_drift_dur_sec: float):
    """Phân tích vị trí Sync và hệ số Clock Drift cho cả clip ngắn lẫn clip quay dài."""
    clip_dur_sec = len(clip_env) / ENV_SR

    if clip_dur_sec < min_drift_dur_sec:
        off_sec, z_val, ncc_val = match_clip_to_master(master_env, master_csum, clip_env, z_threshold)
        return {
            "synced": off_sec is not None,
            "offset_sec": off_sec if off_sec is not None else 0.0,
            "z_score": z_val,
            "ncc": ncc_val,
            "drift_slope": 0.0,
            "inliers": 0,
            "total_windows": 1,
            "residual_ms": 0.0,
        }

    anchor_len = min(len(clip_env), int(60.0 * ENV_SR))
    best_anchor = None

    for fr in (0.10, 0.35, 0.60, 0.85):
        max_start = max(0, len(clip_env) - anchor_len)
        s_idx = int(round(fr * max_start))
        sub_env = clip_env[s_idx:s_idx + anchor_len]
        m_off, z_val, ncc_val = match_clip_to_master(master_env, master_csum, sub_env, z_threshold)
        if m_off is not None:
            t_start = s_idx / ENV_SR
            base_off = m_off - t_start
            t_center = t_start + (anchor_len / ENV_SR) * 0.5
            if best_anchor is None or z_val > best_anchor[0]:
                best_anchor = (z_val, ncc_val, base_off, t_center)

    if best_anchor is None:
        g_off, g_z, g_ncc = match_clip_to_master(master_env, master_csum, clip_env, z_threshold)
        if g_off is None:
            return {
                "synced": False, "offset_sec": 0.0, "z_score": g_z, "ncc": g_ncc,
                "drift_slope": 0.0, "inliers": 0, "total_windows": 0, "residual_ms": 0.0
            }
        best_anchor = (g_z, g_ncc, g_off, clip_dur_sec * 0.5)

    anchor_z, anchor_ncc, anchor_base_off, anchor_center_sec = best_anchor

    win_sec = 45.0
    win_len = int(win_sec * ENV_SR)
    if len(clip_env) < win_len * 2:
        return {
            "synced": True, "offset_sec": anchor_base_off, "z_score": anchor_z, "ncc": anchor_ncc,
            "drift_slope": 0.0, "inliers": 1, "total_windows": 1, "residual_ms": 0.0
        }

    step_sec = max(20.0, min(60.0, (clip_dur_sec - win_sec) / 45.0))
    step_len = max(ENV_SR, int(round(step_sec * ENV_SR)))

    rms_median = float(np.median(clip_rms)) if clip_rms is not None else 1.0
    t_list, off_list, z_list = [], [], []

    for c_s in range(0, len(clip_env) - win_len + 1, step_len):
        if clip_rms is not None:
            if float(np.mean(clip_rms[c_s:c_s + win_len])) < 0.15 * rms_median:
                continue

        t_win_start = c_s / ENV_SR
        t_center = t_win_start + win_sec * 0.5

        expected_m_s = int(round((anchor_base_off + t_win_start) * ENV_SR))
        margin = int(round((2.5 + 0.002 * abs(t_center - anchor_center_sec)) * ENV_SR))

        reg_s = max(0, expected_m_s - margin)
        reg_e = min(len(master_env), expected_m_s + win_len + margin)
        if reg_e - reg_s < win_len + ENV_SR:
            continue

        win_slice = clip_env[c_s:c_s + win_len]
        master_slice = master_env[reg_s:reg_e]
        refined_k, loc_z, loc_ncc = local_window_match(master_slice, win_slice)

        if refined_k is not None and loc_z >= 5.0 and loc_ncc >= 0.16:
            m_matched_sec = (reg_s + refined_k) / ENV_SR
            off_i = m_matched_sec - t_win_start
            t_list.append(t_center)
            off_list.append(off_i)
            z_list.append(loc_z)

    if len(t_list) >= 4:
        ransac_res = fit_drift_ransac(
            np.array(t_list, dtype=np.float64),
            np.array(off_list, dtype=np.float64),
            np.array(z_list, dtype=np.float64)
        )
        if ransac_res is not None:
            return {
                "synced": True,
                "offset_sec": ransac_res["offset_0"],
                "z_score": anchor_z,
                "ncc": anchor_ncc,
                "drift_slope": ransac_res["drift_slope"],
                "inliers": ransac_res["inliers"],
                "total_windows": ransac_res["total_windows"],
                "residual_ms": ransac_res["residual_ms"],
            }

    return {
        "synced": True,
        "offset_sec": anchor_base_off,
        "z_score": anchor_z,
        "ncc": anchor_ncc,
        "drift_slope": 0.0,
        "inliers": len(t_list),
        "total_windows": len(t_list),
        "residual_ms": 0.0,
    }


def resample_audio_drift_wav(src_path: Path, out_wav: Path, meta: dict, drift_slope: float) -> bool:
    """Streaming Float64 Catmull-Rom Cubic Resampler xuất WAV 24-bit chuẩn nhịp."""
    out_wav.parent.mkdir(parents=True, exist_ok=True)
    stretch = 1.0 + drift_slope
    channels = max(1, min(8, int(meta.get("channels") or 2)))
    sr = int(meta.get("sample_rate") or 48000)
    if sr not in (44100, 48000, 88200, 96000):
        sr = 48000

    dec_cmd = [
        FFMPEG_BIN, "-v", "error", "-nostdin",
        "-i", str(src_path),
        "-vn", "-ac", str(channels), "-ar", str(sr),
        "-f", "f32le", "pipe:1"
    ]
    enc_cmd = [
        FFMPEG_BIN, "-v", "error", "-y",
        "-f", "f32le", "-ar", str(sr), "-ac", str(channels),
        "-i", "pipe:0",
        "-c:a", "pcm_s24le", str(out_wav)
    ]

    dec_proc = subprocess.Popen(dec_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=WIN_NO_WINDOW)
    enc_proc = subprocess.Popen(enc_cmd, stdin=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=WIN_NO_WINDOW)

    chunk_frames = 240000
    bytes_per_frame = 4 * channels
    read_size = chunk_frames * bytes_per_frame

    buf = None
    global_offset = 0
    total_in_frames = 0
    out_m = 0

    def interpolate_available(is_eof: bool):
        nonlocal buf, global_offset, out_m
        if buf is None or len(buf) < 4:
            return

        if is_eof:
            max_x = float(max(0, total_in_frames - 1))
            m_end = int(np.floor(max_x * stretch)) + 1
        else:
            safe_upper_x = float(global_offset + len(buf) - 2) - 1e-9
            if safe_upper_x <= 0.0:
                return
            m_end = int(np.floor(safe_upper_x * stretch)) + 1
            while m_end > out_m and ((m_end - 1) / stretch) >= safe_upper_x:
                m_end -= 1

        if m_end <= out_m:
            return

        m_vec = np.arange(out_m, m_end, dtype=np.float64)
        x = m_vec / stretch
        if is_eof:
            x = np.minimum(x, float(max(0, total_in_frames - 1)))

        fl_x = np.floor(x)
        idx1 = fl_x.astype(np.int64) - global_offset
        idx1 = np.clip(idx1, 1, len(buf) - 3)
        f = (x - fl_x).astype(np.float32)[:, None]

        p0 = buf[idx1 - 1]
        p1 = buf[idx1]
        p2 = buf[idx1 + 1]
        p3 = buf[idx1 + 2]

        f2 = f * f
        f3 = f2 * f
        out_chunk = 0.5 * (
            (2.0 * p1)
            + (-p0 + p2) * f
            + (2.0 * p0 - 5.0 * p1 + 4.0 * p2 - p3) * f2
            + (-p0 + 3.0 * p1 - 3.0 * p2 + p3) * f3
        )
        np.clip(out_chunk, -1.0, 1.0, out=out_chunk)
        enc_proc.stdin.write(np.ascontiguousarray(out_chunk, dtype=np.float32).tobytes())
        out_m = m_end

        if not is_eof:
            next_i1 = int(np.floor(out_m / stretch))
            drop = max(0, (next_i1 - 1) - global_offset)
            if drop > 0:
                buf = buf[drop:]
                global_offset += drop

    try:
        while True:
            raw = dec_proc.stdout.read(read_size)
            if not raw:
                break
            valid_bytes = (len(raw) // bytes_per_frame) * bytes_per_frame
            if valid_bytes == 0:
                break
            arr = np.frombuffer(raw[:valid_bytes], dtype=np.float32).reshape(-1, channels).copy()
            total_in_frames += len(arr)

            if buf is None:
                buf = np.vstack([arr[0:1], arr])
                global_offset = -1
            else:
                buf = np.vstack([buf, arr])

            interpolate_available(is_eof=False)

        if buf is not None and total_in_frames > 0:
            buf = np.vstack([buf, buf[-1:], buf[-1:]])
            interpolate_available(is_eof=True)

        enc_proc.stdin.close()
        dec_proc.wait()
        enc_proc.wait()
        return enc_proc.returncode == 0 and out_wav.is_file() and out_wav.stat().st_size > 1024
    except Exception:
        try:
            enc_proc.stdin.close()
        except Exception:
            pass
        dec_proc.kill()
        enc_proc.kill()
        return False


def build_smart_microcut_segments(meta: dict, clip_rms: np.ndarray,
                                  base_start_frame: int, seq_dur_frames: int,
                                  drift_slope: float, seq_exact_fps: float,
                                  uid_alloc) -> list:
    """Chia clip video dài thành các đoạn nối khít 100% tốc độ gốc tại khoảng lặng lấy hơi."""
    n_drifts = int(abs(round(seq_dur_frames * drift_slope)))
    if n_drifts == 0 or abs(drift_slope) < 1e-9:
        return [{
            "seg_uid": uid_alloc(),
            "meta": meta,
            "start_frame": base_start_frame,
            "end_frame": base_start_frame + seq_dur_frames,
            "in_sec": 0.0,
            "out_sec": meta["duration"],
            "speed_pct": None,
        }]

    smooth_rms = uniform_filter1d(clip_rms, size=max(3, ENV_SR // 4)) if clip_rms is not None else None
    min_edge_f = int(round(8.0 * seq_exact_fps))
    min_gap_f = int(round(5.0 * seq_exact_fps))
    search_rad_sec = min(12.0, 0.35 / max(1e-6, abs(drift_slope) * seq_exact_fps))

    cut_frames = [0]
    for k in range(n_drifts):
        ideal_f = (k + 0.5) / abs(drift_slope)
        if ideal_f <= min_edge_f or ideal_f >= (seq_dur_frames - min_edge_f):
            continue

        chosen_f = int(round(ideal_f))
        if smooth_rms is not None and len(smooth_rms) > ENV_SR:
            t_ideal = ideal_f / seq_exact_fps
            i_s = max(0, int(round((t_ideal - search_rad_sec) * ENV_SR)))
            i_e = min(len(smooth_rms), int(round((t_ideal + search_rad_sec) * ENV_SR)))
            if i_e - i_s > 5:
                quiet_idx = i_s + int(np.argmin(smooth_rms[i_s:i_e]))
                cand_f = int(round((quiet_idx / ENV_SR) * seq_exact_fps))
                if min_edge_f < cand_f < (seq_dur_frames - min_edge_f):
                    chosen_f = cand_f

        if chosen_f - cut_frames[-1] >= min_gap_f:
            cut_frames.append(chosen_f)

    cut_frames.append(seq_dur_frames)
    if len(cut_frames) <= 2:
        return [{
            "seg_uid": uid_alloc(),
            "meta": meta,
            "start_frame": base_start_frame,
            "end_frame": base_start_frame + seq_dur_frames,
            "in_sec": 0.0,
            "out_sec": meta["duration"],
            "speed_pct": None,
        }]

    m_segs = len(cut_frames) - 1
    deltas = []
    for j in range(m_segs):
        mid_f = 0.5 * (cut_frames[j] + cut_frames[j + 1])
        deltas.append(int(round(mid_f * drift_slope)))

    segments = []
    for j in range(m_segs):
        st_f = max(0, base_start_frame + cut_frames[j] + deltas[j])
        in_f = cut_frames[j]
        if j < m_segs - 1:
            next_st_f = max(st_f + 1, base_start_frame + cut_frames[j + 1] + deltas[j + 1])
            dur_f = next_st_f - st_f
            out_f = in_f + dur_f
            if out_f > seq_dur_frames:
                out_f = seq_dur_frames
                dur_f = max(1, out_f - in_f)
            end_f = st_f + dur_f
        else:
            out_f = seq_dur_frames
            dur_f = max(1, out_f - in_f)
            end_f = st_f + dur_f

        in_sec = in_f / seq_exact_fps
        out_sec = min(meta["duration"], out_f / seq_exact_fps)

        segments.append({
            "seg_uid": uid_alloc(),
            "meta": meta,
            "start_frame": st_f,
            "end_frame": end_f,
            "in_sec": in_sec,
            "out_sec": out_sec,
            "speed_pct": None,
        })

    return segments


def detect_best_fps_preset(fps_val: float) -> str:
    if fps_val <= 0:
        return "59.94"
    best_key = "59.94"
    best_diff = 999.0
    for key, (_, _, exact) in FPS_PRESETS.items():
        diff = abs(fps_val - exact)
        if diff < best_diff:
            best_diff = diff
            best_key = key
    return best_key


def path_to_fcp_url(path: Path, target_nle: str = "resolve") -> str:
    """Chuẩn hóa đường dẫn file URI cho Windows/macOS tương thích cả Premiere Pro và Resolve."""
    uri = path.resolve().as_uri()
    if uri.startswith("file:///"):
        uri = uri.replace("file:///", "file://localhost/", 1)
    if target_nle == "premiere":
        # Premiere Pro trên Windows chuẩn hóa ký tự ổ đĩa C:/ -> C%3a/
        uri = re.sub(r"^file://localhost/([A-Za-z]):/", lambda m: f"file://localhost/{m.group(1)}%3a/", uri)
    return uri


def allocate_non_overlapping_lanes(clips: list) -> list:
    """Chia clip cùng một máy vào các sub-track nếu có đoạn đè thời gian."""
    sorted_clips = sorted(clips, key=lambda c: (c["start_frame"], c["end_frame"]))
    lanes = []
    for clip in sorted_clips:
        placed = False
        for lane in lanes:
            if clip["start_frame"] >= lane[-1]["end_frame"]:
                lane.append(clip)
                placed = True
                break
        if not placed:
            lanes.append([clip])
    return lanes


def add_timeremap_filter(clipitem_el, speed_pct: float, media_type: str):
    """Gắn filter Time Remap chuẩn FCP7 XML."""
    flt = ET.SubElement(clipitem_el, "filter")
    eff = ET.SubElement(flt, "effect")
    ET.SubElement(eff, "name").text = "Time Remap"
    ET.SubElement(eff, "effectid").text = "timeremap"
    ET.SubElement(eff, "effectcategory").text = "motion"
    ET.SubElement(eff, "effecttype").text = "motion"
    ET.SubElement(eff, "mediatype").text = media_type

    p_spd = ET.SubElement(eff, "parameter")
    ET.SubElement(p_spd, "parameterid").text = "speed"
    ET.SubElement(p_spd, "name").text = "speed"
    ET.SubElement(p_spd, "valuemin").text = "-10000"
    ET.SubElement(p_spd, "valuemax").text = "10000"
    ET.SubElement(p_spd, "value").text = f"{speed_pct:.6f}"

    p_rev = ET.SubElement(eff, "parameter")
    ET.SubElement(p_rev, "parameterid").text = "reverse"
    ET.SubElement(p_rev, "name").text = "reverse"
    ET.SubElement(p_rev, "value").text = "FALSE"

    p_fb = ET.SubElement(eff, "parameter")
    ET.SubElement(p_fb, "parameterid").text = "frameblending"
    ET.SubElement(p_fb, "name").text = "frameblending"
    ET.SubElement(p_fb, "value").text = "FALSE"


def build_fcp7_xml(output_xml: Path, seq_name: str, fps_key: str,
                   seq_width: int, seq_height: int,
                   video_tracks: list, audio_tracks: list,
                   total_frames: int, target_nle: str = "resolve"):
    """
    Xuất file FCP7 XML (xmeml v4) chuyên biệt cho từng phần mềm:
    - target_nle == "premiere": Hỗ trợ gộp Stereo Track chuẩn Premiere, Mono pan-center,
      pproTicksIn/Out chống sọc chéo khác FPS, khóa Link V+A, MasterClipID và bảng màu Premiere.
    - target_nle == "resolve": Hỗ trợ Stereo 1-Track chuẩn DaVinci Resolve và bảng màu Resolve.
    """
    is_ppro = (target_nle == "premiere")
    seq_tb, seq_ntsc, seq_exact_fps = FPS_PRESETS[fps_key]

    def add_rate(parent, tb: int, ntsc_flag: str):
        r = ET.SubElement(parent, "rate")
        ET.SubElement(r, "timebase").text = str(tb)
        ET.SubElement(r, "ntsc").text = ntsc_flag

    root = ET.Element("xmeml", version="4")
    seq_attrs = {"id": "sequence-1"}
    if is_ppro:
        seq_attrs["MZ.Sequence.AudioTimeDisplayFormat"] = "200"
        seq_attrs["MZ.Sequence.PreviewFrameSizeHeight"] = str(seq_height)
        seq_attrs["MZ.Sequence.PreviewFrameSizeWidth"] = str(seq_width)
    seq = ET.SubElement(root, "sequence", **seq_attrs)
    ET.SubElement(seq, "uuid").text = str(uuid.uuid4())
    ET.SubElement(seq, "duration").text = str(max(1, total_frames))
    add_rate(seq, seq_tb, seq_ntsc)
    ET.SubElement(seq, "name").text = seq_name

    media = ET.SubElement(seq, "media")
    tc = ET.SubElement(seq, "timecode")
    add_rate(tc, seq_tb, seq_ntsc)
    ET.SubElement(tc, "string").text = "00:00:00:00"
    ET.SubElement(tc, "frame").text = "0"
    ET.SubElement(tc, "displayformat").text = "NDF"

    file_registry = {}
    defined_files = set()
    clip_counter = 1

    # Bảng gom nhóm Link V+A và Stereo L+R theo seg_uid cho Premiere Pro
    link_groups = {}
    clip_post_meta = []

    def get_file_ids(meta: dict):
        key = str(meta["path"].resolve())
        if key not in file_registry:
            idx = len(file_registry) + 1
            file_registry[key] = (f"file-{idx}", f"masterclip-{idx}")
        return file_registry[key]

    def get_clip_rate_info(meta: dict):
        if meta["has_video"] and meta.get("fps", 0.0) > 0:
            c_key = detect_best_fps_preset(meta["fps"])
        else:
            c_key = fps_key
        c_tb, c_ntsc, c_exact = FPS_PRESETS[c_key]
        return c_key, c_tb, c_ntsc, c_exact

    def attach_file_node(clipitem_el, meta: dict, file_id: str,
                         c_tb: int, c_ntsc: str, file_native_frames: int):
        if file_id in defined_files:
            ET.SubElement(clipitem_el, "file", id=file_id)
            return
        defined_files.add(file_id)

        f_el = ET.SubElement(clipitem_el, "file", id=file_id)
        ET.SubElement(f_el, "name").text = meta["path"].name
        ET.SubElement(f_el, "pathurl").text = path_to_fcp_url(meta["path"], target_nle)
        add_rate(f_el, c_tb, c_ntsc)
        ET.SubElement(f_el, "duration").text = str(max(1, file_native_frames))

        f_media = ET.SubElement(f_el, "media")
        if meta["has_video"]:
            v_el = ET.SubElement(f_media, "video")
            sc = ET.SubElement(v_el, "samplecharacteristics")
            add_rate(sc, c_tb, c_ntsc)
            ET.SubElement(sc, "width").text = str(meta["width"])
            ET.SubElement(sc, "height").text = str(meta["height"])
            ET.SubElement(sc, "anamorphic").text = "FALSE"
            ET.SubElement(sc, "pixelaspectratio").text = "square"
            ET.SubElement(sc, "fielddominance").text = "none"
        if meta["has_audio"]:
            a_el = ET.SubElement(f_media, "audio")
            sc = ET.SubElement(a_el, "samplecharacteristics")
            ET.SubElement(sc, "depth").text = "16" if is_ppro else "24"
            ET.SubElement(sc, "samplerate").text = str(meta["sample_rate"])
            ET.SubElement(a_el, "channelcount").text = str(meta["channels"])

    def create_clipitem(tr_el, c: dict, media_type: str,
                        clip_enabled: bool, color_label: str, track_note: str,
                        xml_track_idx: int, xml_clip_idx: int,
                        ppro_chan_type: str = None, audio_src_ch: int = None):
        nonlocal clip_counter
        meta = c["meta"]
        file_id, master_id = get_file_ids(meta)
        c_key, c_tb, c_ntsc, c_exact = get_clip_rate_info(meta)
        file_native_frames = max(1, int(round(meta["duration"] * c_exact)))

        st_seq_f = c["start_frame"]
        tl_seq_frames = max(1, c["end_frame"] - st_seq_f)
        spd = c.get("speed_pct")

        if spd is None:
            clip_in_f = max(0, int(round(c["in_sec"] * c_exact)))
            if c_key == fps_key:
                clip_seg_f = tl_seq_frames
                if clip_in_f + clip_seg_f > file_native_frames:
                    clip_seg_f = max(1, file_native_frames - clip_in_f)
                    tl_seq_frames = clip_seg_f
            else:
                seg_sec = tl_seq_frames / seq_exact_fps
                clip_seg_f = max(1, int(round(seg_sec * c_exact)))
                if clip_in_f + clip_seg_f > file_native_frames:
                    clip_seg_f = max(1, file_native_frames - clip_in_f)
                    tl_seq_frames = max(1, int(round((clip_seg_f / c_exact) * seq_exact_fps)))
            clip_out_f = clip_in_f + clip_seg_f
            end_seq_f = st_seq_f + tl_seq_frames
            ci_dur_f = file_native_frames
        else:
            remapped_dur = max(1, int(round(file_native_frames * (100.0 / spd))))
            clip_in_f = 0
            clip_out_f = remapped_dur
            end_seq_f = c["end_frame"]
            ci_dur_f = remapped_dur

        cid = f"clipitem-{clip_counter}"
        clip_counter += 1
        ci_attrs = {"id": cid}
        if is_ppro and ppro_chan_type:
            ci_attrs["premiereChannelType"] = ppro_chan_type

        ci = ET.SubElement(tr_el, "clipitem", **ci_attrs)
        ET.SubElement(ci, "masterclipid").text = master_id
        ET.SubElement(ci, "name").text = meta["path"].name
        ET.SubElement(ci, "enabled").text = "TRUE" if clip_enabled else "FALSE"
        ET.SubElement(ci, "duration").text = str(max(1, ci_dur_f))
        add_rate(ci, c_tb, c_ntsc)
        ET.SubElement(ci, "start").text = str(st_seq_f)
        ET.SubElement(ci, "end").text = str(end_seq_f)
        ET.SubElement(ci, "in").text = str(clip_in_f)
        ET.SubElement(ci, "out").text = str(clip_out_f)

        if is_ppro:
            ticks_in = int(round((clip_in_f / c_exact) * PPRO_TICKS_PER_SEC))
            ticks_out = int(round((clip_out_f / c_exact) * PPRO_TICKS_PER_SEC))
            ET.SubElement(ci, "pproTicksIn").text = str(ticks_in)
            ET.SubElement(ci, "pproTicksOut").text = str(ticks_out)

        if media_type == "video" and is_ppro:
            ET.SubElement(ci, "alphatype").text = "none"
            ET.SubElement(ci, "pixelaspectratio").text = "square"
            ET.SubElement(ci, "anamorphic").text = "FALSE"

        attach_file_node(ci, meta, file_id, c_tb, c_ntsc, file_native_frames)

        if media_type == "audio" and audio_src_ch is not None:
            st_el = ET.SubElement(ci, "sourcetrack")
            ET.SubElement(st_el, "mediatype").text = "audio"
            ET.SubElement(st_el, "trackindex").text = str(audio_src_ch)

        if spd is not None:
            add_timeremap_filter(ci, spd, media_type)

        uid = c.get("seg_uid")
        if is_ppro and uid is not None:
            link_groups.setdefault(uid, []).append({
                "el": ci,
                "id": cid,
                "mediatype": media_type,
                "trackindex": xml_track_idx,
                "clipindex": xml_clip_idx,
            })

        clip_post_meta.append((ci, color_label, track_note))

    # --- 1. VIDEO SECTION ---
    vid_sec = ET.SubElement(media, "video")
    v_fmt = ET.SubElement(vid_sec, "format")
    v_sc = ET.SubElement(v_fmt, "samplecharacteristics")
    add_rate(v_sc, seq_tb, seq_ntsc)
    ET.SubElement(v_sc, "width").text = str(seq_width)
    ET.SubElement(v_sc, "height").text = str(seq_height)
    ET.SubElement(v_sc, "anamorphic").text = "FALSE"
    ET.SubElement(v_sc, "pixelaspectratio").text = "square"
    ET.SubElement(v_sc, "fielddominance").text = "none"

    v_xml_track_idx = 0
    for tr_info in video_tracks:
        clips = tr_info.get("clips", [])
        if not clips:
            continue
        v_xml_track_idx += 1
        tr_el = ET.SubElement(vid_sec, "track")
        col = tr_info["color_ppro"] if is_ppro else tr_info["color_res"]
        for c_idx, c in enumerate(clips, start=1):
            create_clipitem(
                tr_el, c, "video",
                clip_enabled=tr_info.get("clip_enabled", True),
                color_label=col,
                track_note=tr_info.get("track_name", ""),
                xml_track_idx=v_xml_track_idx,
                xml_clip_idx=c_idx,
            )
        ET.SubElement(tr_el, "enabled").text = "TRUE" if tr_info.get("track_enabled", True) else "FALSE"
        ET.SubElement(tr_el, "locked").text = "FALSE"
        if tr_info.get("track_name"):
            ET.SubElement(tr_el, "MZ.TrackName").text = tr_info["track_name"]

    # --- 2. AUDIO SECTION ---
    aud_sec = ET.SubElement(media, "audio")
    if is_ppro:
        ET.SubElement(aud_sec, "numOutputChannels").text = "2"
    a_fmt = ET.SubElement(aud_sec, "format")
    a_sc = ET.SubElement(a_fmt, "samplecharacteristics")
    ET.SubElement(a_sc, "depth").text = "16" if is_ppro else "24"
    ET.SubElement(a_sc, "samplerate").text = "48000"

    if is_ppro:
        outs = ET.SubElement(aud_sec, "outputs")
        for ch_i in (1, 2):
            grp = ET.SubElement(outs, "group")
            ET.SubElement(grp, "index").text = str(ch_i)
            ET.SubElement(grp, "numchannels").text = "1"
            ET.SubElement(grp, "downmix").text = "0"
            ch_el = ET.SubElement(grp, "channel")
            ET.SubElement(ch_el, "index").text = str(ch_i)

    a_xml_track_idx = 0
    for tr_info in audio_tracks:
        clips = tr_info.get("clips", [])
        if not clips:
            continue
        col = tr_info["color_ppro"] if is_ppro else tr_info["color_res"]
        t_name = tr_info.get("track_name", "")
        t_en_str = "TRUE" if tr_info.get("track_enabled", True) else "FALSE"
        c_en = tr_info.get("clip_enabled", True)

        if not is_ppro:
            # DaVinci Resolve: 1 Track duy nhất tự nhận Stereo/Mono gọn gàng
            a_xml_track_idx += 1
            tr_el = ET.SubElement(aud_sec, "track")
            for c_idx, c in enumerate(clips, start=1):
                create_clipitem(
                    tr_el, c, "audio",
                    clip_enabled=c_en,
                    color_label=col,
                    track_note=t_name,
                    xml_track_idx=a_xml_track_idx,
                    xml_clip_idx=c_idx,
                )
            ET.SubElement(tr_el, "enabled").text = t_en_str
            ET.SubElement(tr_el, "locked").text = "FALSE"
            if t_name:
                ET.SubElement(tr_el, "MZ.TrackName").text = t_name
        else:
            # Adobe Premiere Pro: Tách luồng Stereo (cặp 2 exploded track để Premiere gộp thành 1 Stereo Track) và Mono
            stereo_clips = [c for c in clips if int(c["meta"].get("channels") or 2) >= 2]
            mono_clips = [c for c in clips if int(c["meta"].get("channels") or 2) < 2]

            if stereo_clips:
                for exp_idx, out_ch in ((0, 1), (1, 2)):
                    a_xml_track_idx += 1
                    tr_el = ET.SubElement(
                        aud_sec, "track",
                        currentExplodedTrackIndex=str(exp_idx),
                        totalExplodedTrackCount="2",
                        premiereTrackType="Stereo",
                    )
                    for c_idx, c in enumerate(stereo_clips, start=1):
                        create_clipitem(
                            tr_el, c, "audio",
                            clip_enabled=c_en,
                            color_label=col,
                            track_note=t_name,
                            xml_track_idx=a_xml_track_idx,
                            xml_clip_idx=c_idx,
                            ppro_chan_type="stereo",
                            audio_src_ch=out_ch,
                        )
                    ET.SubElement(tr_el, "enabled").text = t_en_str
                    ET.SubElement(tr_el, "locked").text = "FALSE"
                    ET.SubElement(tr_el, "outputchannelindex").text = str(out_ch)
                    if t_name:
                        ET.SubElement(tr_el, "MZ.TrackName").text = t_name

            if mono_clips:
                a_xml_track_idx += 1
                tr_el = ET.SubElement(aud_sec, "track", premiereTrackType="Standard")
                mono_title = f"{t_name} (Mono)" if (stereo_clips and t_name) else t_name
                for c_idx, c in enumerate(mono_clips, start=1):
                    create_clipitem(
                        tr_el, c, "audio",
                        clip_enabled=c_en,
                        color_label=col,
                        track_note=mono_title,
                        xml_track_idx=a_xml_track_idx,
                        xml_clip_idx=c_idx,
                        ppro_chan_type="mono",
                        audio_src_ch=1,
                    )
                ET.SubElement(tr_el, "enabled").text = t_en_str
                ET.SubElement(tr_el, "locked").text = "FALSE"
                ET.SubElement(tr_el, "outputchannelindex").text = "1"
                if mono_title:
                    ET.SubElement(tr_el, "MZ.TrackName").text = mono_title

    # --- 3. GẮN THẺ LINK V+A & STEREO L+R CHO PREMIERE PRO ---
    if is_ppro:
        for _uid, members in link_groups.items():
            if len(members) < 2:
                continue
            aud_count = sum(1 for m in members if m["mediatype"] == "audio")
            for m in members:
                el = m["el"]
                for target in members:
                    lk = ET.SubElement(el, "link")
                    ET.SubElement(lk, "linkclipref").text = target["id"]
                    ET.SubElement(lk, "mediatype").text = target["mediatype"]
                    ET.SubElement(lk, "trackindex").text = str(target["trackindex"])
                    ET.SubElement(lk, "clipindex").text = str(target["clipindex"])
                    if target["mediatype"] == "audio" and aud_count >= 2:
                        ET.SubElement(lk, "groupindex").text = "1"

    # --- 4. GẮN MÀU CLIP (LABELS) & GHI CHÚ CUỐI CLIPITEM ĐÚNG THỨ TỰ DTD ---
    for ci_el, col_lbl, note_txt in clip_post_meta:
        if col_lbl:
            lbls = ET.SubElement(ci_el, "labels")
            ET.SubElement(lbls, "label2").text = col_lbl
        if note_txt:
            cmts = ET.SubElement(ci_el, "comments")
            ET.SubElement(cmts, "mastercomment1").text = note_txt

    raw_bytes = ET.tostring(root, encoding="utf-8")
    pretty = minidom.parseString(raw_bytes).toprettyxml(indent="  ", encoding="UTF-8").decode("utf-8")
    lines = pretty.splitlines()
    lines.insert(1, "<!DOCTYPE xmeml>")
    output_xml.write_text("\n".join(lines), encoding="utf-8")


class AudioSyncResolveApp:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title("AudioSync Pro - Waveform Sync cho DaVinci Resolve & Adobe Premiere Pro")
        self.root.geometry("920x770")

        self.project_dir = tk.StringVar()
        self.master_folder = tk.StringVar()
        self.fps_choice = tk.StringVar(value="Auto")
        self.nle_target_label = tk.StringVar(value=list(NLE_TARGETS.keys())[0])
        self.z_thresh = tk.DoubleVar(value=8.0)
        self.drift_mode_label = tk.StringVar(value=list(DRIFT_MODES.keys())[0])
        self.min_drift_minutes = tk.StringVar(value="5")
        self.scratch_mode_label = tk.StringVar(value=list(SCRATCH_MUTE_MODES.keys())[0])

        self.folder_configs = {}
        self._build_ui()

    def _build_ui(self):
        pad = {"padx": 10, "pady": 4}
        frm = ttk.Frame(self.root, padding=10)
        frm.pack(fill="both", expand=True)

        ttk.Label(
            frm,
            text="1. Thư mục gốc dự án (chứa các thư mục con theo từng Bàn Mixer / Mic cài áo / Máy quay):",
            font=("Segoe UI", 10, "bold")
        ).pack(anchor="w")
        row1 = ttk.Frame(frm)
        row1.pack(fill="x", **pad)
        ttk.Entry(row1, textvariable=self.project_dir).pack(side="left", fill="x", expand=True, padx=(0, 8))
        ttk.Button(row1, text="Chọn thư mục...", command=self.browse_project).pack(side="right")

        row_nle = ttk.Frame(frm)
        row_nle.pack(fill="x", **pad)
        ttk.Label(row_nle, text="2. Phần mềm dựng (NLE đích):").pack(side="left", padx=(0, 8))
        ttk.Combobox(
            row_nle, textvariable=self.nle_target_label,
            values=list(NLE_TARGETS.keys()), state="readonly", width=48
        ).pack(side="left")

        ttk.Label(row_nle, text="   FPS Timeline:").pack(side="left", padx=(12, 6))
        fps_opts = ["Auto"] + list(FPS_PRESETS.keys())
        ttk.Combobox(row_nle, textvariable=self.fps_choice, values=fps_opts, state="readonly", width=8).pack(side="left")

        row2 = ttk.Frame(frm)
        row2.pack(fill="x", **pad)
        ttk.Label(row2, text="3. Track chuẩn làm mốc Sync (Master):").pack(side="left", padx=(0, 6))
        self.master_combo = ttk.Combobox(row2, textvariable=self.master_folder, state="readonly", width=26)
        self.master_combo.pack(side="left")
        self.master_combo.bind("<<ComboboxSelected>>", lambda _e: self._apply_no_external_audio_guard(refresh=True))

        ttk.Label(row2, text="   Xử lý Scratch Audio:").pack(side="left", padx=(12, 4))
        scratch_cb = ttk.Combobox(
            row2, textvariable=self.scratch_mode_label,
            values=list(SCRATCH_MUTE_MODES.keys()), state="readonly", width=42
        )
        scratch_cb.pack(side="left", fill="x", expand=True)
        scratch_cb.bind("<<ComboboxSelected>>", lambda _e: self.refresh_tree_preview())

        tree_hdr = ttk.Frame(frm)
        tree_hdr.pack(fill="x", padx=10, pady=(6, 2))
        ttk.Label(
            tree_hdr,
            text="4. Bảng tự động phân tầng Track & Mute tiếng nháp (Nhấp đúp vào dòng để đổi Giữ tiếng / Mute / Bỏ Audio):",
            font=("Segoe UI", 9, "bold")
        ).pack(side="left")

        btn_bar = ttk.Frame(tree_hdr)
        btn_bar.pack(side="right")
        ttk.Button(btn_bar, text="Đổi Vai trò (Role)", command=self.cycle_selected_role).pack(side="left", padx=(0, 6))
        ttk.Button(btn_bar, text="Đổi Giữ tiếng / Mute / Bỏ Audio", command=self.cycle_selected_audio_state).pack(side="left")

        tree_frm = ttk.Frame(frm)
        tree_frm.pack(fill="x", padx=10, pady=(0, 6))
        cols = ("folder", "role", "v_track", "a_track", "audio_state", "color")
        self.tree = ttk.Treeview(tree_frm, columns=cols, show="headings", height=6)
        self.tree.heading("folder", text="Thư mục thiết bị")
        self.tree.heading("role", text="Nhóm tự nhận diện")
        self.tree.heading("v_track", text="Track Hình")
        self.tree.heading("a_track", text="Track Tiếng")
        self.tree.heading("audio_state", text="Trạng thái Audio xuất XML")
        self.tree.heading("color", text="Màu (Resolve / Premiere)")

        self.tree.column("folder", width=185, anchor="w")
        self.tree.column("role", width=170, anchor="w")
        self.tree.column("v_track", width=80, anchor="center")
        self.tree.column("a_track", width=100, anchor="center")
        self.tree.column("audio_state", width=165, anchor="center")
        self.tree.column("color", width=155, anchor="center")
        self.tree.pack(side="left", fill="x", expand=True)

        sb = ttk.Scrollbar(tree_frm, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        self.tree.bind("<Double-1>", lambda _e: self.cycle_selected_audio_state())

        row_drift = ttk.Frame(frm)
        row_drift.pack(fill="x", **pad)
        ttk.Label(row_drift, text="5. Bù trôi xung nhịp (Clock Drift):").pack(side="left", padx=(0, 8))
        ttk.Combobox(
            row_drift, textvariable=self.drift_mode_label,
            values=list(DRIFT_MODES.keys()), state="readonly", width=44
        ).pack(side="left")
        ttk.Label(row_drift, text="  Quét clip dài từ (phút):").pack(side="left", padx=(10, 4))
        ttk.Combobox(
            row_drift, textvariable=self.min_drift_minutes,
            values=["3", "5", "10", "15"], state="readonly", width=5
        ).pack(side="left")

        row3 = ttk.Frame(frm)
        row3.pack(fill="x", **pad)
        ttk.Label(row3, text="6. Độ khắt khe khớp sóng (Z-Score, mặc định 8.0 - giảm xuống 6.0 nếu âm hội trường quá vang):").pack(anchor="w")
        ttk.Scale(row3, from_=5.0, to=15.0, variable=self.z_thresh, orient="horizontal").pack(fill="x", pady=2)

        self.btn_run = ttk.Button(
            frm,
            text="BẮT ĐẦU SYNC & XUẤT TIMELINE XML (DAVINCI RESOLVE + ADOBE PREMIERE PRO)",
            command=self.start_sync
        )
        self.btn_run.pack(fill="x", padx=10, pady=8)

        self.progress = ttk.Progressbar(frm, mode="determinate")
        self.progress.pack(fill="x", padx=10, pady=(0, 6))

        self.log_box = tk.Text(frm, height=12, font=("Consolas", 9), bg="#1e1e1e", fg="#d4d4d4")
        self.log_box.pack(fill="both", expand=True, padx=10, pady=(0, 4))

    def log(self, msg: str):
        self.root.after(0, lambda: (self.log_box.insert("end", msg + "\n"), self.log_box.see("end")))

    def _compute_sorted_orders(self):
        scratch_mode = SCRATCH_MUTE_MODES.get(self.scratch_mode_label.get(), "mute_and_disable")
        master_name = self.master_folder.get().strip()

        vid_candidates = []
        for fname, cfg in self.folder_configs.items():
            if cfg["has_video"]:
                r_def = ROLE_DEFS[cfg["role"]]
                v_prio = r_def["v_prio"] if r_def["v_prio"] is not None else 25
                is_not_master = 0 if fname == master_name else 1
                vid_candidates.append((v_prio, is_not_master, fname.lower(), fname))
        vid_candidates.sort()
        ordered_video_folders = [x[3] for x in vid_candidates]

        aud_candidates = []
        for fname, cfg in self.folder_configs.items():
            a_state = cfg["audio_state"]
            if a_state == "strip":
                continue
            if a_state == "mute" and scratch_mode == "strip_scratch":
                continue

            r_def = ROLE_DEFS[cfg["role"]]
            if cfg["has_video"] and a_state == "clean":
                eff_a_prio = 40
            elif not cfg["has_video"] and a_state == "mute":
                eff_a_prio = 75
            else:
                eff_a_prio = r_def["a_prio"]

            is_not_master = 0 if fname == master_name else 1
            aud_candidates.append((eff_a_prio, is_not_master, fname.lower(), fname))
        aud_candidates.sort()
        ordered_audio_folders = [x[3] for x in aud_candidates]

        return ordered_video_folders, ordered_audio_folders

    def _apply_no_external_audio_guard(self, refresh: bool = False):
        if not self.folder_configs:
            return
        has_any_audio_only = any(not cfg["has_video"] for cfg in self.folder_configs.values())
        if not has_any_audio_only:
            master_name = self.master_folder.get().strip()
            for fname, cfg in self.folder_configs.items():
                if cfg["role"] != "DRONE":
                    cfg["audio_state"] = "clean" if fname == master_name else "mute"
        if refresh:
            self.refresh_tree_preview()

    def refresh_tree_preview(self):
        for item in self.tree.get_children():
            self.tree.delete(item)
        if not self.folder_configs:
            return

        v_order, a_order = self._compute_sorted_orders()
        v_idx_map = {name: idx + 1 for idx, name in enumerate(v_order)}
        a_idx_map = {name: idx + 1 for idx, name in enumerate(a_order)}
        scratch_mode = SCRATCH_MUTE_MODES.get(self.scratch_mode_label.get(), "mute_and_disable")

        display_names = sorted(
            self.folder_configs.keys(),
            key=lambda n: (0 if not self.folder_configs[n]["has_video"] else 1,
                           v_idx_map.get(n, 99), a_idx_map.get(n, 99), n.lower())
        )

        for fname in display_names:
            cfg = self.folder_configs[fname]
            r_def = ROLE_DEFS[cfg["role"]]
            v_str = f"V{v_idx_map[fname]}" if fname in v_idx_map else "—"

            a_state = cfg["audio_state"]
            if fname in a_idx_map:
                a_num = f"A{a_idx_map[fname]}"
                a_str = f"{a_num} (Muted)" if a_state == "mute" else a_num
            else:
                a_str = "Đã loại bỏ"

            effective_state = a_state
            if a_state == "mute" and scratch_mode == "strip_scratch":
                effective_state = "strip"

            if cfg["has_video"]:
                col_str = f"{r_def['v_color_res']} / {r_def['v_color_ppro']}"
            else:
                col_str = f"{r_def['a_color_res']} / {r_def['a_color_ppro']}"

            self.tree.insert("", "end", iid=fname, values=(
                f"{fname} ({cfg['count']} file)",
                r_def["label"],
                v_str,
                a_str,
                AUDIO_STATE_LABELS[effective_state],
                col_str,
            ))

    def cycle_selected_role(self):
        sel = self.tree.selection()
        if not sel:
            messagebox.showinfo("Chọn dòng", "Hãy chọn một thư mục trong bảng để đổi Vai trò.")
            return
        fname = sel[0]
        cfg = self.folder_configs[fname]
        cycle = ["CAM_MAIN", "CAM_SUB", "DRONE"] if cfg["has_video"] else ["MIXER", "LAV", "AMBIENT_REC"]
        cur_idx = cycle.index(cfg["role"]) if cfg["role"] in cycle else 0
        new_role = cycle[(cur_idx + 1) % len(cycle)]
        cfg["role"] = new_role
        cfg["audio_state"] = ROLE_DEFS[new_role]["default_audio"]
        self.refresh_tree_preview()
        self.tree.selection_set(fname)

    def cycle_selected_audio_state(self):
        sel = self.tree.selection()
        if not sel:
            return
        fname = sel[0]
        cfg = self.folder_configs[fname]
        cycle = ["clean", "mute", "strip"] if cfg["has_video"] else ["clean", "mute"]
        cur_idx = cycle.index(cfg["audio_state"]) if cfg["audio_state"] in cycle else 0
        cfg["audio_state"] = cycle[(cur_idx + 1) % len(cycle)]
        self.refresh_tree_preview()
        self.tree.selection_set(fname)

    def browse_project(self):
        folder = filedialog.askdirectory(title="Chọn thư mục gốc chứa các folder Mixer, Mic cài áo, Cam_A, Cam_B...")
        if not folder:
            return
        self.project_dir.set(folder)
        p = Path(folder)
        subdirs = sorted([d for d in p.iterdir() if d.is_dir() and d.name != DRIFT_CACHE_FOLDER])

        self.folder_configs.clear()
        valid_subs = []
        for d in subdirs:
            files = [f for f in d.rglob("*") if f.is_file() and f.suffix.lower() in MEDIA_EXTS]
            if not files:
                continue
            valid_subs.append(d.name)
            has_vid = any(f.suffix.lower() in VIDEO_EXTS for f in files)
            role, a_state = classify_device_folder(d.name, has_vid)
            self.folder_configs[d.name] = {
                "role": role,
                "audio_state": a_state,
                "has_video": has_vid,
                "count": len(files),
            }

        self.master_combo["values"] = valid_subs
        if valid_subs:
            master_prio = {"MIXER": 1, "AMBIENT_REC": 2, "LAV": 3, "CAM_MAIN": 4, "CAM_SUB": 5, "DRONE": 9}
            best_master = min(valid_subs, key=lambda n: (master_prio.get(self.folder_configs[n]["role"], 8), n.lower()))
            self.master_folder.set(best_master)

        self._apply_no_external_audio_guard(refresh=False)
        self.refresh_tree_preview()
        self.log(f"Đã nạp dự án: {folder} | Tự động phân loại {len(valid_subs)} thư mục thiết bị.")

    def start_sync(self):
        proj = Path(self.project_dir.get().strip())
        master_name = self.master_folder.get().strip()
        if not proj.is_dir() or not master_name:
            messagebox.showwarning("Thiếu thông tin", "Vui lòng chọn thư mục dự án và Track chuẩn (Master).")
            return

        self.btn_run.config(state="disabled")
        self.log_box.delete("1.0", "end")
        threading.Thread(target=self._run_worker, args=(proj, master_name), daemon=True).start()

    def _run_worker(self, proj: Path, master_name: str):
        try:
            nle_mode = NLE_TARGETS.get(self.nle_target_label.get(), "both")
            drift_mode = DRIFT_MODES.get(self.drift_mode_label.get(), "microcut")
            scratch_mode = SCRATCH_MUTE_MODES.get(self.scratch_mode_label.get(), "mute_and_disable")
            min_drift_dur_sec = float(self.min_drift_minutes.get()) * 60.0

            subdirs = sorted([d for d in proj.iterdir() if d.is_dir() and d.name != DRIFT_CACHE_FOLDER])
            tracks_files = {}
            all_files = []
            for d in subdirs:
                if d.name not in self.folder_configs:
                    continue
                files = sorted(
                    [f for f in d.rglob("*") if f.is_file() and f.suffix.lower() in MEDIA_EXTS],
                    key=lambda x: x.stat().st_mtime
                )
                if files:
                    tracks_files[d.name] = files
                    all_files.extend(files)

            if master_name not in tracks_files:
                self.log("Lỗi: Thư mục Master không có file media hợp lệ.")
                return

            self.log(f"Đang đọc thông số & tách phổ âm thanh {len(all_files)} file bằng đa luồng CPU...")
            meta_map = {}
            env_map = {}
            rms_map = {}
            total = len(all_files)
            done = 0

            def process_one(fp: Path):
                m = probe_media(fp)
                onset_e, rms_e = extract_envelopes(fp, m["has_audio"])
                return fp, m, onset_e, rms_e

            workers = min(8, os.cpu_count() or 4)
            with ThreadPoolExecutor(max_workers=workers) as ex:
                futures = [ex.submit(process_one, f) for f in all_files]
                for fut in as_completed(futures):
                    fp, m, onset_e, rms_e = fut.result()
                    meta_map[fp] = m
                    env_map[fp] = onset_e
                    rms_map[fp] = rms_e
                    done += 1
                    pct = (done / total) * 50.0
                    self.root.after(0, lambda v=pct: self.progress.configure(value=v))

            first_vid = next((m for m in meta_map.values() if m["has_video"]), None)
            fps_key = self.fps_choice.get()
            if fps_key == "Auto":
                fps_key = detect_best_fps_preset(first_vid["fps"] if first_vid else 59.94)
            _, _, exact_fps = FPS_PRESETS[fps_key]
            seq_w = first_vid["width"] if first_vid else 3840
            seq_h = first_vid["height"] if first_vid else 2160
            self.log(f"Chuẩn Timeline: {seq_w}x{seq_h} @ {fps_key} fps")

            master_files = tracks_files[master_name]
            master_segments = []
            master_pieces = []
            cursor_samples = 0
            gap_samples = int(2.0 * ENV_SR)

            for mf in master_files:
                m_env = env_map[mf]
                m_dur = meta_map[mf]["duration"]
                seg_samples = len(m_env) if m_env is not None else int(m_dur * ENV_SR)
                start_sec = cursor_samples / ENV_SR
                master_segments.append({
                    "path": mf, "orig_path": mf, "meta": meta_map[mf],
                    "offset_sec": start_sec, "drift_slope": 0.0
                })

                if m_env is not None:
                    master_pieces.append(m_env)
                else:
                    master_pieces.append(np.zeros(max(1, seg_samples), dtype=np.float32))
                master_pieces.append(np.zeros(gap_samples, dtype=np.float32))
                cursor_samples += seg_samples + gap_samples

            full_master_env = np.concatenate(master_pieces)
            master_csum = np.concatenate(([0.0], np.cumsum(full_master_env.astype(np.float64) ** 2)))

            z_th = float(self.z_thresh.get())
            synced_by_track = {master_name: master_segments}
            unsynced_by_track = {master_name: []}

            other_tracks = [k for k in tracks_files.keys() if k != master_name]
            total_other = sum(len(tracks_files[k]) for k in other_tracks) or 1
            matched_idx = 0
            cache_dir = proj / DRIFT_CACHE_FOLDER

            for t_name in other_tracks:
                synced_by_track[t_name] = []
                unsynced_by_track[t_name] = []
                for cf in tracks_files[t_name]:
                    c_env = env_map[cf]
                    c_rms = rms_map[cf]
                    c_meta = meta_map[cf]

                    if c_env is None:
                        self.log(f"  [Không có tiếng] {t_name}/{cf.name} -> Đưa về cuối timeline")
                        unsynced_by_track[t_name].append({"path": cf, "meta": c_meta, "folder": t_name})
                    else:
                        res = analyze_clip_sync_and_drift(
                            full_master_env, master_csum, c_env, c_rms, z_th, min_drift_dur_sec
                        )
                        if res["synced"]:
                            slope = res["drift_slope"]
                            ppm = slope * 1e6
                            drift_frames = slope * c_meta["duration"] * exact_fps
                            need_comp = (abs(drift_frames) >= 1.0) and (drift_mode != "report_only")

                            active_meta = c_meta
                            applied_slope = 0.0

                            if abs(slope) > 0.0 and res["total_windows"] > 1:
                                dur_min = c_meta["duration"] / 60.0
                                if need_comp and not c_meta["has_video"]:
                                    out_wav = cache_dir / f"{cf.stem}_drift_{ppm:+.1f}ppm.wav"
                                    self.log(f"  [DRIFT AUDIO] {t_name}/{cf.name} ({dur_min:.1f}p) | "
                                             f"Trôi: {ppm:+.1f} ppm ({drift_frames:+.1f}f) -> Xuất WAV 24-bit bù nhịp...")
                                    if out_wav.is_file() or resample_audio_drift_wav(cf, out_wav, c_meta, slope):
                                        active_meta = probe_media(out_wav)
                                        applied_slope = 0.0
                                    else:
                                        self.log(f"    [Cảnh báo] Giữ file gốc cho {cf.name}.")
                                elif need_comp and c_meta["has_video"]:
                                    applied_slope = slope
                                    mode_tag = "Smart Micro-Cut" if drift_mode == "microcut" else "XML Time Remap"
                                    self.log(f"  [DRIFT VIDEO] {t_name}/{cf.name} ({dur_min:.1f}p) -> {res['offset_sec']:+.2f}s | "
                                             f"Trôi: {ppm:+.1f} ppm ({drift_frames:+.1f}f) -> Bù {mode_tag}")
                                else:
                                    self.log(f"  [OK - Ổn định] {t_name}/{cf.name} ({dur_min:.1f}p) -> {res['offset_sec']:+.2f}s | "
                                             f"Drift: {ppm:+.1f} ppm")
                            else:
                                self.log(f"  [OK] {t_name}/{cf.name} -> {res['offset_sec']:+.2f}s (Z={res['z_score']:.1f})")

                            synced_by_track[t_name].append({
                                "path": cf,
                                "orig_path": cf,
                                "meta": active_meta,
                                "offset_sec": res["offset_sec"],
                                "drift_slope": applied_slope,
                            })
                        else:
                            self.log(f"  [Chưa khớp] {t_name}/{cf.name} (Z={res['z_score']:.1f}) -> Đưa về cuối timeline")
                            unsynced_by_track[t_name].append({"path": cf, "meta": c_meta, "folder": t_name})

                    matched_idx += 1
                    pct = 50.0 + (matched_idx / total_other) * 42.0
                    self.root.after(0, lambda v=pct: self.progress.configure(value=v))

            all_offsets = [c["offset_sec"] for lst in synced_by_track.values() for c in lst]
            min_offset = min(all_offsets) if all_offsets else 0.0
            shift_sec = -min_offset if min_offset < 0 else 0.0

            seg_uid_counter = 0

            def next_seg_uid():
                nonlocal seg_uid_counter
                seg_uid_counter += 1
                return seg_uid_counter

            lanes_by_folder = {}
            max_synced_frame = 0

            for t_name in tracks_files.keys():
                frame_clips = []
                for c in synced_by_track.get(t_name, []):
                    st_f = int(round((c["offset_sec"] + shift_sec) * exact_fps))
                    seq_dur_f = max(1, int(round(c["meta"]["duration"] * exact_fps)))
                    slope = c.get("drift_slope", 0.0)

                    if abs(slope) > 0.0 and c["meta"]["has_video"]:
                        if drift_mode == "microcut":
                            orig_p = c.get("orig_path", c["path"])
                            segs = build_smart_microcut_segments(
                                c["meta"], rms_map.get(orig_p), st_f, seq_dur_f, slope, exact_fps, next_seg_uid
                            )
                            for sg in segs:
                                max_synced_frame = max(max_synced_frame, sg["end_frame"])
                                frame_clips.append(sg)
                        elif drift_mode == "timeremap":
                            scaled_dur_f = max(1, int(round(seq_dur_f * (1.0 + slope))))
                            end_f = st_f + scaled_dur_f
                            spd_pct = 100.0 / (1.0 + slope)
                            max_synced_frame = max(max_synced_frame, end_f)
                            frame_clips.append({
                                "seg_uid": next_seg_uid(),
                                "meta": c["meta"],
                                "start_frame": st_f,
                                "end_frame": end_f,
                                "in_sec": 0.0,
                                "out_sec": c["meta"]["duration"],
                                "speed_pct": spd_pct,
                            })
                    else:
                        end_f = st_f + seq_dur_f
                        max_synced_frame = max(max_synced_frame, end_f)
                        frame_clips.append({
                            "seg_uid": next_seg_uid(),
                            "meta": c["meta"],
                            "start_frame": st_f,
                            "end_frame": end_f,
                            "in_sec": 0.0,
                            "out_sec": c["meta"]["duration"],
                            "speed_pct": None,
                        })
                lanes_by_folder[t_name] = allocate_non_overlapping_lanes(frame_clips)

            v_order, a_order = self._compute_sorted_orders()
            video_tracks_xml = []
            audio_tracks_xml = []

            for fname in v_order:
                cfg = self.folder_configs[fname]
                r_def = ROLE_DEFS[cfg["role"]]
                lanes = lanes_by_folder.get(fname, [])
                for idx_l, lane in enumerate(lanes):
                    v_lane = [x for x in lane if x["meta"]["has_video"]]
                    if v_lane:
                        suffix = f" ({idx_l + 1})" if len(lanes) > 1 else ""
                        video_tracks_xml.append({
                            "track_name": f"[{cfg['role']}] {fname}{suffix}",
                            "track_enabled": True,
                            "clip_enabled": True,
                            "color_res": r_def["v_color_res"] or "Blue",
                            "color_ppro": r_def["v_color_ppro"] or "Cerulean",
                            "clips": v_lane,
                        })

            for fname in a_order:
                cfg = self.folder_configs[fname]
                a_state = cfg["audio_state"]
                if a_state == "strip":
                    continue
                if a_state == "mute" and scratch_mode == "strip_scratch":
                    continue

                is_muted = (a_state == "mute")
                track_en = not is_muted
                clip_en = not (is_muted and scratch_mode == "mute_and_disable")

                r_def = ROLE_DEFS[cfg["role"]]
                if cfg["has_video"] and a_state == "clean":
                    a_col_res, a_col_ppro = "Lime", "Green"
                else:
                    a_col_res = r_def["a_color_res"] or "Green"
                    a_col_ppro = r_def["a_color_ppro"] or "Forest"

                prefix = "[SCRATCH - MUTED]" if is_muted else f"[{cfg['role']}]"
                lanes = lanes_by_folder.get(fname, [])
                for idx_l, lane in enumerate(lanes):
                    a_lane = [x for x in lane if x["meta"]["has_audio"]]
                    if a_lane:
                        suffix = f" ({idx_l + 1})" if len(lanes) > 1 else ""
                        audio_tracks_xml.append({
                            "track_name": f"{prefix} {fname}{suffix}",
                            "track_enabled": track_en,
                            "clip_enabled": clip_en,
                            "color_res": a_col_res,
                            "color_ppro": a_col_ppro,
                            "clips": a_lane,
                        })

            unsynced_all = [u for fname in tracks_files.keys() for u in unsynced_by_track.get(fname, [])]
            tail_cursor = max_synced_frame + int(round(10.0 * exact_fps))

            if unsynced_all:
                u_vid_lane = []
                u_clean_aud_lane = []
                u_scratch_aud_lane = []

                for u in unsynced_all:
                    f_cfg = self.folder_configs[u["folder"]]
                    seq_dur_f = max(1, int(round(u["meta"]["duration"] * exact_fps)))
                    item = {
                        "seg_uid": next_seg_uid(),
                        "meta": u["meta"],
                        "start_frame": tail_cursor,
                        "end_frame": tail_cursor + seq_dur_f,
                        "in_sec": 0.0,
                        "out_sec": u["meta"]["duration"],
                        "speed_pct": None,
                    }
                    if u["meta"]["has_video"]:
                        u_vid_lane.append(item)

                    if u["meta"]["has_audio"] and f_cfg["audio_state"] != "strip":
                        if f_cfg["audio_state"] == "clean":
                            u_clean_aud_lane.append(item)
                        elif scratch_mode != "strip_scratch":
                            u_scratch_aud_lane.append(item)

                    tail_cursor += seq_dur_f + int(round(1.0 * exact_fps))

                if u_vid_lane:
                    video_tracks_xml.append({
                        "track_name": "[UNSYNCED B-ROLL]",
                        "track_enabled": True,
                        "clip_enabled": True,
                        "color_res": "Pink",
                        "color_ppro": "Rose",
                        "clips": u_vid_lane,
                    })
                if u_clean_aud_lane:
                    audio_tracks_xml.append({
                        "track_name": "[UNSYNCED AUDIO]",
                        "track_enabled": True,
                        "clip_enabled": True,
                        "color_res": "Pink",
                        "color_ppro": "Rose",
                        "clips": u_clean_aud_lane,
                    })
                if u_scratch_aud_lane:
                    audio_tracks_xml.append({
                        "track_name": "[UNSYNCED SCRATCH - MUTED]",
                        "track_enabled": False,
                        "clip_enabled": (scratch_mode != "mute_and_disable"),
                        "color_res": "Tan",
                        "color_ppro": "Tan",
                        "clips": u_scratch_aud_lane,
                    })

            total_frames = max(max_synced_frame, tail_cursor)
            exported_files = []

            if nle_mode in ("both", "resolve"):
                out_res = proj / f"Synced_{proj.name}_Resolve.xml"
                build_fcp7_xml(
                    out_res, f"Synced_{proj.name}", fps_key, seq_w, seq_h,
                    video_tracks_xml, audio_tracks_xml, total_frames, target_nle="resolve"
                )
                exported_files.append(f"DaVinci Resolve: {out_res.name}")
                self.log(f"\n[OK] Đã xuất XML chuẩn DaVinci Resolve:\n  {out_res}")

            if nle_mode in ("both", "premiere"):
                out_ppro = proj / f"Synced_{proj.name}_Premiere.xml"
                build_fcp7_xml(
                    out_ppro, f"Synced_{proj.name}", fps_key, seq_w, seq_h,
                    video_tracks_xml, audio_tracks_xml, total_frames, target_nle="premiere"
                )
                exported_files.append(f"Adobe Premiere Pro: {out_ppro.name}")
                self.log(f"\n[OK] Đã xuất XML chuẩn Adobe Premiere Pro:\n  {out_ppro}")

            self.root.after(0, lambda: self.progress.configure(value=100))
            files_summary = "\n".join(exported_files)
            self.root.after(0, lambda: messagebox.showinfo(
                "Sync hoàn tất",
                f"Đã xuất Timeline XML thành công!\n\n"
                f"{files_summary}\n\n"
                f"- Mở trong Premiere Pro: Nhấn Ctrl+I -> chọn file _Premiere.xml\n"
                f"- Mở trong DaVinci Resolve: Nhấn Ctrl+Shift+I -> chọn file _Resolve.xml"
            ))
        except Exception as exc:
            self.log(f"\nLỖI: {exc}")
        finally:
            self.root.after(0, lambda: self.btn_run.config(state="normal"))


if __name__ == "__main__":
    root = tk.Tk()
    app = AudioSyncResolveApp(root)
    root.mainloop()
