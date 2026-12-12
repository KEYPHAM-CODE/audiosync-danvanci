import os
import re
import sys
import uuid
import json
import socket
import threading
import webbrowser
import unicodedata
import subprocess
from pathlib import Path
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import xml.etree.ElementTree as ET
from xml.dom import minidom

import numpy as np
from scipy.signal import fftconvolve
from scipy.ndimage import uniform_filter1d

try:
    import webview
    HAS_WEBVIEW = True
except Exception:
    webview = None
    HAS_WEBVIEW = False


# ==============================================================================
# CẤU HÌNH HỆ THỐNG & LÕI DSP (PASTEL BENTO WEBVIEW STUDIO v3.5)
# ==============================================================================
APP_VERSION = "v3.5 Pastel Bento WebView"
PREFS_FILE = Path.home() / ".audiosync_pro_v35_webview_prefs.json"

RAW_SR = 8000
HOP = 16
ENV_SR = RAW_SR // HOP  # 500 Hz (2ms / mẫu)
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

ROLE_ORDER = ["MIXER", "LAV", "AMBIENT_REC", "CAM_MAIN", "CAM_SUB", "DRONE"]

ROLE_DEFS = {
    "MIXER": {
        "label": "Mixer / Soundboard",
        "short": "MIXER",
        "v_prio": None,
        "a_prio": 10,
        "v_color_res": None,
        "a_color_res": "Green",
        "v_color_ppro": None,
        "a_color_ppro": "Forest",
        "stroke": "#10B981",
        "fill": "#DCFCE7",
        "wave": "#34D399",
        "text": "#065F46",
        "badge": "#A7F3D0",
        "default_audio": "clean",
    },
    "LAV": {
        "label": "Mic cài áo / Wireless",
        "short": "MIC CÀI ÁO",
        "v_prio": None,
        "a_prio": 20,
        "v_color_res": None,
        "a_color_res": "Teal",
        "v_color_ppro": None,
        "a_color_ppro": "Caribbean",
        "stroke": "#14B8A6",
        "fill": "#CCFBF1",
        "wave": "#2DD4BF",
        "text": "#115E59",
        "badge": "#99F6E4",
        "default_audio": "clean",
    },
    "AMBIENT_REC": {
        "label": "Recorder / Boom",
        "short": "RECORDER",
        "v_prio": None,
        "a_prio": 30,
        "v_color_res": None,
        "a_color_res": "Purple",
        "v_color_ppro": None,
        "a_color_ppro": "Lavender",
        "stroke": "#A855F7",
        "fill": "#F3E8FF",
        "wave": "#C084FC",
        "text": "#6B21A8",
        "badge": "#E9D5FF",
        "default_audio": "clean",
    },
    "CAM_MAIN": {
        "label": "Máy chính (Cam A)",
        "short": "CAM CHÍNH",
        "v_prio": 10,
        "a_prio": 80,
        "v_color_res": "Blue",
        "a_color_res": "Tan",
        "v_color_ppro": "Cerulean",
        "a_color_ppro": "Tan",
        "stroke": "#3B82F6",
        "fill": "#DBEAFE",
        "wave": "#60A5FA",
        "text": "#1E40AF",
        "badge": "#BFDBFE",
        "default_audio": "mute",
    },
    "CAM_SUB": {
        "label": "Máy phụ (Cam B/C)",
        "short": "CAM PHỤ",
        "v_prio": 20,
        "a_prio": 85,
        "v_color_res": "Orange",
        "a_color_res": "Tan",
        "v_color_ppro": "Mango",
        "a_color_ppro": "Tan",
        "stroke": "#F97316",
        "fill": "#FFEDD5",
        "wave": "#FB923C",
        "text": "#9A3412",
        "badge": "#FED7AA",
        "default_audio": "mute",
    },
    "DRONE": {
        "label": "Flycam / B-Roll",
        "short": "FLYCAM",
        "v_prio": 30,
        "a_prio": 88,
        "v_color_res": "Yellow",
        "a_color_res": "Tan",
        "v_color_ppro": "Rose",
        "a_color_ppro": "Tan",
        "stroke": "#EC4899",
        "fill": "#FCE7F3",
        "wave": "#F472B6",
        "text": "#9D174D",
        "badge": "#FBCFE8",
        "default_audio": "strip",
    },
}


# ==============================================================================
# NHẬN DIỆN THIẾT BỊ, TÁCH SÓNG ÂM FFT, BÙ DRIFT & GỘP "1 MÁY = 1 TRACK"
# ==============================================================================
def strip_vn_accents(text: str) -> str:
    text = text.replace("đ", "d").replace("Đ", "D")
    nfkd = unicodedata.normalize("NFKD", text)
    return "".join(ch for ch in nfkd if not unicodedata.combining(ch))


def classify_device_folder(folder_name: str, has_video_files: bool) -> tuple:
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


def make_waveform_thumb(rms_env, in_sec: float = 0.0, out_sec: float = None, n_bins: int = 96) -> list:
    if rms_env is None or len(rms_env) == 0:
        return []
    s_idx = max(0, int(round(in_sec * ENV_SR)))
    e_idx = len(rms_env) if out_sec is None else min(len(rms_env), max(s_idx + 1, int(round(out_sec * ENV_SR))))
    sub = rms_env[s_idx:e_idx]
    if len(sub) == 0:
        return []
    if len(sub) <= n_bins:
        vals = sub.astype(np.float32)
    else:
        edges = np.linspace(0, len(sub), n_bins + 1, dtype=np.int64)
        vals = np.array(
            [float(np.max(sub[edges[i]:max(edges[i] + 1, edges[i + 1])])) for i in range(n_bins)],
            dtype=np.float32
        )
    p98 = float(np.percentile(vals, 98)) if len(vals) > 0 else 1.0
    if p98 <= 1e-6:
        return [0.08] * len(vals)
    norm = np.clip(vals / p98, 0.08, 1.0)
    return [round(float(x), 3) for x in norm]


def probe_media(path: Path) -> dict:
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
    vid_dur, aud_dur = 0.0, 0.0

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

    if info["has_video"] and vid_dur > 0.5:
        info["duration"] = min(vid_dur, aud_dur) if (info["has_audio"] and aud_dur > 0.5) else vid_dur
    elif aud_dur > 0.5:
        info["duration"] = aud_dur
    else:
        info["duration"] = fmt_dur
    return info


def extract_envelopes(path: Path, has_audio: bool):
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
    if 0 < idx < len(arr) - 1:
        y0, y1, y2 = float(arr[idx - 1]), float(arr[idx]), float(arr[idx + 1])
        denom = y0 - 2.0 * y1 + y2
        if abs(denom) > 1e-12:
            delta = 0.5 * (y0 - y2) / denom
            if -1.0 <= delta <= 1.0:
                return float(idx) + delta
    return float(idx)


def match_clip_to_master(master_env: np.ndarray, master_csum: np.ndarray,
                         clip_env: np.ndarray, z_threshold: float):
    n_len, l_len = len(master_env), len(clip_env)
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
    z_score = (best_ncc - float(np.mean(valid_scores))) / (float(np.std(valid_scores)) + 1e-9)

    refined_idx = parabolic_peak_index(ncc, best_idx)
    exact_offset_samples = float(offsets[best_idx]) + (refined_idx - float(best_idx))
    offset_sec = exact_offset_samples / ENV_SR

    is_synced = (z_score >= z_threshold) and (best_ncc >= 0.16)
    return (offset_sec if is_synced else None), z_score, best_ncc


def local_window_match(master_slice: np.ndarray, win_env: np.ndarray):
    m_len, w_len = len(master_slice), len(win_env)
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
    z_score = (best_ncc - float(np.mean(ncc))) / (float(np.std(ncc)) + 1e-9)
    return parabolic_peak_index(ncc, best_k), z_score, best_ncc


def fit_drift_ransac(t_arr: np.ndarray, off_arr: np.ndarray, z_arr: np.ndarray):
    k_pts = len(t_arr)
    if k_pts < 4 or float(t_arr[-1] - t_arr[0]) < 120.0:
        return None

    total_span = float(t_arr[-1] - t_arr[0])
    min_pair_span = max(90.0, 0.25 * total_span)
    inlier_tol, max_slope = 0.016, 0.0025
    best_inliers, best_count, best_err = None, -1, 1e9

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
            if cnt > best_count or (cnt == best_count and cnt > 0 and float(np.mean(residuals[mask])) < best_err):
                best_count = cnt
                best_inliers = mask
                best_err = float(np.mean(residuals[mask]))

    if best_inliers is None or best_count < max(4, int(0.4 * k_pts)):
        return None

    t_in, off_in, z_in = t_arr[best_inliers], off_arr[best_inliers], np.maximum(1.0, z_arr[best_inliers])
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
        s_idx = int(round(fr * max(0, len(clip_env) - anchor_len)))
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
        if clip_rms is not None and float(np.mean(clip_rms[c_s:c_s + win_len])) < 0.15 * rms_median:
            continue
        t_win_start = c_s / ENV_SR
        t_center = t_win_start + win_sec * 0.5
        expected_m_s = int(round((anchor_base_off + t_win_start) * ENV_SR))
        margin = int(round((2.5 + 0.002 * abs(t_center - anchor_center_sec)) * ENV_SR))

        reg_s = max(0, expected_m_s - margin)
        reg_e = min(len(master_env), expected_m_s + win_len + margin)
        if reg_e - reg_s < win_len + ENV_SR:
            continue

        refined_k, loc_z, loc_ncc = local_window_match(master_env[reg_s:reg_e], clip_env[c_s:c_s + win_len])
        if refined_k is not None and loc_z >= 5.0 and loc_ncc >= 0.16:
            t_list.append(t_center)
            off_list.append(((reg_s + refined_k) / ENV_SR) - t_win_start)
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
    out_wav.parent.mkdir(parents=True, exist_ok=True)
    stretch = 1.0 + drift_slope
    channels = max(1, min(8, int(meta.get("channels") or 2)))
    sr = int(meta.get("sample_rate") or 48000)
    if sr not in (44100, 48000, 88200, 96000):
        sr = 48000

    dec_cmd = [FFMPEG_BIN, "-v", "error", "-nostdin", "-i", str(src_path), "-vn", "-ac", str(channels), "-ar", str(sr), "-f", "f32le", "pipe:1"]
    enc_cmd = [FFMPEG_BIN, "-v", "error", "-y", "-f", "f32le", "-ar", str(sr), "-ac", str(channels), "-i", "pipe:0", "-c:a", "pcm_s24le", str(out_wav)]

    dec_proc = subprocess.Popen(dec_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=WIN_NO_WINDOW)
    enc_proc = subprocess.Popen(enc_cmd, stdin=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=WIN_NO_WINDOW)

    bytes_per_frame = 4 * channels
    read_size = 240000 * bytes_per_frame
    buf, global_offset, total_in_frames, out_m = None, 0, 0, 0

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
        idx1 = np.clip(fl_x.astype(np.int64) - global_offset, 1, len(buf) - 3)
        f = (x - fl_x).astype(np.float32)[:, None]

        p0, p1, p2, p3 = buf[idx1 - 1], buf[idx1], buf[idx1 + 1], buf[idx1 + 2]
        f2 = f * f
        out_chunk = 0.5 * ((2.0 * p1) + (-p0 + p2) * f + (2.0 * p0 - 5.0 * p1 + 4.0 * p2 - p3) * f2 + (-p0 + 3.0 * p1 - 3.0 * p2 + p3) * (f2 * f))
        np.clip(out_chunk, -1.0, 1.0, out=out_chunk)
        enc_proc.stdin.write(np.ascontiguousarray(out_chunk, dtype=np.float32).tobytes())
        out_m = m_end

        if not is_eof:
            drop = max(0, (int(np.floor(out_m / stretch)) - 1) - global_offset)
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
                                  uid_alloc, z_score: float = 0.0,
                                  drift_note: str = "", pre_start_sec: float = 0.0) -> list:
    n_drifts = int(abs(round(seq_dur_frames * drift_slope)))
    if n_drifts == 0 or abs(drift_slope) < 1e-9:
        return [{
            "seg_uid": uid_alloc(),
            "meta": meta,
            "start_frame": base_start_frame,
            "end_frame": base_start_frame + seq_dur_frames,
            "in_sec": 0.0,
            "out_sec": meta["duration"],
            "pre_start_sec": pre_start_sec,
            "pre_end_sec": pre_start_sec + meta["duration"],
            "speed_pct": None,
            "z_score": z_score,
            "drift_ppm": drift_slope * 1e6,
            "drift_note": drift_note,
            "wf_thumb": make_waveform_thumb(clip_rms, 0.0, meta["duration"]),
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
            "pre_start_sec": pre_start_sec,
            "pre_end_sec": pre_start_sec + meta["duration"],
            "speed_pct": None,
            "z_score": z_score,
            "drift_ppm": drift_slope * 1e6,
            "drift_note": drift_note,
            "wf_thumb": make_waveform_thumb(clip_rms, 0.0, meta["duration"]),
        }]

    m_segs = len(cut_frames) - 1
    deltas = [int(round(0.5 * (cut_frames[j] + cut_frames[j + 1]) * drift_slope)) for j in range(m_segs)]
    segments = []
    for j in range(m_segs):
        st_f = max(0, base_start_frame + cut_frames[j] + deltas[j])
        in_f = cut_frames[j]
        if j < m_segs - 1:
            next_st_f = max(st_f + 1, base_start_frame + cut_frames[j + 1] + deltas[j + 1])
            dur_f = next_st_f - st_f
            out_f = min(seq_dur_frames, in_f + dur_f)
            dur_f = max(1, out_f - in_f)
        else:
            out_f = seq_dur_frames
            dur_f = max(1, out_f - in_f)
        in_sec = in_f / seq_exact_fps
        out_sec = min(meta["duration"], out_f / seq_exact_fps)
        segments.append({
            "seg_uid": uid_alloc(),
            "meta": meta,
            "start_frame": st_f,
            "end_frame": st_f + dur_f,
            "in_sec": in_sec,
            "out_sec": out_sec,
            "pre_start_sec": pre_start_sec + in_sec,
            "pre_end_sec": pre_start_sec + out_sec,
            "speed_pct": None,
            "z_score": z_score,
            "drift_ppm": drift_slope * 1e6,
            "drift_note": f"Micro-Cut ({j + 1}/{m_segs})",
            "wf_thumb": make_waveform_thumb(clip_rms, in_sec, out_sec),
        })
    return segments


def detect_best_fps_preset(fps_val: float) -> str:
    if fps_val <= 0:
        return "59.94"
    return min(FPS_PRESETS.keys(), key=lambda k: abs(fps_val - FPS_PRESETS[k][2]))


def path_to_fcp_url(path: Path, target_nle: str = "resolve") -> str:
    uri = path.resolve().as_uri()
    if uri.startswith("file:///"):
        uri = uri.replace("file:///", "file://localhost/", 1)
    if target_nle == "premiere":
        uri = re.sub(r"^file://localhost/([A-Za-z]):/", lambda m: f"file://localhost/{m.group(1)}%3a/", uri)
    return uri


def allocate_non_overlapping_lanes(clips: list) -> list:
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


def merge_single_track_no_overlap(clips: list, exact_fps: float) -> tuple:
    """Gộp gọn 1 Máy = 1 Track duy nhất bằng cách tự cắt khít mép chồng lấp (butt-splice)."""
    if not clips:
        return [], 0
    sorted_clips = sorted(
        clips,
        key=lambda c: (c["start_frame"], -float(c.get("z_score", 0.0)), -(c["end_frame"] - c["start_frame"]))
    )
    merged, trimmed_count = [], 0
    for raw_c in sorted_clips:
        c = dict(raw_c)
        if c["end_frame"] <= c["start_frame"]:
            continue
        if not merged:
            merged.append(c)
            continue
        prev = merged[-1]
        if c["start_frame"] >= prev["end_frame"]:
            merged.append(c)
            continue

        if c["start_frame"] > prev["start_frame"]:
            old_dur_f = max(1, prev["end_frame"] - prev["start_frame"])
            new_end_f = c["start_frame"]
            new_dur_f = new_end_f - prev["start_frame"]
            if new_dur_f >= 1:
                ratio = new_dur_f / float(old_dur_f)
                prev["end_frame"] = new_end_f
                prev["out_sec"] = prev["in_sec"] + (new_dur_f / exact_fps)
                wf = prev.get("wf_thumb") or []
                if len(wf) >= 4:
                    prev["wf_thumb"] = wf[:max(2, int(round(len(wf) * ratio)))]
                prev["trimmed_overlap"] = True
                trimmed_count += 1
                merged.append(c)
            else:
                merged[-1] = c
                trimmed_count += 1
        else:
            if c["end_frame"] <= prev["end_frame"]:
                trimmed_count += 1
                continue
            old_dur_f = max(1, c["end_frame"] - c["start_frame"])
            shift_f = prev["end_frame"] - c["start_frame"]
            if c["end_frame"] - prev["end_frame"] >= 1:
                c["start_frame"] = prev["end_frame"]
                c["in_sec"] = c["in_sec"] + (shift_f / exact_fps)
                wf = c.get("wf_thumb") or []
                if len(wf) >= 4:
                    drop_bins = min(len(wf) - 2, int(round(len(wf) * (shift_f / float(old_dur_f)))))
                    c["wf_thumb"] = wf[drop_bins:]
                c["trimmed_overlap"] = True
                trimmed_count += 1
                merged.append(c)
    return merged, trimmed_count


# ==============================================================================
# XUẤT FCP7 XML DUAL-NLE (DAVINCI RESOLVE & ADOBE PREMIERE PRO)
# ==============================================================================
def add_timeremap_filter(clipitem_el, speed_pct: float, media_type: str):
    flt = ET.SubElement(clipitem_el, "filter")
    eff = ET.SubElement(flt, "effect")
    ET.SubElement(eff, "name").text = "Time Remap"
    ET.SubElement(eff, "effectid").text = "timeremap"
    ET.SubElement(eff, "effectcategory").text = "motion"
    ET.SubElement(eff, "effecttype").text = "motion"
    ET.SubElement(eff, "mediatype").text = media_type

    for pid, val in (("speed", f"{speed_pct:.6f}"), ("reverse", "FALSE"), ("frameblending", "FALSE")):
        p = ET.SubElement(eff, "parameter")
        ET.SubElement(p, "parameterid").text = pid
        ET.SubElement(p, "name").text = pid
        if pid == "speed":
            ET.SubElement(p, "valuemin").text = "-10000"
            ET.SubElement(p, "valuemax").text = "10000"
        ET.SubElement(p, "value").text = val


def build_fcp7_xml(output_xml: Path, seq_name: str, fps_key: str,
                   seq_width: int, seq_height: int,
                   video_tracks: list, audio_tracks: list,
                   total_frames: int, target_nle: str = "resolve"):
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

    file_registry, defined_files, link_groups, clip_post_meta = {}, set(), {}, []
    clip_counter = 1

    def get_file_ids(meta: dict):
        key = str(meta["path"].resolve())
        if key not in file_registry:
            idx = len(file_registry) + 1
            file_registry[key] = (f"file-{idx}", f"masterclip-{idx}")
        return file_registry[key]

    def get_clip_rate_info(meta: dict):
        c_key = detect_best_fps_preset(meta["fps"]) if (meta["has_video"] and meta.get("fps", 0.0) > 0) else fps_key
        c_tb, c_ntsc, c_exact = FPS_PRESETS[c_key]
        return c_key, c_tb, c_ntsc, c_exact

    def attach_file_node(clipitem_el, meta: dict, file_id: str, c_tb: int, c_ntsc: str, file_native_frames: int):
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

    def create_clipitem(tr_el, c: dict, media_type: str, clip_enabled: bool, color_label: str, track_note: str,
                        xml_track_idx: int, xml_clip_idx: int, ppro_chan_type: str = None, audio_src_ch: int = None):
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
                clip_seg_f = min(tl_seq_frames, max(1, file_native_frames - clip_in_f))
                tl_seq_frames = clip_seg_f
            else:
                clip_seg_f = min(max(1, int(round((tl_seq_frames / seq_exact_fps) * c_exact))), max(1, file_native_frames - clip_in_f))
                tl_seq_frames = max(1, int(round((clip_seg_f / c_exact) * seq_exact_fps)))
            clip_out_f = clip_in_f + clip_seg_f
            end_seq_f = st_seq_f + tl_seq_frames
            ci_dur_f = file_native_frames
        else:
            stretch = 100.0 / spd
            remapped_dur = max(1, int(round(file_native_frames * stretch)))
            clip_in_f = max(0, int(round(c.get("in_sec", 0.0) * c_exact * stretch)))
            clip_seg_f = min(tl_seq_frames, max(1, remapped_dur - clip_in_f)) if c_key == fps_key else max(1, int(round((tl_seq_frames / seq_exact_fps) * c_exact)))
            clip_out_f = clip_in_f + clip_seg_f
            end_seq_f = st_seq_f + tl_seq_frames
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
            ET.SubElement(ci, "pproTicksIn").text = str(int(round((clip_in_f / c_exact) * PPRO_TICKS_PER_SEC)))
            ET.SubElement(ci, "pproTicksOut").text = str(int(round((clip_out_f / c_exact) * PPRO_TICKS_PER_SEC)))
            if media_type == "video":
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
                "el": ci, "id": cid, "mediatype": media_type,
                "trackindex": xml_track_idx, "clipindex": xml_clip_idx,
            })
        clip_post_meta.append((ci, color_label, track_note))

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
            create_clipitem(tr_el, c, "video", tr_info.get("clip_enabled", True), col, tr_info.get("track_name", ""), v_xml_track_idx, c_idx)
        ET.SubElement(tr_el, "enabled").text = "TRUE" if tr_info.get("track_enabled", True) else "FALSE"
        ET.SubElement(tr_el, "locked").text = "FALSE"
        if tr_info.get("track_name"):
            ET.SubElement(tr_el, "MZ.TrackName").text = tr_info["track_name"]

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
            a_xml_track_idx += 1
            tr_el = ET.SubElement(aud_sec, "track")
            for c_idx, c in enumerate(clips, start=1):
                create_clipitem(tr_el, c, "audio", c_en, col, t_name, a_xml_track_idx, c_idx)
            ET.SubElement(tr_el, "enabled").text = t_en_str
            ET.SubElement(tr_el, "locked").text = "FALSE"
            if t_name:
                ET.SubElement(tr_el, "MZ.TrackName").text = t_name
        else:
            stereo_clips = [c for c in clips if int(c["meta"].get("channels") or 2) >= 2]
            mono_clips = [c for c in clips if int(c["meta"].get("channels") or 2) < 2]
            if stereo_clips:
                for exp_idx, out_ch in ((0, 1), (1, 2)):
                    a_xml_track_idx += 1
                    tr_el = ET.SubElement(aud_sec, "track", currentExplodedTrackIndex=str(exp_idx), totalExplodedTrackCount="2", premiereTrackType="Stereo")
                    for c_idx, c in enumerate(stereo_clips, start=1):
                        create_clipitem(tr_el, c, "audio", c_en, col, t_name, a_xml_track_idx, c_idx, "stereo", out_ch)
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
                    create_clipitem(tr_el, c, "audio", c_en, col, mono_title, a_xml_track_idx, c_idx, "mono", 1)
                ET.SubElement(tr_el, "enabled").text = t_en_str
                ET.SubElement(tr_el, "locked").text = "FALSE"
                ET.SubElement(tr_el, "outputchannelindex").text = "1"
                if mono_title:
                    ET.SubElement(tr_el, "MZ.TrackName").text = mono_title

    if is_ppro:
        for _uid, members in link_groups.items():
            if len(members) < 2:
                continue
            aud_count = sum(1 for m in members if m["mediatype"] == "audio")
            for m in members:
                for target in members:
                    lk = ET.SubElement(m["el"], "link")
                    ET.SubElement(lk, "linkclipref").text = target["id"]
                    ET.SubElement(lk, "mediatype").text = target["mediatype"]
                    ET.SubElement(lk, "trackindex").text = str(target["trackindex"])
                    ET.SubElement(lk, "clipindex").text = str(target["clipindex"])
                    if target["mediatype"] == "audio" and aud_count >= 2:
                        ET.SubElement(lk, "groupindex").text = "1"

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


# ==============================================================================
# BỘ QUẢN LÝ TRẠNG THÁI BACKEND & BRIDGE CHO WEBVIEW HTML/CSS
# ==============================================================================
class AudioSyncBackend:
    def __init__(self):
        self.lock = threading.Lock()
        self.main_window = None
        self.project_dir = ""
        self.master_folder = ""
        self.folder_configs = {}
        self.settings = {
            "nle": "both",
            "fps": "Auto",
            "track_layout": "single_track",
            "drift_mode": "microcut",
            "min_drift_min": 5,
            "scratch_mode": "mute_and_disable",
            "z_thresh": 8.0,
        }
        self.is_running = False
        self.progress = 0.0
        self.status_text = "Sẵn sàng — Chọn thư mục quay thật hoặc bấm 'Chạy thử Demo' ở góc trên"
        self.log_lines = []
        self.last_result = None
        self.last_export_dir = ""
        self._load_prefs()

    def _load_prefs(self):
        if not PREFS_FILE.is_file():
            return
        try:
            data = json.loads(PREFS_FILE.read_text(encoding="utf-8"))
            for k in self.settings:
                if k in data:
                    self.settings[k] = data[k]
        except Exception:
            pass

    def _save_prefs(self):
        try:
            PREFS_FILE.write_text(json.dumps(self.settings, ensure_ascii=False, indent=2), encoding="utf-8")
        except Exception:
            pass

    def add_log(self, msg: str):
        with self.lock:
            self.log_lines.append(msg)

    def set_progress(self, pct: float, text: str):
        with self.lock:
            self.progress = max(0.0, min(1.0, float(pct)))
            self.status_text = text

    def compute_sorted_orders(self):
        scratch_mode = self.settings.get("scratch_mode", "mute_and_disable")
        master_name = self.master_folder

        vid_candidates = []
        for fname, cfg in self.folder_configs.items():
            if cfg["has_video"]:
                r_def = ROLE_DEFS[cfg["role"]]
                v_prio = r_def["v_prio"] if r_def["v_prio"] is not None else 25
                vid_candidates.append((v_prio, 0 if fname == master_name else 1, fname.lower(), fname))
        vid_candidates.sort()
        v_order = [x[3] for x in vid_candidates]

        aud_candidates = []
        for fname, cfg in self.folder_configs.items():
            a_state = cfg["audio_state"]
            if a_state == "strip" or (a_state == "mute" and scratch_mode == "strip_scratch"):
                continue
            r_def = ROLE_DEFS[cfg["role"]]
            eff_prio = 40 if (cfg["has_video"] and a_state == "clean") else (75 if (not cfg["has_video"] and a_state == "mute") else r_def["a_prio"])
            aud_candidates.append((eff_prio, 0 if fname == master_name else 1, fname.lower(), fname))
        aud_candidates.sort()
        a_order = [x[3] for x in aud_candidates]
        return v_order, a_order

    def apply_no_external_audio_guard(self):
        if not self.folder_configs:
            return
        has_audio_only = any(not cfg["has_video"] for cfg in self.folder_configs.values())
        if not has_audio_only:
            for fname, cfg in self.folder_configs.items():
                if cfg["role"] != "DRONE":
                    cfg["audio_state"] = "clean" if fname == self.master_folder else "mute"

    def serialize_project_state(self) -> dict:
        v_order, a_order = self.compute_sorted_orders()
        v_idx = {n: i + 1 for i, n in enumerate(v_order)}
        a_idx = {n: i + 1 for i, n in enumerate(a_order)}
        scratch_mode = self.settings.get("scratch_mode", "mute_and_disable")

        display_names = sorted(
            self.folder_configs.keys(),
            key=lambda n: (0 if not self.folder_configs[n]["has_video"] else 1, v_idx.get(n, 99), a_idx.get(n, 99), n.lower())
        )
        devices = []
        total_clips = 0
        for fname in display_names:
            cfg = self.folder_configs[fname]
            total_clips += cfg["count"]
            r_def = ROLE_DEFS[cfg["role"]]
            badges = []
            if fname in v_idx:
                badges.append(f"V{v_idx[fname]}")
            if fname in a_idx:
                at = f"A{a_idx[fname]}"
                if cfg["audio_state"] == "mute" and scratch_mode != "strip_scratch":
                    at += "•M"
                badges.append(at)
            devices.append({
                "folder": fname,
                "role": cfg["role"],
                "role_label": r_def["label"],
                "role_short": r_def["short"],
                "audio_state": cfg["audio_state"],
                "has_video": cfg["has_video"],
                "count": cfg["count"],
                "is_master": fname == self.master_folder,
                "track_badge": " + ".join(badges) if badges else "Ẩn",
                "stroke": r_def["stroke"],
                "fill": r_def["fill"],
                "wave": r_def["wave"],
                "text": r_def["text"],
                "badge": r_def["badge"],
            })

        return {
            "project_dir": self.project_dir,
            "project_name": Path(self.project_dir).name if self.project_dir else "",
            "master_folder": self.master_folder,
            "folder_list": list(self.folder_configs.keys()),
            "devices": devices,
            "v_count": len(v_order),
            "a_count": len(a_order),
            "total_clips": total_clips,
            "settings": self.settings,
            "can_open_export": bool(self.last_export_dir and Path(self.last_export_dir).is_dir()),
        }

    def browse_folder_dialog(self) -> str:
        # 1. Ưu tiên hộp thoại chọn thư mục gốc của cửa sổ pywebview
        if HAS_WEBVIEW and self.main_window is not None:
            try:
                dlg_type = getattr(webview.FileDialog, "FOLDER", None) if hasattr(webview, "FileDialog") else getattr(webview, "FOLDER_DIALOG", 20)
                res = self.main_window.create_file_dialog(dlg_type)
                if res:
                    chosen = res[0] if isinstance(res, (list, tuple)) else str(res)
                    if chosen:
                        return str(chosen)
                return ""
            except Exception:
                pass

        # 2. Dự phòng hộp thoại Windows native qua Tkinter tiến trình con an toàn luồng
        if sys.platform == "win32":
            ps_script = (
                "Add-Type -AssemblyName System.Windows.Forms; "
                "$f = New-Object System.Windows.Forms.FolderBrowserDialog; "
                "$f.Description = 'Chon thu muc goc buoi quay (chua Mixer, Mic, Cam_A, Cam_B...)'; "
                "$f.ShowNewFolderButton = $false; "
                "if ($f.ShowDialog() -eq 'OK') { [Console]::Out.Write($f.SelectedPath) }"
            )
            proc = subprocess.run(
                ["powershell", "-NoProfile", "-STA", "-Command", ps_script],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                text=True, encoding="utf-8", errors="replace",
                creationflags=WIN_NO_WINDOW
            )
            return proc.stdout.strip()
        return ""

    def load_project_path(self, folder_str: str) -> dict:
        p = Path(folder_str.strip().strip('"'))
        if p.is_file():
            p = p.parent
        if not p.is_dir():
            return {"ok": False, "error": f"Không tìm thấy thư mục: {folder_str}"}

        # Tự động kiểm tra nếu người dùng chọn nhầm thư mục máy con (ví dụ Cam_A) thay vì thư mục gốc
        subdirs = sorted([d for d in p.iterdir() if d.is_dir() and d.name != DRIFT_CACHE_FOLDER])
        valid_subs = {}
        for d in subdirs:
            files = [f for f in d.rglob("*") if f.is_file() and f.suffix.lower() in MEDIA_EXTS]
            if files:
                valid_subs[d.name] = files

        if not valid_subs and p.parent.is_dir():
            direct_media = [f for f in p.iterdir() if f.is_file() and f.suffix.lower() in MEDIA_EXTS]
            if direct_media:
                parent_subs = {}
                for d in sorted([x for x in p.parent.iterdir() if x.is_dir() and x.name != DRIFT_CACHE_FOLDER]):
                    fl = [f for f in d.rglob("*") if f.is_file() and f.suffix.lower() in MEDIA_EXTS]
                    if fl:
                        parent_subs[d.name] = fl
                if len(parent_subs) >= 1:
                    p = p.parent
                    valid_subs = parent_subs

        if not valid_subs:
            return {
                "ok": False,
                "error": "Thư mục này chưa có các thư mục con theo thiết bị (ví dụ: Mixer, Mic_DJI, Cam_A, Cam_B). Hãy chia mỗi máy vào 1 thư mục con rồi chọn lại."
            }

        self.project_dir = str(p)
        self.folder_configs.clear()
        for d_name, files in valid_subs.items():
            has_vid = any(f.suffix.lower() in VIDEO_EXTS for f in files)
            role, a_state = classify_device_folder(d_name, has_vid)
            self.folder_configs[d_name] = {
                "role": role,
                "audio_state": a_state,
                "has_video": has_vid,
                "count": len(files),
            }

        master_prio = {"MIXER": 1, "AMBIENT_REC": 2, "LAV": 3, "CAM_MAIN": 4, "CAM_SUB": 5, "DRONE": 9}
        self.master_folder = min(
            self.folder_configs.keys(),
            key=lambda n: (master_prio.get(self.folder_configs[n]["role"], 8), n.lower())
        )
        self.apply_no_external_audio_guard()
        self.last_result = None
        total_f = sum(c["count"] for c in self.folder_configs.values())
        self.set_progress(0.0, f"Đã nạp '{p.name}' ({len(self.folder_configs)} thiết bị, {total_f} clip) — Sẵn sàng Sync")
        self.add_log(f"Đã nạp dự án: {p} ({len(self.folder_configs)} thiết bị, {total_f} file)")
        return {"ok": True, "state": self.serialize_project_state()}

    def start_sync_job(self) -> dict:
        if self.is_running:
            return {"ok": False, "error": "Đang xử lý đồng bộ, vui lòng đợi..."}
        if not self.project_dir or not Path(self.project_dir).is_dir() or self.master_folder not in self.folder_configs:
            return {"ok": False, "error": "Vui lòng chọn thư mục gốc buổi quay ở Thẻ 1 trước khi chạy Sync thật (hoặc bấm 'Chạy thử Demo' ở góc trên)."}

        self._save_prefs()
        with self.lock:
            self.is_running = True
            self.progress = 0.02
            self.status_text = "Đang khởi tạo luồng giải mã FFmpeg đa nhân..."
            self.log_lines.clear()
            self.last_result = None

        threading.Thread(target=self._worker_sync, daemon=True).start()
        return {"ok": True}

    def _worker_sync(self):
        try:
            proj = Path(self.project_dir)
            master_name = self.master_folder
            nle_mode = self.settings.get("nle", "both")
            single_track_mode = (self.settings.get("track_layout", "single_track") == "single_track")
            drift_mode = self.settings.get("drift_mode", "microcut")
            scratch_mode = self.settings.get("scratch_mode", "mute_and_disable")
            min_drift_dur_sec = float(self.settings.get("min_drift_min", 5)) * 60.0
            z_th = float(self.settings.get("z_thresh", 8.0))
            fps_choice = self.settings.get("fps", "Auto")

            subdirs = sorted([d for d in proj.iterdir() if d.is_dir() and d.name != DRIFT_CACHE_FOLDER])
            tracks_files, all_files = {}, []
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

            total = len(all_files)
            if total == 0 or master_name not in tracks_files:
                raise RuntimeError("Thư mục Master không có file media hợp lệ.")

            self.add_log(f"=== BẮT ĐẦU SYNC: {proj.name} ({total} file) | 1 Máy = 1 Track: {single_track_mode} ===")
            meta_map, env_map, rms_map = {}, {}, {}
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
                    self.set_progress((done / total) * 0.52, f"Đang tách phổ âm thanh đa luồng ({done}/{total}): {fp.name}")

            pre_pos_map = {}
            for _t_name, flist in tracks_files.items():
                p_cur = 0.0
                for fp in flist:
                    dur_s = max(0.5, meta_map[fp]["duration"])
                    pre_pos_map[fp] = p_cur
                    p_cur += dur_s + 1.5

            first_vid = next((m for m in meta_map.values() if m["has_video"]), None)
            fps_key = detect_best_fps_preset(first_vid["fps"] if first_vid else 59.94) if fps_choice == "Auto" else fps_choice
            _, _, exact_fps = FPS_PRESETS[fps_key]
            seq_w = first_vid["width"] if first_vid else 3840
            seq_h = first_vid["height"] if first_vid else 2160
            self.add_log(f"Chuẩn Sequence đích: {seq_w}x{seq_h} @ {fps_key} fps")

            master_files = tracks_files[master_name]
            master_segments, master_pieces = [], []
            cursor_samples = 0
            gap_samples = int(2.0 * ENV_SR)

            for mf in master_files:
                m_env = env_map[mf]
                seg_samples = len(m_env) if m_env is not None else int(meta_map[mf]["duration"] * ENV_SR)
                start_sec = cursor_samples / ENV_SR
                master_segments.append({
                    "path": mf, "orig_path": mf, "meta": meta_map[mf],
                    "offset_sec": start_sec, "pre_start_sec": start_sec,
                    "drift_slope": 0.0, "raw_ppm": 0.0, "drift_note": "",
                    "z_score": 99.9, "is_master": True,
                })
                master_pieces.append(m_env if m_env is not None else np.zeros(max(1, seg_samples), dtype=np.float32))
                master_pieces.append(np.zeros(gap_samples, dtype=np.float32))
                cursor_samples += seg_samples + gap_samples

            full_master_env = np.concatenate(master_pieces)
            master_csum = np.concatenate(([0.0], np.cumsum(full_master_env.astype(np.float64) ** 2)))

            synced_by_track = {master_name: master_segments}
            unsynced_by_track = {master_name: []}
            other_tracks = [k for k in tracks_files.keys() if k != master_name]
            total_other = sum(len(tracks_files[k]) for k in other_tracks) or 1
            matched_idx = 0
            cache_dir = proj / DRIFT_CACHE_FOLDER

            synced_clip_count = len(master_segments)
            unsynced_clip_count = 0
            drift_fixed_count = 0

            for t_name in other_tracks:
                synced_by_track[t_name] = []
                unsynced_by_track[t_name] = []
                for cf in tracks_files[t_name]:
                    c_env, c_rms, c_meta = env_map[cf], rms_map[cf], meta_map[cf]
                    self.set_progress(
                        0.52 + (matched_idx / total_other) * 0.40,
                        f"Đang dò đỉnh sóng FFT & Clock Drift ({matched_idx + 1}/{total_other}): {t_name}/{cf.name}"
                    )
                    if c_env is None:
                        unsynced_clip_count += 1
                        self.add_log(f"  [B-Roll Không tiếng] {t_name}/{cf.name} -> Xếp gọn cuối track")
                        unsynced_by_track[t_name].append({
                            "path": cf, "orig_path": cf, "meta": c_meta,
                            "folder": t_name, "pre_start_sec": pre_pos_map.get(cf, 0.0)
                        })
                    else:
                        res = analyze_clip_sync_and_drift(full_master_env, master_csum, c_env, c_rms, z_th, min_drift_dur_sec)
                        if res["synced"]:
                            synced_clip_count += 1
                            slope = res["drift_slope"]
                            ppm = slope * 1e6
                            drift_frames = slope * c_meta["duration"] * exact_fps
                            need_comp = (abs(drift_frames) >= 1.0) and (drift_mode != "report_only")
                            active_meta, applied_slope, drift_note = c_meta, 0.0, ""

                            if abs(slope) > 0.0 and res["total_windows"] > 1:
                                dur_min = c_meta["duration"] / 60.0
                                if need_comp and not c_meta["has_video"]:
                                    out_wav = cache_dir / f"{cf.stem}_drift_{ppm:+.1f}ppm.wav"
                                    self.set_progress(0.52 + (matched_idx / total_other) * 0.40, f"Đang bù Drift WAV 24-bit ({ppm:+.1f} ppm): {cf.name}")
                                    if out_wav.is_file() or resample_audio_drift_wav(cf, out_wav, c_meta, slope):
                                        active_meta = probe_media(out_wav)
                                        drift_fixed_count += 1
                                        drift_note = "WAV 24-bit"
                                        self.add_log(f"  [DRIFT AUDIO] {t_name}/{cf.name} ({dur_min:.1f}p) | {ppm:+.1f} ppm -> Đã xuất WAV 24-bit")
                                elif need_comp and c_meta["has_video"]:
                                    applied_slope = slope
                                    drift_fixed_count += 1
                                    drift_note = "Smart Micro-Cut" if drift_mode == "microcut" else "XML Time Remap"
                                    self.add_log(f"  [DRIFT VIDEO] {t_name}/{cf.name} ({dur_min:.1f}p) | {ppm:+.1f} ppm -> {drift_note}")
                                else:
                                    self.add_log(f"  [OK] {t_name}/{cf.name} -> {res['offset_sec']:+.2f}s | Drift ổn định ({ppm:+.1f} ppm)")
                            else:
                                self.add_log(f"  [OK] {t_name}/{cf.name} -> {res['offset_sec']:+.2f}s (Z={res['z_score']:.1f})")

                            synced_by_track[t_name].append({
                                "path": cf, "orig_path": cf, "meta": active_meta,
                                "offset_sec": res["offset_sec"], "pre_start_sec": pre_pos_map.get(cf, 0.0),
                                "drift_slope": applied_slope, "raw_ppm": ppm,
                                "drift_note": drift_note, "z_score": res["z_score"], "is_master": False,
                            })
                        else:
                            unsynced_clip_count += 1
                            self.add_log(f"  [Chưa khớp] {t_name}/{cf.name} (Z={res['z_score']:.1f}) -> Xếp gọn cuối track")
                            unsynced_by_track[t_name].append({
                                "path": cf, "orig_path": cf, "meta": c_meta,
                                "folder": t_name, "pre_start_sec": pre_pos_map.get(cf, 0.0)
                            })
                    matched_idx += 1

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
            total_trimmed = 0

            for t_name in tracks_files.keys():
                frame_clips = []
                for c in synced_by_track.get(t_name, []):
                    st_f = int(round((c["offset_sec"] + shift_sec) * exact_fps))
                    seq_dur_f = max(1, int(round(c["meta"]["duration"] * exact_fps)))
                    slope = c.get("drift_slope", 0.0)
                    c_rms = rms_map.get(c.get("orig_path", c["path"]))
                    pre_s = c.get("pre_start_sec", 0.0)

                    if abs(slope) > 0.0 and c["meta"]["has_video"]:
                        if drift_mode == "microcut":
                            segs = build_smart_microcut_segments(
                                c["meta"], c_rms, st_f, seq_dur_f, slope, exact_fps,
                                next_seg_uid, z_score=c.get("z_score", 0.0),
                                drift_note=c.get("drift_note", ""), pre_start_sec=pre_s
                            )
                            for sg in segs:
                                max_synced_frame = max(max_synced_frame, sg["end_frame"])
                                frame_clips.append(sg)
                        else:
                            scaled_dur_f = max(1, int(round(seq_dur_f * (1.0 + slope))))
                            end_f = st_f + scaled_dur_f
                            max_synced_frame = max(max_synced_frame, end_f)
                            frame_clips.append({
                                "seg_uid": next_seg_uid(), "meta": c["meta"],
                                "start_frame": st_f, "end_frame": end_f,
                                "in_sec": 0.0, "out_sec": c["meta"]["duration"],
                                "pre_start_sec": pre_s, "pre_end_sec": pre_s + c["meta"]["duration"],
                                "speed_pct": 100.0 / (1.0 + slope),
                                "z_score": c.get("z_score", 0.0), "drift_ppm": c.get("raw_ppm", 0.0),
                                "drift_note": "XML Time Remap", "is_master": c.get("is_master", False),
                                "wf_thumb": make_waveform_thumb(c_rms, 0.0, c["meta"]["duration"]),
                            })
                    else:
                        end_f = st_f + seq_dur_f
                        max_synced_frame = max(max_synced_frame, end_f)
                        frame_clips.append({
                            "seg_uid": next_seg_uid(), "meta": c["meta"],
                            "start_frame": st_f, "end_frame": end_f,
                            "in_sec": 0.0, "out_sec": c["meta"]["duration"],
                            "pre_start_sec": pre_s, "pre_end_sec": pre_s + c["meta"]["duration"],
                            "speed_pct": None,
                            "z_score": c.get("z_score", 0.0), "drift_ppm": c.get("raw_ppm", 0.0),
                            "drift_note": c.get("drift_note", ""), "is_master": c.get("is_master", False),
                            "wf_thumb": make_waveform_thumb(c_rms, 0.0, c["meta"]["duration"]),
                        })

                if single_track_mode:
                    single_lane, trim_cnt = merge_single_track_no_overlap(frame_clips, exact_fps)
                    total_trimmed += trim_cnt
                    if trim_cnt > 0:
                        self.add_log(f"  [1 Máy = 1 Track] {t_name}: Cắt khít {trim_cnt} điểm chồng lấp.")
                    lanes_by_folder[t_name] = [single_lane] if single_lane else []
                else:
                    lanes_by_folder[t_name] = allocate_non_overlapping_lanes(frame_clips)

            v_order, a_order = self.compute_sorted_orders()
            unsynced_all = [u for fname in tracks_files.keys() for u in unsynced_by_track.get(fname, [])]
            unsynced_zone_start_frame = None
            tail_cursor = max_synced_frame + int(round(10.0 * exact_fps))

            if single_track_mode and unsynced_all:
                unsynced_zone_start_frame = max_synced_frame + int(round(5.0 * exact_fps))
                ordered_tail = v_order + [f for f in tracks_files.keys() if f not in v_order]
                for fname in ordered_tail:
                    u_list = unsynced_by_track.get(fname, [])
                    if not u_list:
                        continue
                    if not lanes_by_folder.get(fname):
                        lanes_by_folder[fname] = [[]]
                    target_lane = lanes_by_folder[fname][0]
                    for u in u_list:
                        seq_dur_f = max(1, int(round(u["meta"]["duration"] * exact_fps)))
                        u_rms = rms_map.get(u.get("orig_path", u["path"]))
                        pre_s = u.get("pre_start_sec", 0.0)
                        st_tail = max(tail_cursor, (target_lane[-1]["end_frame"] + int(round(1.0 * exact_fps))) if target_lane else tail_cursor)
                        target_lane.append({
                            "seg_uid": next_seg_uid(), "meta": u["meta"],
                            "start_frame": st_tail, "end_frame": st_tail + seq_dur_f,
                            "in_sec": 0.0, "out_sec": u["meta"]["duration"],
                            "pre_start_sec": pre_s, "pre_end_sec": pre_s + u["meta"]["duration"],
                            "speed_pct": None, "is_unsynced": True,
                            "wf_thumb": make_waveform_thumb(u_rms, 0.0, u["meta"]["duration"]),
                        })
                        tail_cursor = st_tail + seq_dur_f + int(round(1.0 * exact_fps))

            video_tracks_xml, audio_tracks_xml = [], []
            for fname in v_order:
                cfg = self.folder_configs[fname]
                r_def = ROLE_DEFS[cfg["role"]]
                lanes = lanes_by_folder.get(fname, [])
                for idx_l, lane in enumerate(lanes):
                    v_lane = [x for x in lane if x["meta"]["has_video"]]
                    if v_lane:
                        suffix = f" ({idx_l + 1})" if len(lanes) > 1 else ""
                        video_tracks_xml.append({
                            "folder": fname, "role": cfg["role"], "role_short": r_def["short"],
                            "stroke": r_def["stroke"], "fill": r_def["fill"],
                            "wave": r_def["wave"], "text": r_def["text"], "badge": r_def["badge"],
                            "track_name": f"[{cfg['role']}] {fname}{suffix}",
                            "track_enabled": True, "clip_enabled": True, "is_muted": False,
                            "color_res": r_def["v_color_res"] or "Blue",
                            "color_ppro": r_def["v_color_ppro"] or "Cerulean",
                            "clips": v_lane,
                        })

            for fname in a_order:
                cfg = self.folder_configs[fname]
                a_state = cfg["audio_state"]
                if a_state == "strip" or (a_state == "mute" and scratch_mode == "strip_scratch"):
                    continue
                is_muted = (a_state == "mute")
                r_def = ROLE_DEFS[cfg["role"]]
                a_col_res = "Lime" if (cfg["has_video"] and a_state == "clean") else (r_def["a_color_res"] or "Green")
                a_col_ppro = "Green" if (cfg["has_video"] and a_state == "clean") else (r_def["a_color_ppro"] or "Forest")
                prefix = "[SCRATCH - MUTED]" if is_muted else f"[{cfg['role']}]"
                lanes = lanes_by_folder.get(fname, [])
                for idx_l, lane in enumerate(lanes):
                    a_lane = [x for x in lane if x["meta"]["has_audio"]]
                    if a_lane:
                        suffix = f" ({idx_l + 1})" if len(lanes) > 1 else ""
                        audio_tracks_xml.append({
                            "folder": fname, "role": cfg["role"], "role_short": r_def["short"],
                            "stroke": r_def["stroke"], "fill": r_def["fill"],
                            "wave": r_def["wave"], "text": r_def["text"], "badge": r_def["badge"],
                            "track_name": f"{prefix} {fname}{suffix}",
                            "track_enabled": not is_muted,
                            "clip_enabled": not (is_muted and scratch_mode == "mute_and_disable"),
                            "is_muted": is_muted,
                            "color_res": a_col_res, "color_ppro": a_col_ppro,
                            "clips": a_lane,
                        })

            if (not single_track_mode) and unsynced_all:
                unsynced_zone_start_frame = max_synced_frame + int(round(5.0 * exact_fps))
                u_vid, u_clean, u_scratch = [], [], []
                for u in unsynced_all:
                    f_cfg = self.folder_configs[u["folder"]]
                    seq_dur_f = max(1, int(round(u["meta"]["duration"] * exact_fps)))
                    u_rms = rms_map.get(u.get("orig_path", u["path"]))
                    pre_s = u.get("pre_start_sec", 0.0)
                    item = {
                        "seg_uid": next_seg_uid(), "meta": u["meta"],
                        "start_frame": tail_cursor, "end_frame": tail_cursor + seq_dur_f,
                        "in_sec": 0.0, "out_sec": u["meta"]["duration"],
                        "pre_start_sec": pre_s, "pre_end_sec": pre_s + u["meta"]["duration"],
                        "speed_pct": None, "is_unsynced": True,
                        "wf_thumb": make_waveform_thumb(u_rms, 0.0, u["meta"]["duration"]),
                    }
                    if u["meta"]["has_video"]:
                        u_vid.append(item)
                    if u["meta"]["has_audio"] and f_cfg["audio_state"] != "strip":
                        if f_cfg["audio_state"] == "clean":
                            u_clean.append(item)
                        elif scratch_mode != "strip_scratch":
                            u_scratch.append(item)
                    tail_cursor += seq_dur_f + int(round(1.0 * exact_fps))

                dr = ROLE_DEFS["DRONE"]
                if u_vid:
                    video_tracks_xml.append({
                        "folder": "Unsynced B-Roll", "role": "DRONE", "role_short": "B-ROLL",
                        "stroke": dr["stroke"], "fill": dr["fill"], "wave": dr["wave"], "text": dr["text"], "badge": dr["badge"],
                        "track_name": "[UNSYNCED B-ROLL]", "track_enabled": True, "clip_enabled": True,
                        "is_muted": False, "color_res": "Pink", "color_ppro": "Rose", "clips": u_vid,
                    })
                if u_clean:
                    audio_tracks_xml.append({
                        "folder": "Unsynced Audio", "role": "DRONE", "role_short": "UNSYNCED",
                        "stroke": dr["stroke"], "fill": dr["fill"], "wave": dr["wave"], "text": dr["text"], "badge": dr["badge"],
                        "track_name": "[UNSYNCED AUDIO]", "track_enabled": True, "clip_enabled": True,
                        "is_muted": False, "color_res": "Pink", "color_ppro": "Rose", "clips": u_clean,
                    })
                if u_scratch:
                    audio_tracks_xml.append({
                        "folder": "Unsynced Scratch", "role": "CAM_SUB", "role_short": "SCRATCH",
                        "stroke": "#94A3B8", "fill": "#F1F5F9", "wave": "#CBD5E1", "text": "#64748B", "badge": "#E2E8F0",
                        "track_name": "[UNSYNCED SCRATCH - MUTED]", "track_enabled": False,
                        "clip_enabled": (scratch_mode != "mute_and_disable"),
                        "is_muted": True, "color_res": "Tan", "color_ppro": "Tan", "clips": u_scratch,
                    })

            total_frames = max(max_synced_frame, tail_cursor if unsynced_all else max_synced_frame)
            self.set_progress(0.96, "Đang ghi file Timeline XML cho DaVinci Resolve & Premiere Pro...")
            exported = []

            if nle_mode in ("both", "resolve"):
                out_res = proj / f"Synced_{proj.name}_Resolve.xml"
                build_fcp7_xml(out_res, f"Synced_{proj.name}", fps_key, seq_w, seq_h, video_tracks_xml, audio_tracks_xml, total_frames, "resolve")
                exported.append(out_res.name)
                self.add_log(f"[OK] Đã xuất DaVinci Resolve XML: {out_res}")

            if nle_mode in ("both", "premiere"):
                out_ppro = proj / f"Synced_{proj.name}_Premiere.xml"
                build_fcp7_xml(out_ppro, f"Synced_{proj.name}", fps_key, seq_w, seq_h, video_tracks_xml, audio_tracks_xml, total_frames, "premiere")
                exported.append(out_ppro.name)
                self.add_log(f"[OK] Đã xuất Adobe Premiere Pro XML: {out_ppro}")

            max_pre_sec = max((pre_pos_map[fp] + meta_map[fp]["duration"] for fp in all_files), default=10.0)
            total_sec_ui = max(5.0, total_frames / exact_fps, max_pre_sec * 1.03)
            unsynced_sec_ui = (unsynced_zone_start_frame / exact_fps) if unsynced_zone_start_frame is not None else None

            def pack_ui_tracks(xml_list, letter):
                out = []
                for idx, tr in enumerate(xml_list, start=1):
                    code = f"{letter}{idx}"
                    clips_js = []
                    for c in tr["clips"]:
                        t_s = c["start_frame"] / exact_fps
                        t_e = c["end_frame"] / exact_fps
                        p_s = c.get("pre_start_sec", t_s)
                        p_e = p_s + max(0.05, t_e - t_s)
                        clips_js.append({
                            "uid": c.get("seg_uid"),
                            "name": c["meta"]["path"].name,
                            "folder": tr["folder"],
                            "track_code": code,
                            "pre_s": round(p_s, 3),
                            "pre_e": round(p_e, 3),
                            "target_s": round(t_s, 3),
                            "target_e": round(t_e, 3),
                            "z_score": round(float(c.get("z_score", 0.0)), 1),
                            "drift_ppm": round(float(c.get("drift_ppm", 0.0)), 1),
                            "drift_note": c.get("drift_note", ""),
                            "trimmed": bool(c.get("trimmed_overlap", False)),
                            "is_master": bool(c.get("is_master", False)),
                            "is_unsynced": bool(c.get("is_unsynced", False)),
                            "wf": c.get("wf_thumb", []),
                        })
                    out.append({
                        "code": code,
                        "folder": tr["folder"],
                        "role_short": tr["role_short"],
                        "stroke": tr["stroke"],
                        "fill": tr["fill"],
                        "wave": tr["wave"],
                        "text": tr["text"],
                        "badge": tr["badge"],
                        "is_muted": bool(tr["is_muted"]),
                        "clips": clips_js,
                    })
                return out

            ui_v = pack_ui_tracks(video_tracks_xml, "V")
            ui_a = pack_ui_tracks(audio_tracks_xml, "A")

            result_payload = {
                "exported_files": exported,
                "synced_count": synced_clip_count,
                "total_count": total,
                "trimmed_count": total_trimmed,
                "drift_count": drift_fixed_count,
                "unsynced_count": unsynced_clip_count,
                "v_tracks": ui_v,
                "a_tracks": ui_a,
                "total_sec": round(total_sec_ui, 3),
                "unsynced_sec": round(unsynced_sec_ui, 3) if unsynced_sec_ui is not None else None,
                "fps_key": fps_key,
                "resolution": f"{seq_w}x{seq_h}",
            }

            with self.lock:
                self.last_export_dir = str(proj)
                self.last_result = result_payload
                self.progress = 1.0
                self.status_text = f"Hoàn tất! Đã khớp {synced_clip_count}/{total} clip ({len(ui_v)}V • {len(ui_a)}A) — Đã xuất {', '.join(exported)}"
        except Exception as exc:
            self.add_log(f"[LỖI]: {exc}")
            with self.lock:
                self.progress = 0.0
                self.status_text = f"Lỗi: {exc}"
        finally:
            with self.lock:
                self.is_running = False


BACKEND = AudioSyncBackend()


# ==============================================================================
# GIAO DIỆN WEBVIEW HTML5 / CSS3 / RETINA CANVAS (GIỐNG BẢN DEMO PASTEL 100%)
# ==============================================================================
PASTEL_BENTO_HTML = r"""<!DOCTYPE html>
<html lang="vi">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<title>AudioSync Pro v3.5 — Pastel Bento Studio</title>
<style>
  :root {
    --bg: #F4F6FB;
    --card: #FFFFFF;
    --card-soft: #F8FAFC;
    --border: #E2E8F0;
    --border-strong: #CBD5E1;
    --text: #1E293B;
    --sub: #475569;
    --muted: #94A3B8;
    --indigo: #4F46E5;
    --indigo-hover: #4338CA;
    --indigo-soft: #EEF2FF;
    --mint: #10B981;
    --mint-soft: #DCFCE7;
    --mint-text: #065F46;
    --shadow: 0 8px 24px -6px rgba(15, 23, 42, 0.06), 0 2px 6px -1px rgba(15, 23, 42, 0.03);
  }
  * { box-sizing: border-box; margin: 0; padding: 0; user-select: none; }
  html, body {
    height: 100%;
    background: var(--bg);
    color: var(--text);
    font-family: "Segoe UI", Inter, -apple-system, BlinkMacSystemFont, sans-serif;
    font-size: 13px;
    overflow: hidden;
  }
  .app-shell {
    display: flex;
    flex-direction: column;
    height: 100vh;
    padding: 12px 16px 14px;
    gap: 10px;
  }
  /* TOP HEADER */
  .topbar {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 12px;
  }
  .brand { display: flex; align-items: center; gap: 10px; }
  .logo-pill {
    width: 34px; height: 34px; border-radius: 11px;
    background: linear-gradient(135deg, #6366F1, #38BDF8);
    display: flex; align-items: center; justify-content: center;
    color: #fff; font-weight: 800; font-size: 16px;
    box-shadow: 0 4px 12px rgba(79, 70, 229, 0.25);
  }
  .brand h1 { font-size: 18px; font-weight: 800; letter-spacing: -0.3px; color: var(--text); }
  .tag-pill {
    background: var(--indigo-soft); color: var(--indigo);
    border: 1px solid #C7D2FE; font-size: 10.5px; font-weight: 700;
    padding: 3px 10px; border-radius: 999px;
  }
  .toast-pill {
    background: var(--mint-soft); color: var(--mint-text);
    border: 1px solid #86EFAC; font-size: 11px; font-weight: 700;
    padding: 3px 11px; border-radius: 999px; display: none;
  }
  .top-actions { display: flex; align-items: center; gap: 8px; }
  .btn {
    border: 1px solid var(--border); background: var(--card); color: var(--sub);
    padding: 6px 12px; border-radius: 10px; font-size: 12px; font-weight: 600;
    cursor: pointer; transition: all 0.16s ease; display: inline-flex; align-items: center; gap: 6px;
  }
  .btn:hover:not(:disabled) { background: #F1F5F9; border-color: var(--border-strong); color: var(--text); }
  .btn:disabled { opacity: 0.48; cursor: not-allowed; }
  .btn-demo {
    background: #FEF3C7; color: #92400E; border-color: #FDE68A; font-weight: 700;
  }
  .btn-demo:hover:not(:disabled) { background: #FDE68A; color: #78350F; }
  .btn-mint {
    background: var(--mint-soft); color: var(--mint-text); border-color: #86EFAC; font-weight: 700;
  }
  .btn-mint:hover:not(:disabled) { background: #BBF7D0; }
  .btn-primary {
    background: linear-gradient(135deg, #4F46E5, #6366F1);
    color: #fff; border: none; font-weight: 700;
    box-shadow: 0 6px 16px rgba(79, 70, 229, 0.26);
  }
  .btn-primary:hover:not(:disabled) {
    background: linear-gradient(135deg, #4338CA, #4F46E5);
    color: #fff; transform: translateY(-1px);
  }

  /* BENTO GRID */
  .bento-top {
    display: grid;
    grid-template-columns: 1.05fr 1.05fr;
    gap: 10px;
  }
  .bento-mid {
    display: grid;
    grid-template-columns: 1.48fr 0.85fr;
    gap: 10px;
    min-height: 175px;
    max-height: 196px;
  }
  .card {
    background: var(--card);
    border: 1px solid var(--border);
    border-radius: 16px;
    padding: 11px 14px;
    box-shadow: var(--shadow);
    display: flex;
    flex-direction: column;
    gap: 8px;
  }
  .card-hdr {
    display: flex; align-items: center; justify-content: space-between; gap: 8px;
  }
  .card-title {
    font-size: 11.5px; font-weight: 800; letter-spacing: 0.3px; color: var(--text);
    text-transform: uppercase;
  }
  .card-hint { font-size: 11px; color: var(--indigo); font-weight: 700; }

  /* FOLDER BOX */
  .folder-box {
    display: flex; align-items: center; gap: 8px;
    background: var(--card-soft); border: 1.5px dashed var(--border-strong);
    border-radius: 12px; padding: 6px 8px 6px 11px;
  }
  .folder-input {
    flex: 1; border: none; background: transparent; color: var(--text);
    font-size: 12.5px; font-weight: 600; outline: none; user-select: text;
  }
  .folder-input::placeholder { color: var(--muted); font-weight: 500; }
  .opt-row { display: flex; align-items: center; gap: 10px; flex-wrap: wrap; }
  .opt-label { font-size: 11.5px; color: var(--sub); font-weight: 600; white-space: nowrap; }
  select {
    background: #F1F5F9; border: 1px solid var(--border); color: var(--text);
    border-radius: 8px; padding: 4px 8px; font-size: 11.5px; font-weight: 600;
    outline: none; cursor: pointer;
  }
  select:focus { border-color: var(--indigo); }

  /* SEGMENTED PILLS */
  .seg-group {
    display: flex; background: #F1F5F9; padding: 3px; border-radius: 10px; gap: 3px;
  }
  .seg-btn {
    flex: 1; border: none; background: transparent; color: var(--sub);
    padding: 5px 8px; border-radius: 8px; font-size: 11.5px; font-weight: 700;
    cursor: pointer; transition: all 0.15s ease; white-space: nowrap;
  }
  .seg-btn.active {
    background: var(--indigo); color: #fff;
    box-shadow: 0 2px 6px rgba(79, 70, 229, 0.25);
  }

  /* DEVICE LIST */
  .device-list {
    flex: 1; overflow-y: auto; display: flex; flex-direction: column; gap: 5px;
    padding-right: 3px;
  }
  .device-empty {
    margin: auto; text-align: center; color: var(--muted); font-size: 12px; line-height: 1.5;
  }
  .dev-row {
    display: flex; align-items: center; gap: 8px;
    background: var(--card-soft); border: 1px solid var(--border);
    border-radius: 11px; padding: 5px 9px; transition: background 0.15s;
  }
  .dev-row:hover { background: #F1F5F9; }
  .dev-bar { width: 6px; height: 24px; border-radius: 4px; flex-shrink: 0; }
  .dev-name { font-weight: 700; font-size: 12px; color: var(--text); flex: 1; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .dev-count { font-size: 10.5px; font-weight: 700; color: var(--sub); background: #E2E8F0; padding: 2px 7px; border-radius: 99px; }
  .role-chip {
    border: none; padding: 4px 9px; border-radius: 8px; font-size: 11px; font-weight: 700;
    cursor: pointer; transition: filter 0.15s;
  }
  .role-chip:hover { filter: brightness(0.95); }
  .track-chip {
    font-family: Consolas, monospace; font-size: 11px; font-weight: 800;
    padding: 3px 8px; border-radius: 7px; min-width: 58px; text-align: center;
  }
  .mini-seg { display: flex; background: #E2E8F0; padding: 2px; border-radius: 8px; gap: 2px; }
  .mini-seg button {
    border: none; background: transparent; color: var(--sub);
    padding: 3px 7px; border-radius: 6px; font-size: 10.5px; font-weight: 700; cursor: pointer;
  }
  .mini-seg button.on-clean { background: #10B981; color: #fff; }
  .mini-seg button.on-mute  { background: #F59E0B; color: #fff; }
  .mini-seg button.on-strip { background: #64748B; color: #fff; }

  /* KPI & CTA CARD */
  .kpi-grid { display: grid; grid-template-columns: 1fr 1fr; gap: 6px; }
  .kpi-box {
    border-radius: 11px; padding: 6px 10px; display: flex; flex-direction: column; gap: 1px;
  }
  .kpi-lbl { font-size: 9.5px; font-weight: 800; letter-spacing: 0.2px; opacity: 0.85; }
  .kpi-val { font-size: 15px; font-weight: 800; }
  .cta-wrap { margin-top: auto; display: flex; flex-direction: column; gap: 5px; }
  .status-line { font-size: 11px; color: var(--sub); white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
  .prog-track { height: 7px; background: #E2E8F0; border-radius: 99px; overflow: hidden; }
  .prog-fill { height: 100%; width: 0%; background: linear-gradient(90deg, #4F46E5, #14B8A6); transition: width 0.2s ease; }
  .btn-cta { width: 100%; justify-content: center; padding: 9px 14px; font-size: 13px; border-radius: 11px; }

  /* TIMELINE HERO CARD */
  .timeline-card {
    flex: 1; min-height: 0;
    background: var(--card); border: 1px solid var(--border);
    border-radius: 18px; padding: 10px 14px; box-shadow: var(--shadow);
    display: flex; flex-direction: column; gap: 7px;
  }
  .tl-controls { display: flex; align-items: center; gap: 10px; flex-wrap: wrap; }
  .switch-lbl { display: inline-flex; align-items: center; gap: 6px; font-size: 11.5px; font-weight: 600; color: var(--sub); cursor: pointer; }
  .canvas-wrap {
    flex: 1; min-height: 0; position: relative;
    background: #FAFBFD; border: 1px solid var(--border); border-radius: 13px; overflow: hidden;
  }
  canvas#tlCanvas { width: 100%; height: 100%; display: block; cursor: grab; }
  canvas#tlCanvas:active { cursor: grabbing; }
  .inspector-bar {
    background: #F1F5F9; border-radius: 10px; padding: 6px 12px;
    font-size: 11.5px; font-weight: 600; color: var(--sub);
    display: flex; align-items: center; justify-content: space-between; gap: 12px;
  }

  /* LOG MODAL */
  .modal-backdrop {
    position: fixed; inset: 0; background: rgba(15, 23, 42, 0.35);
    backdrop-filter: blur(3px); display: none; align-items: center; justify-content: center; z-index: 50;
  }
  .modal-box {
    width: 760px; max-width: 92vw; height: 460px; background: #fff;
    border-radius: 18px; border: 1px solid var(--border);
    box-shadow: 0 20px 50px rgba(15, 23, 42, 0.18);
    display: flex; flex-direction: column; padding: 14px 16px; gap: 10px;
  }
  .log-pre {
    flex: 1; background: #F8FAFC; border: 1px solid var(--border); border-radius: 12px;
    padding: 10px 12px; font-family: Consolas, monospace; font-size: 11.5px; color: #1E293B;
    overflow-y: auto; white-space: pre-wrap; user-select: text;
  }
</style>
</head>
<body>
<div class="app-shell">
  <!-- TOP HEADER -->
  <div class="topbar">
    <div class="brand">
      <div class="logo-pill">⚡</div>
      <h1>AudioSync Pro</h1>
      <span class="tag-pill">PASTEL BENTO • 1 MÁY = 1 TRACK</span>
      <span id="toastPill" class="toast-pill"></span>
    </div>
    <div class="top-actions">
      <button class="btn btn-demo" onclick="loadInteractiveDemo()">🎲 Chạy thử dữ liệu Demo</button>
      <button id="btnOpenDir" class="btn btn-mint" disabled onclick="openExportDir()">📂 Mở thư mục chứa XML</button>
      <button class="btn" onclick="toggleLogModal(true)">📋 Nhật ký kỹ thuật</button>
    </div>
  </div>

  <!-- ROW 1: CARD 1 & CARD 2 -->
  <div class="bento-top">
    <div class="card">
      <div class="card-hdr">
        <span class="card-title">1. Thư mục buổi quay & Mốc đồng bộ</span>
        <span id="folderSummary" class="card-hint">Chọn hoặc dán đường dẫn thư mục gốc</span>
      </div>
      <div class="folder-box">
        <span>📁</span>
        <input id="pathInput" class="folder-input" type="text" placeholder="Dán đường dẫn thư mục buổi quay vào đây hoặc bấm Chọn thư mục..." onkeydown="if(event.key==='Enter') loadFromInput()" />
        <button class="btn btn-primary" style="padding:5px 12px;" onclick="browseFolder()">Chọn thư mục...</button>
      </div>
      <div class="opt-row">
        <span class="opt-label">Track chuẩn (Master):</span>
        <select id="masterSelect" style="min-width:195px;" onchange="onMasterChange()">
          <option value="">Chưa chọn dự án</option>
        </select>
        <span class="opt-label" style="margin-left:8px;">FPS Timeline:</span>
        <select id="fpsSelect" onchange="pushSettings()">
          <option value="Auto">Auto</option>
          <option value="23.976">23.976</option>
          <option value="24">24</option>
          <option value="25">25</option>
          <option value="29.97">29.97</option>
          <option value="30">30</option>
          <option value="50">50</option>
          <option value="59.94">59.94</option>
          <option value="60">60</option>
        </select>
      </div>
    </div>

    <div class="card">
      <div class="card-hdr">
        <span class="card-title">2. Phần mềm dựng & Tối ưu Timeline gọn</span>
        <span class="card-hint">DaVinci Resolve + Premiere Pro</span>
      </div>
      <div class="seg-group" id="nleGroup">
        <button class="seg-btn active" data-val="both" onclick="setNle('both')">Cả Resolve + Premiere</button>
        <button class="seg-btn" data-val="resolve" onclick="setNle('resolve')">DaVinci Resolve</button>
        <button class="seg-btn" data-val="premiere" onclick="setNle('premiere')">Adobe Premiere Pro</button>
      </div>
      <div class="opt-row" style="justify-content:space-between;">
        <div style="display:flex;align-items:center;gap:6px;">
          <span class="opt-label" style="color:var(--indigo);font-weight:800;">Chế độ Track:</span>
          <select id="layoutSelect" style="background:#EEF2FF;color:#4338CA;border-color:#C7D2FE;" onchange="onLayoutModeChange()">
            <option value="single_track">✨ 1 Máy = 1 Track Gọn (Tự cắt khít mép)</option>
            <option value="multi_lane">Cổ điển: Tách Track phụ khi đè giờ</option>
          </select>
        </div>
        <div style="display:flex;align-items:center;gap:6px;">
          <span class="opt-label">Z-Score:</span>
          <input id="zSlider" type="range" min="5" max="14" step="0.5" value="8.0" style="width:72px;accent-color:var(--indigo);" oninput="document.getElementById('zVal').innerText=parseFloat(this.value).toFixed(1);pushSettings();" />
          <span id="zVal" style="font-family:Consolas,monospace;font-weight:800;color:var(--indigo);width:28px;">8.0</span>
        </div>
      </div>
      <div class="opt-row" style="justify-content:space-between;">
        <div style="display:flex;align-items:center;gap:6px;">
          <span class="opt-label">Clock Drift:</span>
          <select id="driftSelect" onchange="pushSettings()">
            <option value="microcut">Auto: Micro-Cut + WAV 24-bit</option>
            <option value="timeremap">Time Remap XML + WAV 24-bit</option>
            <option value="report_only">Chỉ đo Drift</option>
          </select>
        </div>
        <div style="display:flex;align-items:center;gap:6px;">
          <span class="opt-label">Tiếng nháp:</span>
          <select id="scratchSelect" onchange="pushSettings(true)">
            <option value="mute_and_disable">Mute + Disable Clip</option>
            <option value="mute_track_only">Chỉ Mute đầu Track</option>
            <option value="strip_scratch">Bỏ hẳn Tiếng Nháp</option>
          </select>
        </div>
      </div>
    </div>
  </div>

  <!-- ROW 2: CARD 3 (DEVICES) & CARD 4 (KPI + RUN) -->
  <div class="bento-mid">
    <div class="card" style="min-height:0;">
      <div class="card-hdr">
        <span class="card-title">3. Danh sách thiết bị (Mỗi máy = 1 Track duy nhất)</span>
        <span style="font-size:11px;color:var(--muted);font-weight:600;">Bấm nhãn màu để đổi Vai trò • Gạt Giữ / Mute / Bỏ tiếng</span>
      </div>
      <div id="deviceList" class="device-list">
        <div class="device-empty">
          Chưa nạp thư mục quay thật.<br/>
          Bấm <b>Chọn thư mục...</b> ở Thẻ 1 hoặc bấm <b>🎲 Chạy thử dữ liệu Demo</b> ở góc phải trên để xem ngay hiệu ứng!
        </div>
      </div>
    </div>

    <div class="card">
      <div class="kpi-grid">
        <div class="kpi-box" style="background:#DCFCE7;color:#065F46;">
          <span class="kpi-lbl">CLIP KHỚP CHUẨN</span>
          <span id="kpiSynced" class="kpi-val">— / —</span>
        </div>
        <div class="kpi-box" style="background:#DBEAFE;color:#1E40AF;">
          <span class="kpi-lbl">TỔNG TRACK GỌN</span>
          <span id="kpiTracks" class="kpi-val">0V • 0A</span>
        </div>
        <div class="kpi-box" style="background:#FFEDD5;color:#9A3412;">
          <span class="kpi-lbl">CẮT KHÍT MÉP (1 TRACK)</span>
          <span id="kpiTrimmed" class="kpi-val">0 điểm</span>
        </div>
        <div class="kpi-box" style="background:#F3E8FF;color:#6B21A8;">
          <span class="kpi-lbl">BÙ CLOCK DRIFT</span>
          <span id="kpiDrift" class="kpi-val">0 clip</span>
        </div>
      </div>

      <div class="cta-wrap">
        <div id="statusText" class="status-line">Sẵn sàng — Chọn thư mục dự án hoặc bấm Chạy thử Demo</div>
        <div class="prog-track"><div id="progFill" class="prog-fill"></div></div>
        <button id="btnRunSync" class="btn btn-primary btn-cta" onclick="runRealSync()">▶ BẮT ĐẦU SYNC ÂM + HÌNH & XUẤT XML</button>
      </div>
    </div>
  </div>

  <!-- ROW 3: PASTEL MULTI-TRACK TIMELINE -->
  <div class="timeline-card">
    <div class="card-hdr">
      <div style="display:flex;align-items:center;gap:10px;">
        <span class="card-title">4. Pastel Timeline Trực Quan (Khớp Hình & Gai Sóng Âm)</span>
        <span id="tlBadge" class="tag-pill" style="background:#E2E8F0;color:#475569;border-color:#CBD5E1;">CHỜ DỮ LIỆU</span>
      </div>
      <div class="tl-controls">
        <button id="btnReplay" class="btn" style="padding:4px 10px;background:#EEF2FF;color:#4F46E5;border-color:#C7D2FE;font-weight:700;" disabled onclick="startSyncAnimation()">▶ Phát lại hiệu ứng khớp Âm + Hình</button>
        <select id="animSpeedSelect" style="padding:3px 7px;">
          <option value="0.5">0.5x Soi kỹ</option>
          <option value="1.0" selected>1.0x Chuẩn</option>
          <option value="2.0">2.0x Nhanh</option>
        </select>
        <label class="switch-lbl">
          <input id="chkHideScratch" type="checkbox" style="accent-color:var(--indigo);" onchange="drawTimeline()" />
          Ẩn Tiếng Nháp
        </label>
        <div style="display:flex;align-items:center;gap:5px;">
          <span class="opt-label">Zoom:</span>
          <input id="zoomRange" type="range" min="1" max="8" step="0.1" value="1" style="width:92px;accent-color:var(--indigo);" oninput="setZoom(parseFloat(this.value))" />
          <span id="zoomLbl" style="font-family:Consolas,monospace;font-weight:800;color:var(--indigo);width:34px;">1.0x</span>
        </div>
      </div>
    </div>

    <div class="canvas-wrap" id="canvasWrap">
      <canvas id="tlCanvas"></canvas>
    </div>

    <div class="inspector-bar">
      <span id="inspectorText">💡 Rê hoặc bấm vào từng khối Clip trên Timeline để xem Timecode, điểm khớp Z-Score, bù Clock Drift (ppm) & điểm cắt khít mép.</span>
      <span style="font-size:11px;color:var(--muted);white-space:nowrap;">Ctrl + Lăn chuột: Thu phóng • Kéo chuột: Trượt ngang</span>
    </div>
  </div>
</div>

<!-- LOG MODAL -->
<div id="logModal" class="modal-backdrop" onclick="if(event.target===this) toggleLogModal(false)">
  <div class="modal-box">
    <div class="card-hdr">
      <span class="card-title">Nhật ký kỹ thuật DSP, Z-Score, Clock Drift & Gộp 1 Track</span>
      <button class="btn" onclick="toggleLogModal(false)">Đóng ✕</button>
    </div>
    <pre id="logPre" class="log-pre">Chưa có nhật ký xử lý.</pre>
  </div>
</div>

<script>
const HEADER_W = 192;
const RULER_H = 26;
const ROW_H = 40;
const ROW_GAP = 6;

let appState = { nle: 'both', isDemo: false };
let tlMode = 'empty'; // 'empty' | 'preview' | 'synced'
let vTracks = [];
let aTracks = [];
let totalSec = 100.0;
let unsyncedSec = null;

let zoom = 1.0;
let panPx = 0.0;
let scrollY = 0.0;
let contentH = 240;
let hoverX = null;
let selectedClip = null;
let hitBoxes = [];

let animReq = null;
let isAnimating = false;
let animStartMs = 0;
let animTotalMs = 2600;
let animSchedule = new Map();
let pollTimer = null;

const canvas = document.getElementById('tlCanvas');
const ctx = canvas.getContext('2d');

function formatTC(sec) {
  sec = Math.max(0, Number(sec) || 0);
  const h = Math.floor(sec / 3600);
  const m = Math.floor((sec % 3600) / 60);
  const s = (sec % 60).toFixed(1).padStart(4, '0');
  return h > 0 ? `${String(h).padStart(2,'0')}:${String(m).padStart(2,'0')}:${s}` : `${String(m).padStart(2,'0')}:${s}`;
}

function roundRect(ctx, x, y, w, h, r) {
  const rad = Math.min(r, w / 2, h / 2);
  ctx.beginPath();
  ctx.moveTo(x + rad, y);
  ctx.arcTo(x + w, y, x + w, y + h, rad);
  ctx.arcTo(x + w, y + h, x, y + h, rad);
  ctx.arcTo(x, y + h, x, y, rad);
  ctx.arcTo(x, y, x + w, y, rad);
  ctx.closePath();
}

/* ==================== API BRIDGE TỚI PYTHON BACKEND ==================== */
async function apiCall(path, body = null) {
  const opts = body ? { method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify(body) } : { method: 'GET' };
  const res = await fetch(path, opts);
  return await res.json();
}

async function initApp() {
  try {
    const st = await apiCall('/api/init');
    if (st && st.settings) applySettingsToInputs(st.settings);
  } catch (e) {}
  // Tự động nạp bản Demo Pastel ngay khi mở app để giao diện sống động giống Demo 100%
  loadInteractiveDemo(false);
}

function applySettingsToInputs(s) {
  appState.nle = s.nle || 'both';
  document.querySelectorAll('#nleGroup .seg-btn').forEach(b => b.classList.toggle('active', b.dataset.val === appState.nle));
  document.getElementById('fpsSelect').value = s.fps || 'Auto';
  document.getElementById('layoutSelect').value = s.track_layout || 'single_track';
  document.getElementById('driftSelect').value = s.drift_mode || 'microcut';
  document.getElementById('scratchSelect').value = s.scratch_mode || 'mute_and_disable';
  document.getElementById('zSlider').value = s.z_thresh || 8.0;
  document.getElementById('zVal').innerText = Number(s.z_thresh || 8.0).toFixed(1);
}

function setNle(val) {
  appState.nle = val;
  document.querySelectorAll('#nleGroup .seg-btn').forEach(b => b.classList.toggle('active', b.dataset.val === val));
  pushSettings();
}

async function pushSettings(refreshPreview = false) {
  const payload = {
    nle: appState.nle,
    fps: document.getElementById('fpsSelect').value,
    track_layout: document.getElementById('layoutSelect').value,
    drift_mode: document.getElementById('driftSelect').value,
    scratch_mode: document.getElementById('scratchSelect').value,
    z_thresh: parseFloat(document.getElementById('zSlider').value)
  };
  if (appState.isDemo) {
    loadInteractiveDemo(false);
    return;
  }
  const resp = await apiCall('/api/settings', payload);
  if (refreshPreview && resp.state) renderProjectState(resp.state);
}

function onLayoutModeChange() {
  if (appState.isDemo) {
    loadInteractiveDemo(true);
  } else {
    pushSettings(true);
  }
}

async function browseFolder() {
  const resp = await apiCall('/api/browse', {});
  if (resp.cancelled) return;
  if (!resp.ok) { alert(resp.error || 'Không thể mở thư mục.'); return; }
  appState.isDemo = false;
  renderProjectState(resp.state);
}

async function loadFromInput() {
  const p = document.getElementById('pathInput').value.trim();
  if (!p) return;
  const resp = await apiCall('/api/load_path', { path: p });
  if (!resp.ok) { alert(resp.error); return; }
  appState.isDemo = false;
  renderProjectState(resp.state);
}

async function onMasterChange() {
  if (appState.isDemo) return;
  const m = document.getElementById('masterSelect').value;
  const resp = await apiCall('/api/update_device', { master_folder: m });
  if (resp.ok) renderProjectState(resp.state);
}

async function cycleDeviceRole(folder) {
  if (appState.isDemo) return;
  const resp = await apiCall('/api/update_device', { folder, action: 'cycle_role' });
  if (resp.ok) renderProjectState(resp.state);
}

async function setDeviceAudio(folder, audio_state) {
  if (appState.isDemo) {
    const t = aTracks.find(x => x.folder === folder);
    if (t) { t.is_muted = (audio_state === 'mute'); drawTimeline(); }
    return;
  }
  const resp = await apiCall('/api/update_device', { folder, action: 'set_audio', audio_state });
  if (resp.ok) renderProjectState(resp.state);
}

function renderProjectState(st) {
  document.getElementById('pathInput').value = st.project_dir || '';
  document.getElementById('folderSummary').innerText = `${st.devices.length} thiết bị • ${st.total_clips} clip`;
  document.getElementById('btnOpenDir').disabled = !st.can_open_export;

  const sel = document.getElementById('masterSelect');
  sel.innerHTML = '';
  st.folder_list.forEach(fn => {
    const opt = document.createElement('option');
    opt.value = fn; opt.innerText = fn;
    if (fn === st.master_folder) opt.selected = true;
    sel.appendChild(opt);
  });

  renderDeviceRows(st.devices);
  document.getElementById('kpiSynced').innerText = `— / ${st.total_clips}`;
  document.getElementById('kpiTracks').innerText = `${st.v_count}V • ${st.a_count}A`;
  document.getElementById('kpiTrimmed').innerText = '0 điểm';
  document.getElementById('kpiDrift').innerText = '0 clip';
  document.getElementById('toastPill').style.display = 'none';

  buildPreviewTracksFromDevices(st.devices);
}

function renderDeviceRows(devices) {
  const box = document.getElementById('deviceList');
  if (!devices || !devices.length) {
    box.innerHTML = '<div class="device-empty">Chưa có thiết bị nào được nạp.</div>';
    return;
  }
  box.innerHTML = '';
  devices.forEach(d => {
    const row = document.createElement('div');
    row.className = 'dev-row';
    const star = d.is_master ? '★ ' : '';
    const opts = d.has_video ? [['clean','Giữ tiếng'],['mute','Mute nháp'],['strip','Bỏ tiếng']] : [['clean','Giữ tiếng'],['mute','Mute nháp']];
    const segHtml = opts.map(([k, lbl]) => {
      const cls = d.audio_state === k ? `on-${k}` : '';
      return `<button class="${cls}" onclick="setDeviceAudio('${d.folder.replace(/'/g,"\\'")}', '${k}')">${lbl}</button>`;
    }).join('');

    row.innerHTML = `
      <div class="dev-bar" style="background:${d.stroke}"></div>
      <div class="dev-name" style="color:${d.is_master ? '#4F46E5' : '#1E293B'}">${star}${d.folder}</div>
      <span class="dev-count">${d.count} clip</span>
      <button class="role-chip" style="background:${d.fill};color:${d.text};" onclick="cycleDeviceRole('${d.folder.replace(/'/g,"\\'")}')">${d.role_label}</button>
      <span class="track-chip" style="background:${d.fill};color:${d.text};">${d.track_badge}</span>
      <div class="mini-seg">${segHtml}</div>
    `;
    box.appendChild(row);
  });
}

function buildPreviewTracksFromDevices(devices) {
  stopAnim();
  tlMode = 'preview';
  totalSec = 100.0;
  unsyncedSec = null;
  const fakeWf = [0.30,0.75,0.50,0.92,0.42,0.84,0.58,0.34,0.68,0.95,0.48,0.30];
  vTracks = [];
  aTracks = [];
  const scratchMode = document.getElementById('scratchSelect').value;

  devices.filter(d => d.has_video).forEach((d, i) => {
    const n = Math.min(5, Math.max(1, d.count));
    const span = 88 / n;
    const clips = [];
    for (let b = 0; b < n; b++) {
      const s = 4 + b * span, e = s + span * 0.85;
      clips.push({ uid: i*10+b, name: `${d.folder} (${d.count} clip)`, folder: d.folder, track_code: `V${i+1}`, pre_s: s, pre_e: e, target_s: s, target_e: e, cur_s: s, cur_e: e, wf: d.role==='DRONE'?[]:fakeWf });
    }
    vTracks.push({ code: `V${i+1}`, folder: d.folder, role_short: d.role_short, stroke: d.stroke, fill: d.fill, wave: d.wave, text: d.text, badge: d.badge, is_muted: false, clips });
  });

  devices.filter(d => d.audio_state !== 'strip' && !(d.audio_state === 'mute' && scratchMode === 'strip_scratch')).forEach((d, i) => {
    const n = d.role === 'MIXER' ? 1 : Math.min(5, Math.max(1, d.count));
    const span = 90 / n;
    const clips = [];
    for (let b = 0; b < n; b++) {
      const s = 3 + b * span, e = s + span * (n===1 ? 0.96 : 0.85);
      clips.push({ uid: 100+i*10+b, name: `${d.folder} (${d.count} file)`, folder: d.folder, track_code: `A${i+1}`, pre_s: s, pre_e: e, target_s: s, target_e: e, cur_s: s, cur_e: e, wf: fakeWf });
    }
    aTracks.push({ code: `A${i+1}`, folder: d.folder, role_short: d.role_short, stroke: d.stroke, fill: d.fill, wave: d.wave, text: d.text, badge: d.badge, is_muted: d.audio_state === 'mute', clips });
  });

  setBadge('XEM TRƯỚC CẤU TRÚC 1 MÁY = 1 TRACK', '#EEF2FF', '#4F46E5');
  document.getElementById('btnReplay').disabled = true;
  document.getElementById('inspectorText').innerText = '✨ Đã gom gọn mỗi máy vào 1 Track! Bấm nút BẮT ĐẦU SYNC ở bên phải để tách sóng âm FFmpeg và khớp vị trí.';
  drawTimeline();
}

/* ==================== CHẠY SYNC THẬT QUA PYTHON + FFMPEG ==================== */
async function runRealSync() {
  if (appState.isDemo) {
    startSyncAnimation();
    return;
  }
  const resp = await apiCall('/api/start_sync', {});
  if (!resp.ok) { alert(resp.error); return; }

  document.getElementById('btnRunSync').disabled = true;
  document.getElementById('btnRunSync').innerText = '⏳ ĐANG TÁCH SÓNG ÂM FFMPEG & ĐỐI CHIẾU...';
  setBadge('ĐANG XỬ LÝ SÓNG ÂM ĐA LUỒNG...', '#FEF3C7', '#B45309');

  if (pollTimer) clearInterval(pollTimer);
  pollTimer = setInterval(pollSyncStatus, 180);
}

async function pollSyncStatus() {
  try {
    const st = await apiCall('/api/status');
    document.getElementById('progFill').style.width = `${Math.round((st.progress || 0) * 100)}%`;
    document.getElementById('statusText').innerText = st.status_text || '';
    if (st.logs && st.logs.length) {
      document.getElementById('logPre').innerText = st.logs.join('\n');
    }

    if (!st.is_running) {
      clearInterval(pollTimer);
      pollTimer = null;
      document.getElementById('btnRunSync').disabled = false;
      document.getElementById('btnRunSync').innerText = '▶ BẮT ĐẦU SYNC ÂM + HÌNH & XUẤT XML';

      if (st.result) {
        applySyncResult(st.result);
      }
    }
  } catch (e) {}
}

function applySyncResult(r) {
  document.getElementById('kpiSynced').innerText = `${r.synced_count} / ${r.total_count}`;
  document.getElementById('kpiTracks').innerText = `${r.v_tracks.length}V • ${r.a_tracks.length}A`;
  document.getElementById('kpiTrimmed').innerText = `${r.trimmed_count} điểm`;
  document.getElementById('kpiDrift').innerText = `${r.drift_count} clip`;
  document.getElementById('btnOpenDir').disabled = false;

  const toast = document.getElementById('toastPill');
  toast.innerText = `✓ Đã xuất: ${r.exported_files.join(' & ')}`;
  toast.style.display = 'inline-block';

  vTracks = r.v_tracks;
  aTracks = r.a_tracks;
  totalSec = r.total_sec;
  unsyncedSec = r.unsynced_sec;
  tlMode = 'synced';
  document.getElementById('btnReplay').disabled = false;
  startSyncAnimation();
}

async function openExportDir() {
  await apiCall('/api/open_export_dir', {});
}

async function toggleLogModal(show) {
  const m = document.getElementById('logModal');
  if (show) {
    try {
      const st = await apiCall('/api/status');
      if (st.logs && st.logs.length) document.getElementById('logPre').innerText = st.logs.join('\n');
    } catch (e) {}
    m.style.display = 'flex';
  } else {
    m.style.display = 'none';
  }
}

/* ==================== BỘ DỮ LIỆU DEMO TƯƠNG TÁC GIỐNG HỆT WEB DEMO ==================== */
function sampleMasterWave(t0, t1, bins = 44) {
  const peaks = [0.8, 2.1, 2.4, 3.8, 4.2, 6.0, 6.4, 6.7, 8.1, 10.3, 10.8];
  const arr = [];
  for (let i = 0; i < bins; i++) {
    const t = t0 + (t1 - t0) * (i / Math.max(1, bins - 1));
    let v = 0.14 + 0.08 * Math.abs(Math.sin(t * 7.3));
    for (const p of peaks) {
      const d = Math.abs(t - p);
      if (d < 0.36) v = Math.max(v, 0.96 * Math.exp(-(d * d) / 0.032));
    }
    arr.push(Number(Math.min(1, v).toFixed(3)));
  }
  return arr;
}

function loadInteractiveDemo(autoAnimate = true) {
  appState.isDemo = true;
  const singleTrack = document.getElementById('layoutSelect').value === 'single_track';
  const stripScratch = document.getElementById('scratchSelect').value === 'strip_scratch';

  document.getElementById('pathInput').value = '[Chế độ Demo] D:\\Job_SuKien_4K_MultiCam (Bấm Chọn thư mục... để nạp file thật)';
  document.getElementById('folderSummary').innerText = '5 thiết bị • 13 clip mẫu';
  const sel = document.getElementById('masterSelect');
  sel.innerHTML = '<option>01_Ban_Mixer</option>';

  const demoDevs = [
    { folder:'01_Ban_Mixer', role:'MIXER', role_label:'Mixer / Soundboard', role_short:'MIXER', audio_state:'clean', has_video:false, count:1, is_master:true, track_badge:'A1', stroke:'#10B981', fill:'#DCFCE7', wave:'#34D399', text:'#065F46', badge:'#A7F3D0' },
    { folder:'02_Mic_Cai_Ao_DJI', role:'LAV', role_label:'Mic cài áo / Wireless', role_short:'MIC CÀI ÁO', audio_state:'clean', has_video:false, count:3, is_master:false, track_badge:'A2', stroke:'#14B8A6', fill:'#CCFBF1', wave:'#2DD4BF', text:'#115E59', badge:'#99F6E4' },
    { folder:'03_Cam_A_Chinh_4K', role:'CAM_MAIN', role_label:'Máy chính (Cam A)', role_short:'CAM CHÍNH', audio_state:stripScratch?'strip':'mute', has_video:true, count:3, is_master:false, track_badge:stripScratch?'V1':'V1 + A3•M', stroke:'#3B82F6', fill:'#DBEAFE', wave:'#60A5FA', text:'#1E40AF', badge:'#BFDBFE' },
    { folder:'04_Cam_B_Gimbal', role:'CAM_SUB', role_label:'Máy phụ (Cam B/C)', role_short:'CAM PHỤ', audio_state:stripScratch?'strip':'mute', has_video:true, count:4, is_master:false, track_badge:stripScratch?'V2':'V2 + A4•M', stroke:'#F97316', fill:'#FFEDD5', wave:'#FB923C', text:'#9A3412', badge:'#FED7AA' },
    { folder:'05_Flycam_BRoll', role:'DRONE', role_label:'Flycam / B-Roll', role_short:'FLYCAM', audio_state:'strip', has_video:true, count:2, is_master:false, track_badge:'V3', stroke:'#EC4899', fill:'#FCE7F3', wave:'#F472B6', text:'#9D174D', badge:'#FBCFE8' }
  ];
  renderDeviceRows(demoDevs);

  totalSec = 14.2;
  unsyncedSec = 12.3;

  const camAClips = [
    { uid:11, name:'C0001_CamA.MP4', folder:'03_Cam_A_Chinh_4K', track_code:'V1', pre_s:0.0, pre_e:4.5, target_s:0.2, target_e:4.7, z_score:19.4, drift_ppm:0, drift_note:'', trimmed:false, wf:sampleMasterWave(0.2,4.7,54) },
    { uid:12, name:'C0002_CamA.MP4', folder:'03_Cam_A_Chinh_4K', track_code:'V1', pre_s:4.7, pre_e:8.6, target_s:5.1, target_e:9.0, z_score:18.1, drift_ppm:0, drift_note:'', trimmed:false, wf:sampleMasterWave(5.1,9.0,48) },
    { uid:13, name:'C0003_CamA.MP4', folder:'03_Cam_A_Chinh_4K', track_code:'V1', pre_s:8.8, pre_e:11.5, target_s:9.3, target_e:12.0, z_score:18.7, drift_ppm:-12.4, drift_note:'Ổn định', trimmed:false, wf:sampleMasterWave(9.3,12.0,40) }
  ];

  const camBClips1Track = [
    { uid:21, name:'B001_Gimbal.MP4', folder:'04_Cam_B_Gimbal', track_code:'V2', pre_s:0.0, pre_e:2.1, target_s:0.6, target_e:2.5, z_score:15.8, drift_ppm:0, drift_note:'', trimmed:true, wf:sampleMasterWave(0.6,2.5,32) },
    { uid:22, name:'B002_Gimbal.MP4', folder:'04_Cam_B_Gimbal', track_code:'V2', pre_s:2.3, pre_e:4.3, target_s:2.5, target_e:4.5, z_score:16.4, drift_ppm:0, drift_note:'', trimmed:true, wf:sampleMasterWave(2.5,4.5,32) },
    { uid:23, name:'B003_Gimbal.MP4', folder:'04_Cam_B_Gimbal', track_code:'V2', pre_s:4.5, pre_e:7.0, target_s:5.6, target_e:8.1, z_score:16.9, drift_ppm:34.2, drift_note:'Micro-Cut (1/2)', trimmed:false, wf:sampleMasterWave(5.6,8.1,38) },
    { uid:24, name:'B004_Gimbal.MP4', folder:'04_Cam_B_Gimbal', track_code:'V2', pre_s:7.2, pre_e:9.2, target_s:9.7, target_e:11.7, z_score:15.2, drift_ppm:34.2, drift_note:'Micro-Cut (2/2)', trimmed:false, wf:sampleMasterWave(9.7,11.7,32) }
  ];

  const droneClips = [
    { uid:31, name:'DJI_001_SQ.MP4', folder:'05_Flycam_BRoll', track_code:'V3', pre_s:0.0, pre_e:0.8, target_s:12.5, target_e:13.2, z_score:0, drift_ppm:0, drift_note:'', is_unsynced:true, wf:[] },
    { uid:32, name:'DJI_002_SQ.MP4', folder:'05_Flycam_BRoll', track_code:'V3', pre_s:1.0, pre_e:1.8, target_s:13.3, target_e:14.0, z_score:0, drift_ppm:0, drift_note:'', is_unsynced:true, wf:[] }
  ];

  vTracks = [
    { code:'V1', folder:'03_Cam_A_Chinh_4K', role_short:'CAM CHÍNH', stroke:'#3B82F6', fill:'#DBEAFE', wave:'#60A5FA', text:'#1E40AF', badge:'#BFDBFE', is_muted:false, clips:JSON.parse(JSON.stringify(camAClips)) }
  ];

  if (singleTrack) {
    vTracks.push({ code:'V2', folder:'04_Cam_B_Gimbal', role_short:'CAM PHỤ', stroke:'#F97316', fill:'#FFEDD5', wave:'#FB923C', text:'#9A3412', badge:'#FED7AA', is_muted:false, clips:JSON.parse(JSON.stringify(camBClips1Track)) });
    vTracks.push({ code:'V3', folder:'05_Flycam_BRoll', role_short:'FLYCAM', stroke:'#EC4899', fill:'#FCE7F3', wave:'#F472B6', text:'#9D174D', badge:'#FBCFE8', is_muted:false, clips:JSON.parse(JSON.stringify(droneClips)) });
  } else {
    // Minh họa chế độ cũ tách thêm Track phụ khi clip B001 và B002 đè mép thời gian
    const bLane1 = [ { ...camBClips1Track[0], target_e:2.85, trimmed:false }, camBClips1Track[2], camBClips1Track[3] ];
    const bLane2 = [ { ...camBClips1Track[1], track_code:'V3', trimmed:false } ];
    vTracks.push({ code:'V2', folder:'04_Cam_B_Gimbal (1)', role_short:'CAM PHỤ', stroke:'#F97316', fill:'#FFEDD5', wave:'#FB923C', text:'#9A3412', badge:'#FED7AA', is_muted:false, clips:JSON.parse(JSON.stringify(bLane1)) });
    vTracks.push({ code:'V3', folder:'04_Cam_B_Gimbal (2)', role_short:'TRACK PHỤ', stroke:'#F97316', fill:'#FFEDD5', wave:'#FB923C', text:'#9A3412', badge:'#FED7AA', is_muted:false, clips:JSON.parse(JSON.stringify(bLane2)) });
    vTracks.push({ code:'V4', folder:'Unsynced B-Roll', role_short:'B-ROLL', stroke:'#EC4899', fill:'#FCE7F3', wave:'#F472B6', text:'#9D174D', badge:'#FBCFE8', is_muted:false, clips:JSON.parse(JSON.stringify(droneClips)) });
  }

  aTracks = [
    {
      code:'A1', folder:'01_Ban_Mixer', role_short:'MIXER', stroke:'#10B981', fill:'#DCFCE7', wave:'#34D399', text:'#065F46', badge:'#A7F3D0', is_muted:false,
      clips:[{ uid:1, name:'ZOOM0001_Mixer.WAV', folder:'01_Ban_Mixer', track_code:'A1', pre_s:0.0, pre_e:12.1, target_s:0.0, target_e:12.1, z_score:99.9, drift_ppm:0, drift_note:'', is_master:true, wf:sampleMasterWave(0.0,12.1,115) }]
    },
    {
      code:'A2', folder:'02_Mic_Cai_Ao_DJI', role_short:'MIC CÀI ÁO', stroke:'#14B8A6', fill:'#CCFBF1', wave:'#2DD4BF', text:'#115E59', badge:'#99F6E4', is_muted:false,
      clips:[
        { uid:2, name:'DJI_01_MC.WAV', folder:'02_Mic_Cai_Ao_DJI', track_code:'A2', pre_s:0.0, pre_e:3.6, target_s:0.5, target_e:4.1, z_score:22.4, drift_ppm:28.4, drift_note:'WAV 24-bit', wf:sampleMasterWave(0.5,4.1,48) },
        { uid:3, name:'DJI_02_LeChinh.WAV', folder:'02_Mic_Cai_Ao_DJI', track_code:'A2', pre_s:3.8, pre_e:7.4, target_s:5.1, target_e:8.7, z_score:21.1, drift_ppm:28.4, drift_note:'WAV 24-bit', wf:sampleMasterWave(5.1,8.7,48) },
        { uid:4, name:'DJI_03_KetLe.WAV', folder:'02_Mic_Cai_Ao_DJI', track_code:'A2', pre_s:7.6, pre_e:10.1, target_s:9.4, target_e:11.9, z_score:21.8, drift_ppm:28.4, drift_note:'WAV 24-bit', wf:sampleMasterWave(9.4,11.9,36) }
      ]
    }
  ];

  if (!stripScratch) {
    aTracks.push({
      code:'A3', folder:'03_Cam_A_Chinh_4K', role_short:'TIẾNG NHÁP', stroke:'#3B82F6', fill:'#DBEAFE', wave:'#60A5FA', text:'#1E40AF', badge:'#BFDBFE', is_muted:true,
      clips: JSON.parse(JSON.stringify(camAClips)).map(c => ({...c, track_code:'A3'}))
    });
    aTracks.push({
      code:'A4', folder:'04_Cam_B_Gimbal', role_short:'TIẾNG NHÁP', stroke:'#F97316', fill:'#FFEDD5', wave:'#FB923C', text:'#9A3412', badge:'#FED7AA', is_muted:true,
      clips: JSON.parse(JSON.stringify(camBClips1Track)).map(c => ({...c, track_code:'A4'}))
    });
  }

  document.getElementById('kpiSynced').innerText = '11 / 13';
  document.getElementById('kpiTracks').innerText = `${vTracks.length}V • ${aTracks.length}A`;
  document.getElementById('kpiTrimmed').innerText = singleTrack ? '1 điểm' : '0 (Đẻ track)';
  document.getElementById('kpiDrift').innerText = '2 thiết bị';
  document.getElementById('progFill').style.width = '100%';
  document.getElementById('statusText').innerText = 'Đang hiển thị dữ liệu Demo Pastel — Bấm Chọn thư mục... ở Thẻ 1 khi muốn Sync video thật';

  tlMode = 'synced';
  document.getElementById('btnReplay').disabled = false;
  if (autoAnimate) startSyncAnimation();
  else { snapAllClips(); drawTimeline(); }
}

/* ==================== ĐỘNG CƠ DIỄN HOẠT 60FPS KHỚP HÌNH + TIẾNG ==================== */
function setBadge(text, bg, color) {
  const b = document.getElementById('tlBadge');
  b.innerText = text;
  b.style.background = bg;
  b.style.color = color;
  b.style.borderColor = color + '44';
}

function stopAnim() {
  if (animReq) cancelAnimationFrame(animReq);
  animReq = null;
  isAnimating = false;
}

function snapAllClips() {
  [...vTracks, ...aTracks].forEach(tr => tr.clips.forEach(c => {
    c.cur_s = c.target_s; c.cur_e = c.target_e; c.state = 'locked'; c.flash = 0;
  }));
}

function startSyncAnimation() {
  if (tlMode !== 'synced') return;
  stopAnim();
  const spd = parseFloat(document.getElementById('animSpeedSelect').value || '1.0');
  const uids = [];
  const seen = new Set();

  [...vTracks, ...aTracks].forEach(tr => tr.clips.forEach(c => {
    if (c.is_master) {
      c.cur_s = c.target_s; c.cur_e = c.target_e; c.state = 'locked'; c.flash = 0;
    } else {
      c.cur_s = c.pre_s; c.cur_e = c.pre_e; c.state = 'waiting'; c.flash = 0;
      if (!seen.has(c.uid)) { seen.add(c.uid); uids.push(c.uid); }
    }
  }));

  const n = Math.max(1, uids.length);
  const flightMs = 760 / spd;
  const staggerTotalMs = Math.min(2400 / spd, Math.max(420 / spd, n * (175 / spd)));
  const stepMs = n <= 1 ? 0 : staggerTotalMs / (n - 1);

  animSchedule.clear();
  uids.forEach((uid, i) => animSchedule.set(uid, { delay: i * stepMs, dur: flightMs }));
  animTotalMs = staggerTotalMs + flightMs + 420;
  animStartMs = performance.now();
  isAnimating = true;

  setBadge('⚡ ĐANG TRƯỢT KHỚP SÓNG ÂM & KHUNG HÌNH...', '#FEF3C7', '#B45309');
  document.getElementById('inspectorText').innerText = '🎬 Các cặp Khung hình Video và Sóng âm liên kết đang trượt dò tương quan chéo và khóa thẳng hàng với Track gốc...';
  animReq = requestAnimationFrame(tickAnim);
}

function tickAnim(now) {
  const elapsed = now - animStartMs;
  let active = false;

  [...vTracks, ...aTracks].forEach(tr => tr.clips.forEach(c => {
    if (c.is_master) return;
    const sc = animSchedule.get(c.uid) || { delay: 0, dur: 650 };
    const lt = elapsed - sc.delay;
    const durSec = c.target_e - c.target_s;

    if (lt <= 0) {
      c.cur_s = c.pre_s; c.cur_e = c.pre_s + durSec; c.state = 'waiting'; c.flash = 0;
      active = true;
    } else if (lt < sc.dur) {
      const u = lt / sc.dur;
      const ease = 1 - Math.pow(1 - u, 3);
      const hunt = Math.sin(u * Math.PI * 3) * Math.pow(1 - u, 2) * (totalSec * 0.012);
      c.cur_s = Math.max(0, c.pre_s + (c.target_s - c.pre_s) * ease + hunt);
      c.cur_e = c.cur_s + durSec;
      c.state = 'sliding'; c.flash = 0;
      active = true;
    } else {
      c.cur_s = c.target_s; c.cur_e = c.target_e; c.state = 'locked';
      const after = lt - sc.dur;
      if (after < 380) { c.flash = 1 - (after / 380); active = true; }
      else c.flash = 0;
    }
  }));

  drawTimeline();

  if (active && elapsed < animTotalMs) {
    animReq = requestAnimationFrame(tickAnim);
  } else {
    isAnimating = false;
    snapAllClips();
    setBadge('✓ ĐÃ KHỚP SÓNG ÂM & HÌNH CHUẨN FRAME', '#DCFCE7', '#065F46');
    document.getElementById('inspectorText').innerText = '✅ Đồng bộ hoàn tất! Mỗi máy nằm gọn trên đúng 1 Track. Rê hoặc bấm vào từng Clip để xem Z-Score, Clock Drift & vết cắt khít mép.';
    drawTimeline();
  }
}

/* ==================== VẼ RETINA CANVAS PASTEL TIMELINE ==================== */
function setZoom(val) {
  zoom = Math.max(1.0, Math.min(8.0, val));
  document.getElementById('zoomRange').value = zoom;
  document.getElementById('zoomLbl').innerText = zoom.toFixed(1) + 'x';
  clampPan();
  drawTimeline();
}

function clampPan() {
  const rect = canvas.getBoundingClientRect();
  const availW = Math.max(120, rect.width - HEADER_W - 16);
  const maxPan = Math.max(0, availW * zoom - availW);
  panPx = Math.max(0, Math.min(panPx, maxPan));
  const maxScrollY = Math.max(0, contentH - rect.height);
  scrollY = Math.max(0, Math.min(scrollY, maxScrollY));
}

function drawTimeline() {
  const wrap = document.getElementById('canvasWrap');
  const rect = wrap.getBoundingClientRect();
  const dpr = window.devicePixelRatio || 1;
  const W = Math.max(300, rect.width);
  const H = Math.max(160, rect.height);

  if (canvas.width !== Math.floor(W * dpr) || canvas.height !== Math.floor(H * dpr)) {
    canvas.width = Math.floor(W * dpr);
    canvas.height = Math.floor(H * dpr);
  }
  ctx.save();
  ctx.scale(dpr, dpr);
  ctx.clearRect(0, 0, W, H);
  hitBoxes = [];

  if (tlMode === 'empty') {
    ctx.fillStyle = '#64748B';
    ctx.font = '700 13px "Segoe UI", sans-serif';
    ctx.textAlign = 'center';
    ctx.fillText('CHƯA NẠP THƯ MỤC BUỔI QUAY', W / 2, H / 2 - 6);
    ctx.restore();
    return;
  }

  const hideScratch = document.getElementById('chkHideScratch').checked;
  const visV = [...vTracks].reverse();
  const visA = aTracks.filter(t => !(hideScratch && t.is_muted));

  const topPad = 8;
  contentH = topPad + visV.length * (ROW_H + ROW_GAP) + RULER_H + 8 + visA.length * (ROW_H + ROW_GAP) + 10;
  clampPan();

  ctx.save();
  ctx.translate(0, -scrollY);

  const availW = Math.max(120, W - HEADER_W - 16);
  const virtualW = availW * zoom;
  const secToX = (s) => HEADER_W + (s / Math.max(0.01, totalSec)) * virtualW - panPx;

  // Vùng phân khu B-Roll cuối Track màu hồng phấn Pastel
  if (tlMode === 'synced' && unsyncedSec !== null) {
    const ux = Math.max(HEADER_W, secToX(unsyncedSec));
    if (ux < W) {
      ctx.fillStyle = '#FDF2F8';
      ctx.fillRect(ux, 0, W - ux, Math.max(H, contentH));
      ctx.strokeStyle = '#F472B6';
      ctx.setLineDash([4, 3]);
      ctx.beginPath(); ctx.moveTo(ux, 0); ctx.lineTo(ux, Math.max(H, contentH)); ctx.stroke();
      ctx.setLineDash([]);
      if (ux + 105 < W) {
        ctx.fillStyle = '#DB2777';
        ctx.font = '700 9.5px "Segoe UI", sans-serif';
        ctx.textAlign = 'left';
        ctx.fillText('B-ROLL CUỐI TRACK', ux + 8, 14);
      }
    }
  }

  // Lưới thời gian dọc
  const rawStep = totalSec / Math.max(4, (availW / 105) * zoom);
  const niceSteps = [0.5, 1, 2, 5, 10, 15, 30, 60, 120, 300, 600, 1800];
  const tickStep = niceSteps.find(s => s >= rawStep) || 1800;
  const ticks = [];
  for (let t = 0; t <= totalSec + 1e-4; t += tickStep) {
    const tx = secToX(t);
    if (tx >= HEADER_W + 2 && tx <= W - 6) {
      ticks.push([tx, t]);
      ctx.strokeStyle = '#EEF2F7';
      ctx.lineWidth = 1;
      ctx.beginPath(); ctx.moveTo(tx, 0); ctx.lineTo(tx, Math.max(H, contentH)); ctx.stroke();
    }
  }

  const pairCoords = new Map();
  let y = topPad;
  visV.forEach(tr => {
    drawTrackLane(tr, y, W, secToX, true, pairCoords);
    y += ROW_H + ROW_GAP;
  });

  // Thước đo Timecode trung tâm
  const ry1 = y + 1;
  ctx.fillStyle = '#F1F5F9';
  ctx.fillRect(HEADER_W, ry1, W - HEADER_W, RULER_H);
  ctx.strokeStyle = '#E2E8F0';
  ctx.strokeRect(HEADER_W, ry1, W - HEADER_W, RULER_H);

  ticks.forEach(([tx, tv]) => {
    ctx.strokeStyle = '#94A3B8';
    ctx.beginPath();
    ctx.moveTo(tx, ry1); ctx.lineTo(tx, ry1 + 5);
    ctx.moveTo(tx, ry1 + RULER_H - 5); ctx.lineTo(tx, ry1 + RULER_H);
    ctx.stroke();
    if (tlMode === 'synced') {
      ctx.fillStyle = '#64748B';
      ctx.font = '600 10px Consolas, monospace';
      ctx.textAlign = 'left';
      ctx.fillText(formatTC(tv), tx + 4, ry1 + 16);
    }
  });

  y = ry1 + RULER_H + 6;
  const masterMidY = y + ROW_H / 2;
  visA.forEach(tr => {
    drawTrackLane(tr, y, W, secToX, false, pairCoords);
    y += ROW_H + ROW_GAP;
  });

  // Vẽ dây liên kết Hình + Tiếng khi đang trượt & Tia Laser xanh bạc hà khi khóa đỉnh sóng
  if (tlMode === 'synced') {
    pairCoords.forEach(p => {
      if (p.state === 'sliding' && p.v && p.a && p.v.x > HEADER_W && p.v.x < W) {
        ctx.save();
        ctx.strokeStyle = p.v.stroke;
        ctx.lineWidth = 1.8;
        ctx.setLineDash([4, 3]);
        ctx.beginPath(); ctx.moveTo(p.v.x, p.v.y + 12); ctx.lineTo(p.a.x, p.a.y - 12); ctx.stroke();
        ctx.setLineDash([]);
        ctx.fillStyle = p.v.stroke;
        ctx.beginPath(); ctx.arc(p.v.x, p.v.y + 12, 3.2, 0, Math.PI * 2); ctx.fill();
        ctx.beginPath(); ctx.arc(p.a.x, p.a.y - 12, 3.2, 0, Math.PI * 2); ctx.fill();
        ctx.restore();
      }
      if (p.flash > 0.06) {
        const ax = p.v ? p.v.x : (p.a ? p.a.x : -1);
        if (ax > HEADER_W && ax < W) {
          const topY = p.v ? p.v.y - 16 : (p.a.y - 16);
          const botY = p.a ? p.a.y + 16 : masterMidY + 14;
          ctx.save();
          ctx.globalAlpha = Math.min(1, p.flash * 1.15);
          ctx.strokeStyle = '#10B981';
          ctx.lineWidth = 2.2;
          ctx.beginPath(); ctx.moveTo(ax, topY); ctx.lineTo(ax, botY); ctx.stroke();
          roundRect(ctx, ax - 26, topY - 15, 52, 15, 5);
          ctx.fillStyle = '#DCFCE7'; ctx.fill();
          ctx.strokeStyle = '#10B981'; ctx.lineWidth = 1; ctx.stroke();
          ctx.fillStyle = '#065F46';
          ctx.font = '700 9.5px "Segoe UI", sans-serif';
          ctx.textAlign = 'center';
          ctx.fillText('✓ Khớp', ax, topY - 4);
          ctx.restore();
        }
      }
    });
  }

  // Cột Header cố định bên trái
  drawLeftHeaders(visV, visA, topPad, ry1, Math.max(H, contentH));

  ctx.restore(); // Kết thúc dịch scrollY

  // Đường gióng Playhead khi rê chuột
  if (tlMode === 'synced' && !isAnimating && hoverX !== null && hoverX > HEADER_W) {
    const rel = (hoverX - HEADER_W) + panPx;
    if (rel >= 0 && rel <= virtualW) {
      const tSec = (rel / virtualW) * totalSec;
      ctx.strokeStyle = '#10B981';
      ctx.lineWidth = 1.2;
      ctx.setLineDash([4, 3]);
      ctx.beginPath(); ctx.moveTo(hoverX, 0); ctx.lineTo(hoverX, H); ctx.stroke();
      ctx.setLineDash([]);

      const bx = Math.min(W - 34, Math.max(HEADER_W + 34, hoverX));
      roundRect(ctx, bx - 30, 4, 60, 17, 5);
      ctx.fillStyle = '#DCFCE7'; ctx.fill();
      ctx.strokeStyle = '#10B981'; ctx.stroke();
      ctx.fillStyle = '#065F46';
      ctx.font = '700 10px Consolas, monospace';
      ctx.textAlign = 'center';
      ctx.fillText(formatTC(tSec), bx, 16);
    }
  }

  ctx.restore();
}

function drawTrackLane(tr, y1, W, secToX, isVideo, pairCoords) {
  ctx.fillStyle = tr.is_muted ? '#F8FAFC' : '#FFFFFF';
  ctx.fillRect(HEADER_W + 1, y1, W - HEADER_W, ROW_H);
  ctx.strokeStyle = '#F1F5F9';
  ctx.lineWidth = 1;
  ctx.beginPath(); ctx.moveTo(HEADER_W, y1 + ROW_H); ctx.lineTo(W, y1 + ROW_H); ctx.stroke();

  tr.clips.forEach(clip => {
    const s = clip.cur_s !== undefined ? clip.cur_s : clip.target_s;
    const e = clip.cur_e !== undefined ? clip.cur_e : clip.target_e;
    const x1 = secToX(s), x2 = secToX(e);
    if (x2 < HEADER_W + 2 || x1 > W) return;

    const cx1 = Math.max(HEADER_W + 2, x1);
    const cx2 = Math.min(W - 3, Math.max(cx1 + 5, x2));
    const cw = cx2 - cx1;
    const ch = ROW_H - 4;
    const cy = y1 + 2;

    const st = clip.state || 'locked';
    const fl = clip.flash || 0;
    const isSel = (selectedClip === clip);
    const mutedLook = tr.is_muted && st === 'locked';

    const bg = mutedLook ? '#F1F5F9' : tr.fill;
    const border = fl > 0.15 ? '#10B981' : (isSel ? '#1E293B' : (mutedLook ? '#94A3B8' : tr.stroke));

    ctx.save();
    roundRect(ctx, cx1, cy, cw, ch, 7);
    ctx.fillStyle = bg;
    ctx.fill();
    ctx.lineWidth = (isSel || st === 'sliding' || fl > 0.15) ? 2 : 1.2;
    if (mutedLook && !isSel) ctx.setLineDash([4, 3]);
    ctx.strokeStyle = border;
    ctx.stroke();
    ctx.setLineDash([]);
    ctx.clip();

    // Viền lỗ phim Pastel cho khối Video
    if (isVideo) {
      ctx.fillStyle = tr.badge;
      ctx.fillRect(cx1, cy, cw, 7);
      if (cw >= 20) {
        ctx.fillStyle = '#FFFFFF';
        for (let sx = cx1 + 5; sx < cx2 - 5; sx += 10) {
          ctx.fillRect(sx, cy + 2, 3.5, 3);
        }
      }
    } else {
      ctx.fillStyle = border;
      ctx.fillRect(cx1, cy, cw, 3);
    }

    // Vẽ gai sóng âm thật bên trong CẢ khối Hình lẫn khối Tiếng
    const wf = clip.wf || [];
    if (wf.length && cw >= 10) {
      const nBars = Math.min(wf.length, Math.max(4, Math.floor(cw / 3.6)));
      const maxH = isVideo ? (ch - 13) : (ch - 10);
      const baseY = cy + ch - 2;
      const step = (cw - 4) / nBars;
      ctx.fillStyle = fl > 0.2 ? '#10B981' : (mutedLook ? '#CBD5E1' : tr.wave);
      for (let i = 0; i < nBars; i++) {
        const amp = wf[Math.min(wf.length - 1, Math.floor((i / nBars) * wf.length))];
        const bh = Math.max(2, amp * maxH);
        const bx = cx1 + 2 + i * step;
        ctx.fillRect(bx, baseY - bh, Math.max(1.4, step * 0.62), bh);
      }
    }

    // Tên file + nhãn cắt khít mép
    if (cw >= 38) {
      const label = (clip.trimmed ? '✂ Khít • ' : '') + clip.name;
      ctx.fillStyle = mutedLook ? '#64748B' : tr.text;
      ctx.font = '700 10.5px "Segoe UI", sans-serif';
      ctx.textAlign = 'left';
      ctx.fillText(label, cx1 + 6, cy + (isVideo ? 18 : 15));
    }
    ctx.restore();

    if (clip.uid !== undefined && tlMode === 'synced') {
      const entry = pairCoords.get(clip.uid) || { state: st, flash: fl };
      entry.state = st;
      entry.flash = Math.max(entry.flash || 0, fl);
      const mx = (cx1 + cx2) / 2, my = cy + ch / 2;
      if (isVideo) entry.v = { x: mx, y: my, stroke: tr.stroke };
      else entry.a = { x: mx, y: my };
      pairCoords.set(clip.uid, entry);
    }

    if (tlMode === 'synced') {
      hitBoxes.push({ x1: cx1, y1: cy - scrollY, x2: cx2, y2: cy + ch - scrollY, clip });
    }
  });
}

function drawLeftHeaders(visV, visA, topPad, ry1, totalH) {
  ctx.fillStyle = '#F8FAFC';
  ctx.fillRect(0, 0, HEADER_W, totalH);
  ctx.strokeStyle = '#CBD5E1';
  ctx.beginPath(); ctx.moveTo(HEADER_W, 0); ctx.lineTo(HEADER_W, totalH); ctx.stroke();

  ctx.fillStyle = '#F1F5F9';
  ctx.fillRect(0, ry1, HEADER_W, RULER_H);
  ctx.strokeStyle = '#E2E8F0';
  ctx.strokeRect(0, ry1, HEADER_W, RULER_H);
  ctx.fillStyle = '#64748B';
  ctx.font = '800 9.5px "Segoe UI", sans-serif';
  ctx.textAlign = 'left';
  ctx.fillText('HÌNH (V) ▲   │   ▼ TIẾNG (A)', 12, ry1 + 16);

  let y = topPad;
  visV.forEach(tr => { drawHeaderCell(tr, y); y += ROW_H + ROW_GAP; });
  y = ry1 + RULER_H + 6;
  visA.forEach(tr => { drawHeaderCell(tr, y); y += ROW_H + ROW_GAP; });
}

function drawHeaderCell(tr, y1) {
  const ym = y1 + ROW_H / 2;
  const muted = tr.is_muted;
  roundRect(ctx, 8, y1 + 7, 34, ROW_H - 14, 7);
  ctx.fillStyle = muted ? '#E2E8F0' : tr.fill;
  ctx.fill();
  ctx.strokeStyle = muted ? '#94A3B8' : tr.stroke;
  ctx.lineWidth = 1.2;
  ctx.stroke();

  ctx.fillStyle = muted ? '#475569' : tr.text;
  ctx.font = '800 10.5px "Segoe UI", sans-serif';
  ctx.textAlign = 'center';
  ctx.fillText(tr.code, 25, ym + 4);

  let title = tr.folder;
  if (title.length > 17) title = title.slice(0, 15) + '..';
  ctx.fillStyle = muted ? '#64748B' : '#1E293B';
  ctx.font = '700 11px "Segoe UI", sans-serif';
  ctx.textAlign = 'left';
  ctx.fillText(title, 49, ym - 3);

  ctx.fillStyle = muted ? '#94A3B8' : '#64748B';
  ctx.font = '700 9px "Segoe UI", sans-serif';
  ctx.fillText(muted ? '🔇 Tiếng nháp (Đã tắt)' : `1 Track • ${tr.role_short}`, 49, ym + 10);
}

/* ==================== TƯƠNG TÁC CHUỘT TRÊN TIMELINE ==================== */
let dragStartX = null, dragStartPan = 0;

canvas.addEventListener('mousedown', (e) => {
  const r = canvas.getBoundingClientRect();
  const mx = e.clientX - r.left, my = e.clientY - r.top;
  dragStartX = mx; dragStartPan = panPx;
  const hit = [...hitBoxes].reverse().find(b => mx >= b.x1 && mx <= b.x2 && my >= b.y1 && my <= b.y2);
  selectedClip = hit ? hit.clip : null;
  if (selectedClip) showClipInspector(selectedClip, true);
  drawTimeline();
});

window.addEventListener('mousemove', (e) => {
  const r = canvas.getBoundingClientRect();
  const mx = e.clientX - r.left, my = e.clientY - r.top;
  if (dragStartX !== null && zoom > 1.01) {
    panPx = dragStartPan - (mx - dragStartX);
    clampPan();
    drawTimeline();
    return;
  }
  if (mx >= 0 && mx <= r.width && my >= 0 && my <= r.height) {
    hoverX = mx >= HEADER_W ? mx : null;
    if (!selectedClip && !isAnimating) {
      const hit = [...hitBoxes].reverse().find(b => mx >= b.x1 && mx <= b.x2 && my >= b.y1 && my <= b.y2);
      if (hit) showClipInspector(hit.clip, false);
    }
    drawTimeline();
  }
});

window.addEventListener('mouseup', () => { dragStartX = null; });
canvas.addEventListener('mouseleave', () => { hoverX = null; drawTimeline(); });

canvas.addEventListener('wheel', (e) => {
  e.preventDefault();
  if (e.ctrlKey) {
    const factor = e.deltaY < 0 ? 1.18 : (1 / 1.18);
    setZoom(zoom * factor);
  } else if (zoom > 1.01 && Math.abs(e.deltaX) > Math.abs(e.deltaY)) {
    panPx += e.deltaX; clampPan(); drawTimeline();
  } else if (contentH > canvas.getBoundingClientRect().height + 4 && !e.shiftKey) {
    scrollY += e.deltaY * 0.65; clampPan(); drawTimeline();
  } else {
    panPx += e.deltaY * 0.8; clampPan(); drawTimeline();
  }
}, { passive: false });

function showClipInspector(c, pinned) {
  const prefix = pinned ? '📌 [Đang ghim] ' : '🔎 ';
  const zTxt = c.is_master ? 'Track chuẩn gốc (Master)' : (c.is_unsynced ? 'B-Roll xếp cuối Track' : `Z-Score: ${c.z_score}`);
  const trimTxt = c.trimmed ? '  •  ✂ Đã tự cắt khít mép chồng (1 Máy = 1 Track)' : '';
  const driftTxt = Math.abs(c.drift_ppm || 0) >= 1 ? `  •  Clock Drift: ${c.drift_ppm > 0 ? '+' : ''}${c.drift_ppm} ppm (${c.drift_note || 'Ổn định'})` : '';
  document.getElementById('inspectorText').innerText =
    `${prefix}${c.name}   •   Track ${c.track_code} (${c.folder})   •   ${formatTC(c.target_s)} → ${formatTC(c.target_e)}   •   ${zTxt}${trimTxt}${driftTxt}`;
}

window.addEventListener('resize', drawTimeline);
window.addEventListener('DOMContentLoaded', initApp);
</script>
</body>
</html>
"""


# ==============================================================================
# LOCAL LOOPBACK HTTP SERVER & KHỞI ĐỘNG CỬA SỔ NATIVE WEBVIEW2
# ==============================================================================
class LocalStudioHandler(BaseHTTPRequestHandler):
    def log_message(self, format, *args):
        return  # Tắt log console giữ hiệu năng mượt

    def _send_json(self, payload: dict, status: int = 200):
        raw = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(raw)

    def do_GET(self):
        parsed = urlparse(self.path)
        if parsed.path == "/":
            raw = PASTEL_BENTO_HTML.encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(raw)
        elif parsed.path == "/api/init":
            self._send_json({"settings": BACKEND.settings})
        elif parsed.path == "/api/status":
            with BACKEND.lock:
                payload = {
                    "is_running": BACKEND.is_running,
                    "progress": BACKEND.progress,
                    "status_text": BACKEND.status_text,
                    "logs": list(BACKEND.log_lines[-120:]),
                    "result": BACKEND.last_result,
                }
            self._send_json(payload)
        else:
            self._send_json({"error": "Not found"}, 404)

    def do_POST(self):
        parsed = urlparse(self.path)
        length = int(self.headers.get("Content-Length") or 0)
        body = json.loads(self.rfile.read(length).decode("utf-8")) if length > 0 else {}

        if parsed.path == "/api/browse":
            chosen = BACKEND.browse_folder_dialog()
            if not chosen:
                self._send_json({"ok": False, "cancelled": True})
                return
            self._send_json(BACKEND.load_project_path(chosen))

        elif parsed.path == "/api/load_path":
            self._send_json(BACKEND.load_project_path(body.get("path", "")))

        elif parsed.path == "/api/settings":
            for k in ("nle", "fps", "track_layout", "drift_mode", "scratch_mode", "z_thresh"):
                if k in body:
                    BACKEND.settings[k] = body[k]
            BACKEND._save_prefs()
            state = BACKEND.serialize_project_state() if BACKEND.folder_configs else None
            self._send_json({"ok": True, "state": state})

        elif parsed.path == "/api/update_device":
            if "master_folder" in body and body["master_folder"] in BACKEND.folder_configs:
                BACKEND.master_folder = body["master_folder"]
                BACKEND.apply_no_external_audio_guard()
            fname = body.get("folder")
            if fname in BACKEND.folder_configs:
                cfg = BACKEND.folder_configs[fname]
                if body.get("action") == "cycle_role":
                    cycle = ["CAM_MAIN", "CAM_SUB", "DRONE"] if cfg["has_video"] else ["MIXER", "LAV", "AMBIENT_REC"]
                    idx = cycle.index(cfg["role"]) if cfg["role"] in cycle else 0
                    new_role = cycle[(idx + 1) % len(cycle)]
                    cfg["role"] = new_role
                    cfg["audio_state"] = ROLE_DEFS[new_role]["default_audio"]
                elif body.get("action") == "set_audio" and body.get("audio_state") in ("clean", "mute", "strip"):
                    cfg["audio_state"] = body["audio_state"]
            self._send_json({"ok": True, "state": BACKEND.serialize_project_state()})

        elif parsed.path == "/api/start_sync":
            self._send_json(BACKEND.start_sync_job())

        elif parsed.path == "/api/open_export_dir":
            d = BACKEND.last_export_dir or BACKEND.project_dir
            if d and Path(d).is_dir():
                target = str(Path(d).resolve())
                if sys.platform == "win32":
                    os.startfile(target)
                elif sys.platform == "darwin":
                    subprocess.Popen(["open", target])
                else:
                    subprocess.Popen(["xdg-open", target])
            self._send_json({"ok": True})
        else:
            self._send_json({"error": "Not found"}, 404)


def start_local_server() -> int:
    sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    sock.bind(("127.0.0.1", 0))
    port = sock.getsockname()[1]
    sock.close()

    server = ThreadingHTTPServer(("127.0.0.1", port), LocalStudioHandler)
    t = threading.Thread(target=server.serve_forever, daemon=True)
    t.start()
    return port


def launch_edge_app_fallback(url: str):
    """Mở cửa sổ App độc lập qua Microsoft Edge / Chrome có sẵn trên Windows nếu máy thiếu pywebview."""
    if sys.platform == "win32":
        candidates = [
            Path(os.environ.get("ProgramFiles(x86)", "C:\\Program Files (x86)")) / "Microsoft" / "Edge" / "Application" / "msedge.exe",
            Path(os.environ.get("ProgramFiles", "C:\\Program Files")) / "Microsoft" / "Edge" / "Application" / "msedge.exe",
            Path(os.environ.get("ProgramFiles", "C:\\Program Files")) / "Google" / "Chrome" / "Application" / "chrome.exe",
        ]
        for exe in candidates:
            if exe.is_file():
                proc = subprocess.Popen([str(exe), f"--app={url}", "--window-size=1260,860"])
                proc.wait()
                return
    webbrowser.open(url)
    threading.Event().wait()


def main():
    port = start_local_server()
    app_url = f"http://127.0.0.1:{port}/"
    win_title = f"AudioSync Pro {APP_VERSION} — 1 Máy = 1 Track (DaVinci Resolve & Premiere Pro)"

    if HAS_WEBVIEW:
        try:
            win = webview.create_window(
                win_title,
                url=app_url,
                width=1260,
                height=860,
                min_size=(1000, 720),
                background_color="#F4F6FB",
            )
            BACKEND.main_window = win
            webview.start()
            return
        except Exception:
            pass

    launch_edge_app_fallback(app_url)


if __name__ == "__main__":
    main()
