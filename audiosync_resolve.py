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
from tkinter import filedialog, messagebox

import numpy as np
from scipy.signal import fftconvolve
from scipy.ndimage import uniform_filter1d

try:
    import customtkinter as ctk
except ImportError:
    root_err = tk.Tk()
    root_err.withdraw()
    messagebox.showerror(
        "Thiếu thư viện giao diện CustomTkinter",
        "Bản giao diện Bento Dark Studio cần cài thêm thư viện customtkinter.\n\n"
        "Hãy mở Terminal / CMD và chạy:\n"
        "pip install customtkinter tkinterdnd2 numpy scipy"
    )
    sys.exit(1)

try:
    from tkinterdnd2 import DND_FILES, TkinterDnD

    class BaseAppWindow(ctk.CTk, TkinterDnD.DnDWrapper):
        def __init__(self, *args, **kwargs):
            super().__init__(*args, **kwargs)
            self.TkdndVersion = None
            try:
                self.TkdndVersion = TkinterDnD._require(self)
            except Exception:
                self.TkdndVersion = None

    HAS_TKDND = True
except Exception:
    class BaseAppWindow(ctk.CTk):
        def __init__(self, *args, **kwargs):
            super().__init__(*args, **kwargs)
            self.TkdndVersion = None

    DND_FILES = None
    HAS_TKDND = False


# ==============================================================================
# CẤU HÌNH HỆ THỐNG & DSP
# ==============================================================================
APP_VERSION = "v2.5 Bento Studio"
PREFS_FILE = Path.home() / ".audiosync_pro_bento_prefs.json"

# Lấy mẫu 8000Hz, gộp mỗi 16 mẫu -> Envelope 500Hz (2ms / mẫu)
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

NLE_SEGMENT_MAP = {
    "Cả Resolve + Premiere": "both",
    "DaVinci Resolve": "resolve",
    "Premiere Pro": "premiere",
}

DRIFT_MODES = {
    "Auto: Micro-Cut + WAV 24-bit": "microcut",
    "Time Remap XML + WAV 24-bit": "timeremap",
    "Chỉ đo Drift (Không cắt/co giãn)": "report_only",
}

SCRATCH_MUTE_MODES = {
    "Mute Track + Disable Clip (Khuyên dùng)": "mute_and_disable",
    "Chỉ Mute đầu Track (Giữ Clip sáng)": "mute_track_only",
    "Bỏ hẳn Scratch Audio khỏi XML": "strip_scratch",
}

THEME = {
    "bg_root": "#0d1017",
    "bg_card": "#161b26",
    "bg_card_inner": "#111520",
    "bg_row": "#1d2332",
    "bg_row_hover": "#242c3f",
    "border": "#262f42",
    "border_highlight": "#38bdf8",
    "text_main": "#f1f5f9",
    "text_sub": "#94a3b8",
    "text_muted": "#64748b",
    "accent_blue": "#2563eb",
    "accent_blue_hover": "#1d4ed8",
    "accent_cyan": "#38bdf8",
    "accent_emerald": "#10b981",
    "accent_amber": "#f59e0b",
    "accent_pink": "#ec4899",
}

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
        "ui_hex": "#10b981",
        "ui_fill": "#0c3b2e",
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
        "ui_hex": "#14b8a6",
        "ui_fill": "#0f393b",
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
        "ui_hex": "#a855f7",
        "ui_fill": "#2e1a47",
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
        "ui_hex": "#3b82f6",
        "ui_fill": "#172b4d",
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
        "ui_hex": "#f97316",
        "ui_fill": "#452310",
        "default_audio": "mute",
    },
    "DRONE": {
        "label": "Flycam / B-Roll",
        "short": "FLYCAM",
        "v_prio": 30,
        "a_prio": 88,
        "v_color_res": "Yellow",
        "a_color_res": "Tan",
        "v_color_ppro": "Yellow",
        "a_color_ppro": "Tan",
        "ui_hex": "#eab308",
        "ui_fill": "#3d310c",
        "default_audio": "strip",
    },
}

AUDIO_SEG_TO_KEY = {
    "Giữ tiếng": "clean",
    "Mute nháp": "mute",
    "Bỏ tiếng": "strip",
}
AUDIO_KEY_TO_SEG = {v: k for k, v in AUDIO_SEG_TO_KEY.items()}


# ==============================================================================
# THUẬT TOÁN NHẬN DIỆN THIẾT BỊ, DSP SYNC & BÙ CLOCK DRIFT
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
    """Nén đường bao RMS thật thành mảng gai sóng âm nhẹ để vẽ trực quan trên Mini-Timeline."""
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
    norm = np.clip(vals / p98, 0.07, 1.0)
    return [round(float(x), 3) for x in norm]


def format_tc(sec: float) -> str:
    sec = max(0.0, float(sec))
    hrs = int(sec // 3600)
    mins = int((sec % 3600) // 60)
    rem = sec % 60.0
    if hrs > 0:
        return f"{hrs:02d}:{mins:02d}:{rem:04.1f}"
    return f"{mins:02d}:{rem:04.1f}"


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
                                  uid_alloc, z_score: float = 0.0,
                                  drift_note: str = "") -> list:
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
            "speed_pct": None,
            "z_score": z_score,
            "drift_ppm": drift_slope * 1e6,
            "drift_note": drift_note,
            "wf_thumb": make_waveform_thumb(clip_rms, 0.0, meta["duration"]),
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
            "z_score": z_score,
            "drift_ppm": drift_slope * 1e6,
            "drift_note": f"Micro-Cut ({j + 1}/{m_segs})",
            "wf_thumb": make_waveform_thumb(clip_rms, in_sec, out_sec),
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


# ==============================================================================
# TRÌNH XUẤT FCP7 XML CHUẨN DUAL-NLE (DAVINCI RESOLVE & ADOBE PREMIERE PRO)
# ==============================================================================
def add_timeremap_filter(clipitem_el, speed_pct: float, media_type: str):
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
# KHUNG STUDIO MINI-TIMELINE TƯƠNG TÁC (VẼ SÓNG ÂM THẬT & SOI THÔNG SỐ CLIP)
# ==============================================================================
class StudioMiniTimeline(ctk.CTkFrame):
    HEADER_W = 178
    RULER_H = 26
    ROW_H = 34
    ROW_GAP = 5

    def __init__(self, master, **kwargs):
        super().__init__(
            master,
            fg_color=THEME["bg_card"],
            border_width=1,
            border_color=THEME["border"],
            corner_radius=14,
            **kwargs,
        )
        self.mode = "empty"
        self.video_tracks = []
        self.audio_tracks = []
        self.total_sec = 60.0
        self.unsynced_start_sec = None

        self.zoom = 1.0
        self.pan_px = 0.0
        self.hide_scratch = False
        self.hit_boxes = []
        self.selected_clip = None
        self.hover_x = None
        self._drag_start_x = None
        self._drag_start_pan = 0.0

        self._build_header()
        self._build_canvas()
        self._build_inspector()

    def _build_header(self):
        hdr = ctk.CTkFrame(self, fg_color="transparent")
        hdr.pack(fill="x", padx=14, pady=(10, 6))

        title_box = ctk.CTkFrame(hdr, fg_color="transparent")
        title_box.pack(side="left")

        ctk.CTkLabel(
            title_box,
            text="4. STUDIO MINI-TIMELINE & ĐỐI CHIẾU SÓNG ÂM",
            font=ctk.CTkFont(family="Segoe UI", size=12, weight="bold"),
            text_color=THEME["text_main"],
        ).pack(side="left")

        self.badge_mode = ctk.CTkLabel(
            title_box,
            text="CHỜ CHỌN THƯ MỤC",
            font=ctk.CTkFont(family="Segoe UI", size=10, weight="bold"),
            fg_color="#1e293b",
            text_color=THEME["text_sub"],
            corner_radius=6,
            padx=8,
            pady=2,
        )
        self.badge_mode.pack(side="left", padx=(10, 0))

        ctrl = ctk.CTkFrame(hdr, fg_color="transparent")
        ctrl.pack(side="right")

        self.sw_hide_scratch = ctk.CTkSwitch(
            ctrl,
            text="Ẩn Track Tiếng Nháp",
            font=ctk.CTkFont(family="Segoe UI", size=11),
            text_color=THEME["text_sub"],
            progress_color=THEME["accent_cyan"],
            command=self._on_toggle_hide_scratch,
        )
        self.sw_hide_scratch.pack(side="left", padx=(0, 16))

        ctk.CTkLabel(
            ctrl,
            text="Thu phóng:",
            font=ctk.CTkFont(family="Segoe UI", size=11),
            text_color=THEME["text_sub"],
        ).pack(side="left", padx=(0, 6))

        self.zoom_slider = ctk.CTkSlider(
            ctrl,
            from_=1.0,
            to=8.0,
            number_of_steps=70,
            width=120,
            button_color=THEME["accent_cyan"],
            progress_color=THEME["accent_blue"],
            command=self._on_zoom_slider,
        )
        self.zoom_slider.set(1.0)
        self.zoom_slider.pack(side="left")

        self.lbl_zoom = ctk.CTkLabel(
            ctrl,
            text="1.0x",
            width=38,
            font=ctk.CTkFont(family="Consolas", size=11, weight="bold"),
            text_color=THEME["accent_cyan"],
        )
        self.lbl_zoom.pack(side="left", padx=(4, 0))

    def _build_canvas(self):
        wrap = ctk.CTkFrame(
            self,
            fg_color=THEME["bg_card_inner"],
            corner_radius=10,
            border_width=1,
            border_color="#1e2638",
        )
        wrap.pack(fill="both", expand=True, padx=14, pady=(0, 6))

        self.canvas = tk.Canvas(
            wrap,
            bg=THEME["bg_card_inner"],
            highlightthickness=0,
            bd=0,
            height=195,
            cursor="hand2",
        )
        self.v_scroll = ctk.CTkScrollbar(wrap, orientation="vertical", command=self.canvas.yview, width=12)
        self.canvas.configure(yscrollcommand=self.v_scroll.set)

        self.canvas.pack(side="left", fill="both", expand=True, padx=2, pady=2)
        self.v_scroll.pack(side="right", fill="y", padx=(0, 2), pady=2)

        self.canvas.bind("<Configure>", lambda _e: self.redraw())
        self.canvas.bind("<Motion>", self._on_mouse_move)
        self.canvas.bind("<Leave>", self._on_mouse_leave)
        self.canvas.bind("<ButtonPress-1>", self._on_mouse_down)
        self.canvas.bind("<B1-Motion>", self._on_mouse_drag)
        self.canvas.bind("<MouseWheel>", self._on_mouse_wheel)

    def _build_inspector(self):
        insp = ctk.CTkFrame(self, fg_color="#111622", corner_radius=8, height=30)
        insp.pack(fill="x", padx=14, pady=(0, 10))

        self.lbl_inspector = ctk.CTkLabel(
            insp,
            text="💡 Mẹo: Kéo thả thư mục buổi quay vào cửa sổ để xem trước phân tầng Track. Sau khi Sync, rê hoặc bấm vào từng Clip để soi điểm khớp Z-Score & Clock Drift.",
            font=ctk.CTkFont(family="Segoe UI", size=11),
            text_color=THEME["text_sub"],
            anchor="w",
        )
        self.lbl_inspector.pack(fill="x", padx=10, pady=5)

    def _on_toggle_hide_scratch(self):
        self.hide_scratch = bool(self.sw_hide_scratch.get())
        self.redraw()

    def _on_zoom_slider(self, val):
        self.zoom = float(val)
        self.lbl_zoom.configure(text=f"{self.zoom:.1f}x")
        self._clamp_pan()
        self.redraw()

    def _clamp_pan(self):
        w = max(320, self.canvas.winfo_width())
        avail_w = max(120.0, float(w - self.HEADER_W - 20))
        virtual_w = avail_w * self.zoom
        max_pan = max(0.0, virtual_w - avail_w)
        self.pan_px = max(0.0, min(self.pan_px, max_pan))

    def _on_mouse_down(self, event):
        self._drag_start_x = event.x
        self._drag_start_pan = self.pan_px
        cx = self.canvas.canvasx(event.x)
        cy = self.canvas.canvasy(event.y)
        clicked = self._hit_test(cx, cy)
        self.selected_clip = clicked
        if clicked:
            self._update_inspector_text(clicked, locked=True)
        self.redraw()

    def _on_mouse_drag(self, event):
        if self._drag_start_x is None or self.zoom <= 1.01:
            return
        dx = event.x - self._drag_start_x
        if abs(dx) > 3:
            self.pan_px = self._drag_start_pan - dx
            self._clamp_pan()
            self.redraw()

    def _on_mouse_move(self, event):
        cx = self.canvas.canvasx(event.x)
        cy = self.canvas.canvasy(event.y)
        self.hover_x = cx if cx >= self.HEADER_W else None
        hovered = self._hit_test(cx, cy)
        if self.selected_clip is None and hovered is not None:
            self._update_inspector_text(hovered, locked=False)
        if self.mode == "synced":
            self.redraw_playhead_only()

    def _on_mouse_leave(self, _event):
        self.hover_x = None
        self.canvas.delete("playhead_overlay")

    def _on_mouse_wheel(self, event):
        if event.state & 0x0004:
            factor = 1.18 if event.delta > 0 else (1.0 / 1.18)
            new_z = max(1.0, min(8.0, self.zoom * factor))
            self.zoom = new_z
            self.zoom_slider.set(new_z)
            self.lbl_zoom.configure(text=f"{new_z:.1f}x")
            self._clamp_pan()
            self.redraw()
        elif self.zoom > 1.01:
            step = -60 if event.delta > 0 else 60
            self.pan_px += step
            self._clamp_pan()
            self.redraw()
        else:
            self.canvas.yview_scroll(-1 if event.delta > 0 else 1, "units")

    def _hit_test(self, cx: float, cy: float):
        for x1, y1, x2, y2, info in reversed(self.hit_boxes):
            if x1 <= cx <= x2 and y1 <= cy <= y2:
                return info
        return None

    def _update_inspector_text(self, info: dict, locked: bool):
        pin = "📌 [Đang ghim] " if locked else "🔎 "
        st_tc = format_tc(info["start_sec"])
        end_tc = format_tc(info["end_sec"])
        z_val = info.get("z_score", 0.0)
        if info.get("is_master"):
            z_txt = "Track gốc chuẩn (Master)"
        elif info.get("is_unsynced"):
            z_txt = "B-Roll / Không khớp âm"
        else:
            quality = "Rất cao" if z_val >= 14.0 else ("Tốt" if z_val >= 8.0 else "Trung bình")
            z_txt = f"Z-Score: {z_val:.1f} ({quality})"

        ppm = info.get("drift_ppm", 0.0)
        d_note = info.get("drift_note", "")
        if abs(ppm) >= 1.0 and d_note:
            drift_txt = f"  |  Clock Drift: {ppm:+.1f} ppm ({d_note})"
        elif abs(ppm) >= 1.0:
            drift_txt = f"  |  Clock Drift: {ppm:+.1f} ppm (Ổn định)"
        else:
            drift_txt = ""

        self.lbl_inspector.configure(
            text=f"{pin}{info['name']}   •   Track: {info['track_code']} ({info['folder']})   •   Vị trí: {st_tc} → {end_tc}   •   {z_txt}{drift_txt}",
            text_color=THEME["text_main"],
        )

    def set_preview_layout(self, v_rows: list, a_rows: list):
        self.mode = "preview"
        self.selected_clip = None
        self.video_tracks = v_rows
        self.audio_tracks = a_rows
        self.total_sec = 100.0
        self.unsynced_start_sec = None
        self.zoom = 1.0
        self.pan_px = 0.0
        self.zoom_slider.set(1.0)
        self.lbl_zoom.configure(text="1.0x")
        self.badge_mode.configure(
            text="XEM TRƯỚC CẤU TRÚC TRACK",
            fg_color="#1e3a5f",
            text_color=THEME["accent_cyan"],
        )
        self.lbl_inspector.configure(
            text="✨ Cấu trúc Track đã tự động phân tầng! Bạn có thể đổi Vai trò hoặc bật/tắt Mute nháp ở Thẻ 3 trước khi bấm BẮT ĐẦU SYNC.",
            text_color=THEME["text_sub"],
        )
        self.redraw()

    def set_synced_data(self, v_tracks: list, a_tracks: list, total_sec: float, unsynced_start_sec=None):
        self.mode = "synced"
        self.selected_clip = None
        self.video_tracks = v_tracks
        self.audio_tracks = a_tracks
        self.total_sec = max(10.0, float(total_sec))
        self.unsynced_start_sec = unsynced_start_sec
        self.pan_px = 0.0
        self.badge_mode.configure(
            text="ĐÃ KHỚP SÓNG ÂM CHUẨN FRAME",
            fg_color="#064e3b",
            text_color="#34d399",
        )
        self.lbl_inspector.configure(
            text="✅ Đồng bộ hoàn tất! Rê chuột hoặc bấm vào bất kỳ Clip nào bên trên để đối chiếu vạch sóng âm, Z-Score & Clock Drift (Ctrl + Lăn chuột để Zoom).",
            text_color="#a7f3d0",
        )
        self.redraw()

    def redraw_playhead_only(self):
        self.canvas.delete("playhead_overlay")
        if self.hover_x is None or self.mode != "synced":
            return
        w = max(320, self.canvas.winfo_width())
        h = max(self.canvas.winfo_height(), getattr(self, "_content_h", 200))
        avail_w = max(120.0, float(w - self.HEADER_W - 18))
        virtual_w = avail_w * self.zoom
        rel_x = (self.hover_x - self.HEADER_W) + self.pan_px
        if rel_x < 0 or rel_x > virtual_w:
            return
        t_sec = (rel_x / virtual_w) * self.total_sec
        self.canvas.create_line(
            self.hover_x, 0, self.hover_x, h,
            fill="#34d399", width=1, dash=(3, 2), tags="playhead_overlay"
        )
        tc_str = format_tc(t_sec)
        bx = min(w - 36, max(self.HEADER_W + 30, self.hover_x))
        self.canvas.create_rectangle(
            bx - 28, 3, bx + 28, 19,
            fill="#065f46", outline="#34d399", width=1, tags="playhead_overlay"
        )
        self.canvas.create_text(
            bx, 11, text=tc_str, fill="#ecfdf5",
            font=("Consolas", 8, "bold"), tags="playhead_overlay"
        )

    def redraw(self):
        self.canvas.delete("all")
        self.hit_boxes.clear()

        w = max(360, self.canvas.winfo_width())
        h = max(185, self.canvas.winfo_height())

        if self.mode == "empty":
            self.canvas.configure(scrollregion=(0, 0, w, h))
            self.canvas.create_text(
                w // 2, h // 2 - 10,
                text="CHƯA NẠP THƯ MỤC BUỔI QUAY",
                fill=THEME["text_sub"],
                font=("Segoe UI", 12, "bold"),
            )
            self.canvas.create_text(
                w // 2, h // 2 + 14,
                text="Kéo thả thư mục gốc (chứa các folder Mixer, Mic cài áo, Cam_A, Cam_B...) vào cửa sổ hoặc bấm Chọn thư mục ở Thẻ 1",
                fill=THEME["text_muted"],
                font=("Segoe UI", 10),
            )
            return

        vis_v = list(reversed(self.video_tracks))
        vis_a = [t for t in self.audio_tracks if not (self.hide_scratch and t.get("is_muted"))]

        top_pad = 8
        n_v = len(vis_v)
        n_a = len(vis_a)
        content_h = (
            top_pad
            + n_v * (self.ROW_H + self.ROW_GAP)
            + self.RULER_H + 6
            + n_a * (self.ROW_H + self.ROW_GAP)
            + 12
        )
        self._content_h = max(h, content_h)
        self.canvas.configure(scrollregion=(0, 0, w, self._content_h))

        avail_w = max(120.0, float(w - self.HEADER_W - 18))
        virtual_w = avail_w * self.zoom

        def sec_to_x(sec_val: float) -> float:
            return self.HEADER_W + (sec_val / max(1e-3, self.total_sec)) * virtual_w - self.pan_px

        self.canvas.create_rectangle(0, 0, self.HEADER_W, self._content_h, fill="#131825", outline="")
        self.canvas.create_line(self.HEADER_W, 0, self.HEADER_W, self._content_h, fill="#283248", width=1)

        if self.mode == "synced" and self.unsynced_start_sec is not None:
            ux = max(float(self.HEADER_W), sec_to_x(self.unsynced_start_sec))
            if ux < w:
                self.canvas.create_rectangle(ux, 0, w, self._content_h, fill="#191322", outline="")
                self.canvas.create_line(ux, 0, ux, self._content_h, fill="#db2777", width=1, dash=(4, 3))
                if ux + 70 < w:
                    self.canvas.create_text(
                        ux + 8, 12, text="UNSYNCED B-ROLL", anchor="w",
                        fill="#f472b6", font=("Segoe UI", 8, "bold")
                    )

        if self.mode == "synced":
            raw_step = (self.total_sec / max(4.0, (avail_w / 110.0) * self.zoom))
            nice_steps = [1, 2, 5, 10, 15, 30, 60, 120, 300, 600, 900, 1800]
            tick_step = next((s for s in nice_steps if s >= raw_step), 1800)
        else:
            tick_step = 20

        y_cursor = top_pad
        for tr in vis_v:
            self._draw_track_row(tr, y_cursor, w, sec_to_x)
            y_cursor += self.ROW_H + self.ROW_GAP

        ruler_y1 = y_cursor + 1
        ruler_y2 = ruler_y1 + self.RULER_H
        self.canvas.create_rectangle(0, ruler_y1, w, ruler_y2, fill="#0d111a", outline="#242e42")
        self.canvas.create_text(
            12, (ruler_y1 + ruler_y2) // 2,
            text="VIDEO ▲  │  ▼ AUDIO",
            anchor="w",
            fill="#64748b",
            font=("Segoe UI", 8, "bold"),
        )

        t_cur = 0.0
        while t_cur <= self.total_sec + 1e-3:
            tx = sec_to_x(t_cur)
            if self.HEADER_W + 4 <= tx <= w - 8:
                self.canvas.create_line(tx, 0, tx, self._content_h, fill="#192030", width=1)
                self.canvas.create_line(tx, ruler_y1, tx, ruler_y1 + 6, fill="#475569", width=1)
                self.canvas.create_line(tx, ruler_y2 - 6, tx, ruler_y2, fill="#475569", width=1)
                lbl = format_tc(t_cur) if self.mode == "synced" else ""
                if lbl:
                    self.canvas.create_text(
                        tx + 3, (ruler_y1 + ruler_y2) // 2,
                        text=lbl, anchor="w", fill="#94a3b8", font=("Consolas", 8)
                    )
            t_cur += tick_step

        y_cursor = ruler_y2 + 5
        for tr in vis_a:
            self._draw_track_row(tr, y_cursor, w, sec_to_x)
            y_cursor += self.ROW_H + self.ROW_GAP

        self._redraw_left_headers_mask(vis_v, vis_a, top_pad, ruler_y1, ruler_y2)
        if self.mode == "synced" and self.hover_x is not None:
            self.redraw_playhead_only()

    def _draw_track_row(self, tr: dict, y1: int, canvas_w: int, sec_to_x):
        y2 = y1 + self.ROW_H
        is_muted = tr.get("is_muted", False)
        row_bg = "#121620" if is_muted else "#151b28"
        self.canvas.create_rectangle(self.HEADER_W + 1, y1, canvas_w, y2, fill=row_bg, outline="")

        stroke = "#57534e" if is_muted else tr.get("ui_hex", "#3b82f6")
        fill_bg = "#1c1917" if is_muted else tr.get("ui_fill", "#172b4d")
        wave_col = "#78716c" if is_muted else stroke

        for clip in tr.get("clips", []):
            x1 = sec_to_x(clip["start_sec"])
            x2 = sec_to_x(clip["end_sec"])
            if x2 < self.HEADER_W + 1 or x1 > canvas_w:
                continue
            cx1 = max(float(self.HEADER_W + 2), x1)
            cx2 = min(float(canvas_w - 2), max(cx1 + 3.0, x2))
            cw = cx2 - cx1

            is_sel = (self.selected_clip is clip)
            out_col = "#ffffff" if is_sel else stroke
            out_w = 2 if is_sel else 1

            self.canvas.create_rectangle(
                cx1, y1 + 2, cx2, y2 - 2,
                fill=fill_bg, outline=out_col, width=out_w
            )
            self.canvas.create_rectangle(
                cx1 + 1, y1 + 2, cx2 - 1, y1 + 5,
                fill=stroke, outline=""
            )

            wf = clip.get("wf_thumb")
            if wf and cw >= 10.0:
                n_bars = min(len(wf), max(4, int(cw // 4)))
                max_bar_h = self.ROW_H - 12
                base_y = y2 - 4
                step_px = (cw - 4.0) / n_bars
                for b_i in range(n_bars):
                    src_idx = min(len(wf) - 1, int((b_i / n_bars) * len(wf)))
                    amp = wf[src_idx]
                    bh = max(2.0, amp * max_bar_h)
                    bx = cx1 + 2.0 + b_i * step_px + step_px * 0.5
                    self.canvas.create_line(
                        bx, base_y, bx, base_y - bh,
                        fill=wave_col, width=2 if step_px > 3.2 else 1
                    )

            if cw >= 46.0:
                max_chars = max(5, int((cw - 10) // 6.5))
                disp_name = clip["name"]
                if len(disp_name) > max_chars:
                    disp_name = disp_name[:max_chars - 2] + ".."
                txt_col = "#a8a29e" if is_muted else "#f8fafc"
                self.canvas.create_text(
                    cx1 + 5, y1 + 12,
                    text=disp_name, anchor="w",
                    fill=txt_col, font=("Segoe UI", 8, "bold")
                )

            if self.mode == "synced":
                self.hit_boxes.append((cx1, y1 + 2, cx2, y2 - 2, clip))

    def _redraw_left_headers_mask(self, vis_v, vis_a, top_pad, ruler_y1, ruler_y2):
        self.canvas.create_rectangle(0, 0, self.HEADER_W, self._content_h, fill="#131825", outline="")
        self.canvas.create_line(self.HEADER_W, 0, self.HEADER_W, self._content_h, fill="#283248", width=1)

        self.canvas.create_rectangle(0, ruler_y1, self.HEADER_W, ruler_y2, fill="#0d111a", outline="#242e42")
        self.canvas.create_text(
            12, (ruler_y1 + ruler_y2) // 2,
            text="VIDEO ▲  │  ▼ AUDIO",
            anchor="w", fill="#64748b", font=("Segoe UI", 8, "bold")
        )

        y_cur = top_pad
        for tr in vis_v:
            self._draw_single_header_cell(tr, y_cur)
            y_cur += self.ROW_H + self.ROW_GAP

        y_cur = ruler_y2 + 5
        for tr in vis_a:
            self._draw_single_header_cell(tr, y_cur)
            y_cur += self.ROW_H + self.ROW_GAP

    def _draw_single_header_cell(self, tr: dict, y1: int):
        y2 = y1 + self.ROW_H
        ym = (y1 + y2) // 2
        is_muted = tr.get("is_muted", False)
        badge_col = "#57534e" if is_muted else tr.get("ui_hex", "#3b82f6")

        self.canvas.create_rectangle(8, y1 + 6, 40, y2 - 6, fill=badge_col, outline="")
        self.canvas.create_text(
            24, ym, text=tr["code"],
            fill="#ffffff", font=("Segoe UI", 9, "bold")
        )

        title = tr["folder"]
        if len(title) > 15:
            title = title[:13] + ".."
        self.canvas.create_text(
            47, ym - 5, text=title, anchor="w",
            fill="#94a3b8" if is_muted else "#e2e8f0",
            font=("Segoe UI", 9, "bold")
        )
        sub_lbl = "🔇 Scratch Muted" if is_muted else tr.get("role_short", "")
        self.canvas.create_text(
            47, ym + 8, text=sub_lbl, anchor="w",
            fill="#ef4444" if is_muted else "#64748b",
            font=("Segoe UI", 7, "bold")
        )


# ==============================================================================
# CỬA SỔ CHÍNH BENTO DARK STUDIO + MINI-TIMELINE
# ==============================================================================
class AudioSyncBentoApp(BaseAppWindow):
    def __init__(self):
        ctk.set_appearance_mode("Dark")
        ctk.set_default_color_theme("blue")
        super().__init__()

        self.title(f"AudioSync Pro {APP_VERSION} — DaVinci Resolve & Adobe Premiere Pro")
        self.geometry("1160x840")
        self.minsize(980, 720)
        self.configure(fg_color=THEME["bg_root"])

        self.project_dir = tk.StringVar()
        self.master_folder = tk.StringVar(value="Chưa chọn dự án")
        self.fps_choice = tk.StringVar(value="Auto")
        self.nle_seg_var = tk.StringVar(value="Cả Resolve + Premiere")
        self.drift_mode_label = tk.StringVar(value=list(DRIFT_MODES.keys())[0])
        self.min_drift_minutes = tk.StringVar(value="5")
        self.scratch_mode_label = tk.StringVar(value=list(SCRATCH_MUTE_MODES.keys())[0])
        self.z_thresh = tk.DoubleVar(value=8.0)

        self.folder_configs = {}
        self.log_lines = []
        self.log_win = None
        self.log_textbox = None
        self.last_export_dir = None
        self.is_running = False

        self._load_prefs()
        self._build_bento_ui()
        self._setup_drag_and_drop()
        self.protocol("WM_DELETE_WINDOW", self._on_close)

    def _load_prefs(self):
        if not PREFS_FILE.is_file():
            return
        try:
            data = json.loads(PREFS_FILE.read_text(encoding="utf-8"))
            if data.get("nle_seg") in NLE_SEGMENT_MAP:
                self.nle_seg_var.set(data["nle_seg"])
            if data.get("fps") in (["Auto"] + list(FPS_PRESETS.keys())):
                self.fps_choice.set(data["fps"])
            if data.get("drift_mode") in DRIFT_MODES:
                self.drift_mode_label.set(data["drift_mode"])
            if data.get("min_drift") in ("3", "5", "10", "15"):
                self.min_drift_minutes.set(data["min_drift"])
            if data.get("scratch_mode") in SCRATCH_MUTE_MODES:
                self.scratch_mode_label.set(data["scratch_mode"])
            if isinstance(data.get("z_thresh"), (int, float)):
                self.z_thresh.set(max(5.0, min(15.0, float(data["z_thresh"]))))
        except Exception:
            pass

    def _save_prefs(self):
        try:
            payload = {
                "nle_seg": self.nle_seg_var.get(),
                "fps": self.fps_choice.get(),
                "drift_mode": self.drift_mode_label.get(),
                "min_drift": self.min_drift_minutes.get(),
                "scratch_mode": self.scratch_mode_label.get(),
                "z_thresh": round(float(self.z_thresh.get()), 1),
            }
            PREFS_FILE.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
        except Exception:
            pass

    def _on_close(self):
        self._save_prefs()
        self.destroy()

    def _build_bento_ui(self):
        self.grid_columnconfigure(0, weight=1)
        self.grid_rowconfigure(0, weight=0)
        self.grid_rowconfigure(1, weight=0)
        self.grid_rowconfigure(2, weight=2)
        self.grid_rowconfigure(3, weight=3)

        # === TOP HEADER BAR ===
        top_bar = ctk.CTkFrame(self, fg_color="transparent")
        top_bar.grid(row=0, column=0, sticky="ew", padx=16, pady=(12, 6))

        brand = ctk.CTkFrame(top_bar, fg_color="transparent")
        brand.pack(side="left")

        ctk.CTkLabel(
            brand,
            text="⚡ AudioSync Pro",
            font=ctk.CTkFont(family="Segoe UI", size=20, weight="bold"),
            text_color=THEME["text_main"],
        ).pack(side="left")

        ctk.CTkLabel(
            brand,
            text="BENTO STUDIO • DUAL-NLE",
            font=ctk.CTkFont(family="Segoe UI", size=10, weight="bold"),
            fg_color="#1e293b",
            text_color=THEME["accent_cyan"],
            corner_radius=6,
            padx=8,
            pady=3,
        ).pack(side="left", padx=(10, 0))

        top_actions = ctk.CTkFrame(top_bar, fg_color="transparent")
        top_actions.pack(side="right")

        self.btn_open_xml_dir = ctk.CTkButton(
            top_actions,
            text="📂 Mở thư mục XML",
            width=145,
            height=30,
            corner_radius=8,
            fg_color="#065f46",
            hover_color="#047857",
            text_color="#ecfdf5",
            font=ctk.CTkFont(family="Segoe UI", size=12, weight="bold"),
            state="disabled",
            command=self._open_exported_folder,
        )
        self.btn_open_xml_dir.pack(side="left", padx=(0, 8))

        ctk.CTkButton(
            top_actions,
            text="📋 Nhật ký kỹ thuật",
            width=145,
            height=30,
            corner_radius=8,
            fg_color=THEME["bg_card"],
            hover_color=THEME["bg_row_hover"],
            border_width=1,
            border_color=THEME["border"],
            text_color=THEME["text_sub"],
            font=ctk.CTkFont(family="Segoe UI", size=12),
            command=self.toggle_log_window,
        ).pack(side="left")

        # === ROW 1: CARD 1 & CARD 2 ===
        row1 = ctk.CTkFrame(self, fg_color="transparent")
        row1.grid(row=1, column=0, sticky="ew", padx=16, pady=4)
        row1.grid_columnconfigure(0, weight=11)
        row1.grid_columnconfigure(1, weight=10)

        card1 = ctk.CTkFrame(
            row1,
            fg_color=THEME["bg_card"],
            border_width=1,
            border_color=THEME["border"],
            corner_radius=14,
        )
        card1.grid(row=0, column=0, sticky="nsew", padx=(0, 6))

        c1_hdr = ctk.CTkFrame(card1, fg_color="transparent")
        c1_hdr.pack(fill="x", padx=14, pady=(10, 6))
        ctk.CTkLabel(
            c1_hdr,
            text="1. THƯ MỤC BUỔI QUAY & MỐC ĐỒNG BỘ",
            font=ctk.CTkFont(family="Segoe UI", size=12, weight="bold"),
            text_color=THEME["text_main"],
        ).pack(side="left")

        dnd_hint = "Hỗ trợ Kéo & Thả thư mục" if self.TkdndVersion else "Chọn thư mục gốc dự án"
        self.lbl_folder_summary = ctk.CTkLabel(
            c1_hdr,
            text=dnd_hint,
            font=ctk.CTkFont(family="Segoe UI", size=11),
            text_color=THEME["accent_cyan"],
        )
        self.lbl_folder_summary.pack(side="right")

        self.drop_zone = ctk.CTkFrame(
            card1,
            fg_color=THEME["bg_card_inner"],
            border_width=1,
            border_color="#2b364f",
            corner_radius=10,
        )
        self.drop_zone.pack(fill="x", padx=14, pady=(0, 8))

        self.lbl_proj_path = ctk.CTkLabel(
            self.drop_zone,
            text="📁 Kéo thả thư mục dự án vào đây hoặc bấm nút bên phải...",
            font=ctk.CTkFont(family="Segoe UI", size=12),
            text_color=THEME["text_sub"],
            anchor="w",
        )
        self.lbl_proj_path.pack(side="left", fill="x", expand=True, padx=12, pady=10)

        ctk.CTkButton(
            self.drop_zone,
            text="Chọn thư mục...",
            width=128,
            height=32,
            corner_radius=8,
            fg_color=THEME["accent_blue"],
            hover_color=THEME["accent_blue_hover"],
            font=ctk.CTkFont(family="Segoe UI", size=12, weight="bold"),
            command=self.browse_project,
        ).pack(side="right", padx=8, pady=7)

        c1_opts = ctk.CTkFrame(card1, fg_color="transparent")
        c1_opts.pack(fill="x", padx=14, pady=(0, 12))

        ctk.CTkLabel(
            c1_opts,
            text="Track chuẩn (Master):",
            font=ctk.CTkFont(family="Segoe UI", size=12),
            text_color=THEME["text_sub"],
        ).pack(side="left", padx=(0, 8))

        self.master_menu = ctk.CTkOptionMenu(
            c1_opts,
            variable=self.master_folder,
            values=["Chưa chọn dự án"],
            width=210,
            height=30,
            corner_radius=8,
            fg_color=THEME["bg_row"],
            button_color="#2b354a",
            button_hover_color="#37435e",
            command=lambda _v: self._apply_no_external_audio_guard(refresh=True),
        )
        self.master_menu.pack(side="left")

        ctk.CTkLabel(
            c1_opts,
            text="FPS Timeline:",
            font=ctk.CTkFont(family="Segoe UI", size=12),
            text_color=THEME["text_sub"],
        ).pack(side="left", padx=(16, 8))

        ctk.CTkOptionMenu(
            c1_opts,
            variable=self.fps_choice,
            values=["Auto"] + list(FPS_PRESETS.keys()),
            width=92,
            height=30,
            corner_radius=8,
            fg_color=THEME["bg_row"],
            button_color="#2b354a",
            button_hover_color="#37435e",
        ).pack(side="left")

        card2 = ctk.CTkFrame(
            row1,
            fg_color=THEME["bg_card"],
            border_width=1,
            border_color=THEME["border"],
            corner_radius=14,
        )
        card2.grid(row=0, column=1, sticky="nsew", padx=(6, 0))

        ctk.CTkLabel(
            card2,
            text="2. PHẦN MỀM DỰNG ĐÍCH & CHẾ ĐỘ XỬ LÝ",
            font=ctk.CTkFont(family="Segoe UI", size=12, weight="bold"),
            text_color=THEME["text_main"],
            anchor="w",
        ).pack(fill="x", padx=14, pady=(10, 6))

        self.nle_seg_btn = ctk.CTkSegmentedButton(
            card2,
            values=list(NLE_SEGMENT_MAP.keys()),
            variable=self.nle_seg_var,
            height=32,
            corner_radius=8,
            selected_color=THEME["accent_blue"],
            selected_hover_color=THEME["accent_blue_hover"],
            unselected_color=THEME["bg_card_inner"],
            unselected_hover_color=THEME["bg_row"],
            font=ctk.CTkFont(family="Segoe UI", size=12, weight="bold"),
        )
        self.nle_seg_btn.pack(fill="x", padx=14, pady=(0, 8))

        c2_grid = ctk.CTkFrame(card2, fg_color="transparent")
        c2_grid.pack(fill="x", padx=14, pady=(0, 10))
        c2_grid.grid_columnconfigure(1, weight=1)

        ctk.CTkLabel(
            c2_grid, text="Bù Clock Drift:", font=ctk.CTkFont(family="Segoe UI", size=11),
            text_color=THEME["text_sub"]
        ).grid(row=0, column=0, sticky="w", pady=3)

        drift_sub = ctk.CTkFrame(c2_grid, fg_color="transparent")
        drift_sub.grid(row=0, column=1, sticky="ew", padx=(8, 0), pady=3)

        ctk.CTkOptionMenu(
            drift_sub,
            variable=self.drift_mode_label,
            values=list(DRIFT_MODES.keys()),
            height=27,
            corner_radius=7,
            fg_color=THEME["bg_row"],
            button_color="#2b354a",
            font=ctk.CTkFont(family="Segoe UI", size=11),
        ).pack(side="left", fill="x", expand=True)

        ctk.CTkLabel(
            drift_sub, text="Từ:", font=ctk.CTkFont(family="Segoe UI", size=11),
            text_color=THEME["text_sub"]
        ).pack(side="left", padx=(8, 4))

        ctk.CTkOptionMenu(
            drift_sub,
            variable=self.min_drift_minutes,
            values=["3", "5", "10", "15"],
            width=62,
            height=27,
            corner_radius=7,
            fg_color=THEME["bg_row"],
            button_color="#2b354a",
            font=ctk.CTkFont(family="Segoe UI", size=11),
        ).pack(side="left")

        ctk.CTkLabel(
            c2_grid, text="Tiếng nháp:", font=ctk.CTkFont(family="Segoe UI", size=11),
            text_color=THEME["text_sub"]
        ).grid(row=1, column=0, sticky="w", pady=3)

        scratch_sub = ctk.CTkFrame(c2_grid, fg_color="transparent")
        scratch_sub.grid(row=1, column=1, sticky="ew", padx=(8, 0), pady=3)

        ctk.CTkOptionMenu(
            scratch_sub,
            variable=self.scratch_mode_label,
            values=list(SCRATCH_MUTE_MODES.keys()),
            height=27,
            corner_radius=7,
            fg_color=THEME["bg_row"],
            button_color="#2b354a",
            font=ctk.CTkFont(family="Segoe UI", size=11),
            command=lambda _v: self.refresh_device_cards_and_preview(),
        ).pack(side="left", fill="x", expand=True)

        self.lbl_z_val = ctk.CTkLabel(
            scratch_sub,
            text=f"Z: {self.z_thresh.get():.1f}",
            width=46,
            font=ctk.CTkFont(family="Consolas", size=11, weight="bold"),
            text_color=THEME["accent_cyan"],
        )
        self.lbl_z_val.pack(side="right")

        z_slider = ctk.CTkSlider(
            scratch_sub,
            from_=5.0,
            to=14.0,
            number_of_steps=18,
            width=76,
            button_color=THEME["accent_cyan"],
            progress_color=THEME["accent_blue"],
            command=self._on_z_change,
        )
        z_slider.set(self.z_thresh.get())
        z_slider.pack(side="right", padx=(8, 4))

        # === ROW 2: CARD 3 (THẺ THIẾT BỊ) & CARD 4 (KPI + NÚT SYNC) ===
        row2 = ctk.CTkFrame(self, fg_color="transparent")
        row2.grid(row=2, column=0, sticky="nsew", padx=16, pady=4)
        row2.grid_columnconfigure(0, weight=13)
        row2.grid_columnconfigure(1, weight=7)
        row2.grid_rowconfigure(0, weight=1)

        card3 = ctk.CTkFrame(
            row2,
            fg_color=THEME["bg_card"],
            border_width=1,
            border_color=THEME["border"],
            corner_radius=14,
        )
        card3.grid(row=0, column=0, sticky="nsew", padx=(0, 6))

        c3_hdr = ctk.CTkFrame(card3, fg_color="transparent")
        c3_hdr.pack(fill="x", padx=14, pady=(10, 4))
        ctk.CTkLabel(
            c3_hdr,
            text="3. PHÂN TẦNG THIẾT BỊ & TRẠNG THÁI TRACK",
            font=ctk.CTkFont(family="Segoe UI", size=12, weight="bold"),
            text_color=THEME["text_main"],
        ).pack(side="left")

        ctk.CTkLabel(
            c3_hdr,
            text="Bấm trực tiếp lên nhãn để đổi Vai trò hoặc Bật/Mute tiếng",
            font=ctk.CTkFont(family="Segoe UI", size=11),
            text_color=THEME["text_muted"],
        ).pack(side="right")

        self.device_scroll = ctk.CTkScrollableFrame(
            card3,
            fg_color=THEME["bg_card_inner"],
            corner_radius=10,
            height=155,
        )
        self.device_scroll.pack(fill="both", expand=True, padx=14, pady=(2, 12))
        self._render_empty_device_placeholder()

        card4 = ctk.CTkFrame(
            row2,
            fg_color=THEME["bg_card"],
            border_width=1,
            border_color=THEME["border"],
            corner_radius=14,
        )
        card4.grid(row=0, column=1, sticky="nsew", padx=(6, 0))

        ctk.CTkLabel(
            card4,
            text="TỔNG QUAN ĐỒNG BỘ",
            font=ctk.CTkFont(family="Segoe UI", size=12, weight="bold"),
            text_color=THEME["text_main"],
            anchor="w",
        ).pack(fill="x", padx=14, pady=(10, 6))

        kpi_grid = ctk.CTkFrame(card4, fg_color="transparent")
        kpi_grid.pack(fill="x", padx=14)
        kpi_grid.grid_columnconfigure((0, 1), weight=1)

        self.kpi_synced = self._create_kpi_tile(kpi_grid, 0, 0, "CLIP KHỚP CHUẨN", "— / —", THEME["accent_emerald"])
        self.kpi_drift = self._create_kpi_tile(kpi_grid, 0, 1, "BÙ CLOCK DRIFT", "0 clip", THEME["accent_cyan"])
        self.kpi_unsynced = self._create_kpi_tile(kpi_grid, 1, 0, "B-ROLL CUỐI", "0 clip", THEME["accent_pink"])
        self.kpi_tracks = self._create_kpi_tile(kpi_grid, 1, 1, "SỐ TRACK XUẤT", "0V • 0A", THEME["accent_amber"])

        prog_box = ctk.CTkFrame(card4, fg_color="transparent")
        prog_box.pack(fill="x", side="bottom", padx=14, pady=(6, 12))

        self.btn_run = ctk.CTkButton(
            prog_box,
            text="⚡ BẮT ĐẦU SYNC & XUẤT TIMELINE XML",
            height=42,
            corner_radius=10,
            fg_color=THEME["accent_blue"],
            hover_color=THEME["accent_blue_hover"],
            font=ctk.CTkFont(family="Segoe UI", size=13, weight="bold"),
            command=self.start_sync,
        )
        self.btn_run.pack(fill="x", side="bottom")

        self.progress_bar = ctk.CTkProgressBar(
            prog_box,
            height=8,
            corner_radius=4,
            fg_color="#1e293b",
            progress_color=THEME["accent_cyan"],
        )
        self.progress_bar.set(0.0)
        self.progress_bar.pack(fill="x", side="bottom", pady=(4, 8))

        self.lbl_status = ctk.CTkLabel(
            prog_box,
            text="Sẵn sàng — Hãy chọn hoặc kéo thả thư mục dự án",
            font=ctk.CTkFont(family="Segoe UI", size=11),
            text_color=THEME["text_sub"],
            anchor="w",
        )
        self.lbl_status.pack(fill="x", side="bottom")

        # === ROW 3: STUDIO MINI-TIMELINE ===
        self.mini_timeline = StudioMiniTimeline(self)
        self.mini_timeline.grid(row=3, column=0, sticky="nsew", padx=16, pady=(4, 12))

    def _create_kpi_tile(self, parent, r: int, c: int, title: str, init_val: str, val_color: str):
        tile = ctk.CTkFrame(parent, fg_color=THEME["bg_card_inner"], corner_radius=10)
        padx = (0, 4) if c == 0 else (4, 0)
        tile.grid(row=r, column=c, sticky="ew", padx=padx, pady=3)

        ctk.CTkLabel(
            tile, text=title,
            font=ctk.CTkFont(family="Segoe UI", size=9, weight="bold"),
            text_color=THEME["text_muted"],
            anchor="w",
        ).pack(fill="x", padx=10, pady=(6, 0))

        val_lbl = ctk.CTkLabel(
            tile, text=init_val,
            font=ctk.CTkFont(family="Segoe UI", size=15, weight="bold"),
            text_color=val_color,
            anchor="w",
        )
        val_lbl.pack(fill="x", padx=10, pady=(0, 6))
        return val_lbl

    def _render_empty_device_placeholder(self):
        for w in self.device_scroll.winfo_children():
            w.destroy()
        ctk.CTkLabel(
            self.device_scroll,
            text="Chưa có thiết bị nào được nạp.\nHãy chọn thư mục gốc chứa các thư mục con như Mixer, Mic_Cai_Ao, Cam_A, Cam_B...",
            font=ctk.CTkFont(family="Segoe UI", size=12),
            text_color=THEME["text_muted"],
            justify="center",
        ).pack(expand=True, pady=36)

    def _on_z_change(self, val):
        v = round(float(val), 1)
        self.z_thresh.set(v)
        self.lbl_z_val.configure(text=f"Z: {v:.1f}")

    def _setup_drag_and_drop(self):
        if not HAS_TKDND or not self.TkdndVersion:
            return
        try:
            self.drop_target_register(DND_FILES)
            self.dnd_bind("<<Drop>>", self._on_drop_files)
        except Exception:
            pass

    def _on_drop_files(self, event):
        if self.is_running or not event.data:
            return
        try:
            items = self.tk.splitlist(event.data)
        except Exception:
            items = [event.data.strip("{}")]
        if not items:
            return

        dropped = Path(items[0])
        if dropped.is_file():
            dropped = dropped.parent

        if dropped.is_dir():
            subdirs = [d for d in dropped.iterdir() if d.is_dir() and d.name != DRIFT_CACHE_FOLDER]
            has_media_in_subdirs = any(
                any(f.is_file() and f.suffix.lower() in MEDIA_EXTS for f in sd.rglob("*"))
                for sd in subdirs
            )
            if not has_media_in_subdirs and dropped.parent.is_dir():
                direct_media = any(f.is_file() and f.suffix.lower() in MEDIA_EXTS for f in dropped.iterdir())
                if direct_media:
                    ans = messagebox.askyesno(
                        "Phát hiện thư mục con",
                        f"Bạn vừa thả thư mục thiết bị lẻ '{dropped.name}'.\n\n"
                        f"Bạn có muốn nạp thư mục dự án cha '{dropped.parent.name}' chứa toàn bộ các máy không?"
                    )
                    if ans:
                        dropped = dropped.parent

            self._load_project_folder(dropped)

    def log(self, msg: str):
        def _append():
            self.log_lines.append(msg)
            if self.log_win is not None and self.log_win.winfo_exists() and self.log_textbox is not None:
                self.log_textbox.configure(state="normal")
                self.log_textbox.insert("end", msg + "\n")
                self.log_textbox.see("end")
                self.log_textbox.configure(state="disabled")
        self.after(0, _append)

    def set_status(self, text: str, progress: float = None):
        def _upd():
            if not self.winfo_exists():
                return
            self.lbl_status.configure(text=text)
            if progress is not None:
                self.progress_bar.set(max(0.0, min(1.0, float(progress))))
        self.after(0, _upd)

    def toggle_log_window(self):
        if self.log_win is not None and self.log_win.winfo_exists():
            self.log_win.lift()
            self.log_win.focus()
            return

        win = ctk.CTkToplevel(self)
        win.title("Nhật ký kỹ thuật DSP & Clock Drift — AudioSync Pro")
        win.geometry("760x460")
        win.configure(fg_color=THEME["bg_root"])
        self.log_win = win

        hdr = ctk.CTkFrame(win, fg_color="transparent")
        hdr.pack(fill="x", padx=14, pady=(10, 6))
        ctk.CTkLabel(
            hdr,
            text="CHI TIẾT PHÂN TÍCH PHỔ ÂM THANH, Z-SCORE & CLOCK DRIFT (PPM)",
            font=ctk.CTkFont(family="Segoe UI", size=12, weight="bold"),
            text_color=THEME["text_main"],
        ).pack(side="left")

        def _copy_all():
            win.clipboard_clear()
            win.clipboard_append("\n".join(self.log_lines))

        ctk.CTkButton(
            hdr, text="Sao chép toàn bộ Log", width=150, height=28,
            corner_radius=7, fg_color=THEME["bg_card"], hover_color=THEME["bg_row_hover"],
            command=_copy_all
        ).pack(side="right")

        tb = ctk.CTkTextbox(
            win,
            fg_color="#090c12",
            text_color="#cbd5e1",
            font=ctk.CTkFont(family="Consolas", size=12),
            corner_radius=10,
            border_width=1,
            border_color=THEME["border"],
        )
        tb.pack(fill="both", expand=True, padx=14, pady=(0, 14))
        if self.log_lines:
            tb.insert("end", "\n".join(self.log_lines) + "\n")
            tb.see("end")
        tb.configure(state="disabled")
        self.log_textbox = tb

    def _open_exported_folder(self):
        if not self.last_export_dir or not Path(self.last_export_dir).is_dir():
            return
        target = str(Path(self.last_export_dir).resolve())
        if sys.platform == "win32":
            os.startfile(target)
        elif sys.platform == "darwin":
            subprocess.Popen(["open", target])
        else:
            subprocess.Popen(["xdg-open", target])

    def browse_project(self):
        if self.is_running:
            return
        folder = filedialog.askdirectory(title="Chọn thư mục gốc chứa các folder Mixer, Mic cài áo, Cam_A, Cam_B...")
        if folder:
            self._load_project_folder(Path(folder))

    def _load_project_folder(self, p: Path):
        self.project_dir.set(str(p))
        disp_path = str(p)
        if len(disp_path) > 58:
            disp_path = "..." + disp_path[-55:]
        self.lbl_proj_path.configure(text=f"📁 {disp_path}", text_color=THEME["text_main"])

        subdirs = sorted([d for d in p.iterdir() if d.is_dir() and d.name != DRIFT_CACHE_FOLDER])
        self.folder_configs.clear()
        valid_subs = []
        total_media = 0

        for d in subdirs:
            files = [f for f in d.rglob("*") if f.is_file() and f.suffix.lower() in MEDIA_EXTS]
            if not files:
                continue
            valid_subs.append(d.name)
            total_media += len(files)
            has_vid = any(f.suffix.lower() in VIDEO_EXTS for f in files)
            role, a_state = classify_device_folder(d.name, has_vid)
            self.folder_configs[d.name] = {
                "role": role,
                "audio_state": a_state,
                "has_video": has_vid,
                "count": len(files),
            }

        if not valid_subs:
            self.master_menu.configure(values=["Không tìm thấy thiết bị"])
            self.master_folder.set("Không tìm thấy thiết bị")
            self.lbl_folder_summary.configure(text="0 thư mục hợp lệ")
            self._render_empty_device_placeholder()
            messagebox.showwarning(
                "Chưa chia thư mục thiết bị",
                "Không tìm thấy thư mục con chứa video/âm thanh trong thư mục này.\n\n"
                "Hãy tạo các thư mục con theo từng thiết bị (ví dụ: Mixer, Mic_DJI, Cam_A, Cam_B) rồi chép file quay vào."
            )
            return

        self.master_menu.configure(values=valid_subs)
        master_prio = {"MIXER": 1, "AMBIENT_REC": 2, "LAV": 3, "CAM_MAIN": 4, "CAM_SUB": 5, "DRONE": 9}
        best_master = min(valid_subs, key=lambda n: (master_prio.get(self.folder_configs[n]["role"], 8), n.lower()))
        self.master_folder.set(best_master)

        self.lbl_folder_summary.configure(text=f"{len(valid_subs)} thiết bị • {total_media} clip")
        self.kpi_synced.configure(text=f"— / {total_media}")
        self.kpi_drift.configure(text="0 clip")
        self.kpi_unsynced.configure(text="0 clip")

        self._apply_no_external_audio_guard(refresh=False)
        self.refresh_device_cards_and_preview()
        self.set_status(f"Đã nạp '{p.name}' ({len(valid_subs)} thiết bị, {total_media} file) — Bấm BẮT ĐẦU SYNC để chạy", 0.0)
        self.log(f"Đã nạp dự án: {p} | {len(valid_subs)} thiết bị ({total_media} file).")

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
            self.refresh_device_cards_and_preview()

    def _cycle_folder_role(self, fname: str):
        if self.is_running or fname not in self.folder_configs:
            return
        cfg = self.folder_configs[fname]
        cycle = ["CAM_MAIN", "CAM_SUB", "DRONE"] if cfg["has_video"] else ["MIXER", "LAV", "AMBIENT_REC"]
        idx = cycle.index(cfg["role"]) if cfg["role"] in cycle else 0
        new_role = cycle[(idx + 1) % len(cycle)]
        cfg["role"] = new_role
        cfg["audio_state"] = ROLE_DEFS[new_role]["default_audio"]
        self.refresh_device_cards_and_preview()

    def _set_folder_audio_state(self, fname: str, seg_label: str):
        if self.is_running or fname not in self.folder_configs:
            return
        new_state = AUDIO_SEG_TO_KEY.get(seg_label, "clean")
        self.folder_configs[fname]["audio_state"] = new_state
        self.refresh_device_cards_and_preview()

    def refresh_device_cards_and_preview(self):
        for w in self.device_scroll.winfo_children():
            w.destroy()
        if not self.folder_configs:
            self._render_empty_device_placeholder()
            return

        v_order, a_order = self._compute_sorted_orders()
        v_idx_map = {name: idx + 1 for idx, name in enumerate(v_order)}
        a_idx_map = {name: idx + 1 for idx, name in enumerate(a_order)}
        scratch_mode = SCRATCH_MUTE_MODES.get(self.scratch_mode_label.get(), "mute_and_disable")
        master_name = self.master_folder.get().strip()

        self.kpi_tracks.configure(text=f"{len(v_order)}V • {len(a_order)}A")

        display_names = sorted(
            self.folder_configs.keys(),
            key=lambda n: (
                0 if not self.folder_configs[n]["has_video"] else 1,
                v_idx_map.get(n, 99),
                a_idx_map.get(n, 99),
                n.lower(),
            ),
        )

        for fname in display_names:
            cfg = self.folder_configs[fname]
            r_def = ROLE_DEFS[cfg["role"]]
            accent = r_def["ui_hex"]

            row_card = ctk.CTkFrame(
                self.device_scroll,
                fg_color=THEME["bg_row"],
                corner_radius=9,
                height=42,
            )
            row_card.pack(fill="x", pady=3, padx=2)

            bar = ctk.CTkFrame(row_card, fg_color=accent, width=5, height=28, corner_radius=3)
            bar.pack(side="left", padx=(8, 10), pady=6)

            info_box = ctk.CTkFrame(row_card, fg_color="transparent")
            info_box.pack(side="left", fill="x", expand=True)

            star = "★ " if fname == master_name else ""
            disp_f = fname if len(fname) <= 22 else (fname[:20] + "..")
            ctk.CTkLabel(
                info_box,
                text=f"{star}{disp_f}",
                font=ctk.CTkFont(family="Segoe UI", size=12, weight="bold"),
                text_color="#38bdf8" if fname == master_name else THEME["text_main"],
                anchor="w",
            ).pack(side="left")

            ctk.CTkLabel(
                info_box,
                text=f"{cfg['count']} clip",
                font=ctk.CTkFont(family="Segoe UI", size=10),
                text_color=THEME["text_muted"],
            ).pack(side="left", padx=(8, 0))

            seg_opts = ["Giữ tiếng", "Mute nháp", "Bỏ tiếng"] if cfg["has_video"] else ["Giữ tiếng", "Mute nháp"]
            cur_seg = AUDIO_KEY_TO_SEG.get(cfg["audio_state"], "Giữ tiếng")
            if cur_seg not in seg_opts:
                cur_seg = seg_opts[0]

            seg_audio = ctk.CTkSegmentedButton(
                row_card,
                values=seg_opts,
                height=26,
                corner_radius=6,
                font=ctk.CTkFont(family="Segoe UI", size=10, weight="bold"),
                selected_color="#059669" if cfg["audio_state"] == "clean" else ("#b45309" if cfg["audio_state"] == "mute" else "#475569"),
                selected_hover_color="#047857" if cfg["audio_state"] == "clean" else "#92400e",
                unselected_color="#131824",
                command=lambda val, fn=fname: self._set_folder_audio_state(fn, val),
            )
            seg_audio.set(cur_seg)
            seg_audio.pack(side="right", padx=(6, 10), pady=6)

            tracks_badge_parts = []
            if fname in v_idx_map:
                tracks_badge_parts.append(f"V{v_idx_map[fname]}")
            if fname in a_idx_map:
                a_tag = f"A{a_idx_map[fname]}"
                if cfg["audio_state"] == "mute" and scratch_mode != "strip_scratch":
                    a_tag += "•M"
                tracks_badge_parts.append(a_tag)
            track_badge_txt = " + ".join(tracks_badge_parts) if tracks_badge_parts else "Ẩn"

            ctk.CTkLabel(
                row_card,
                text=track_badge_txt,
                width=66,
                font=ctk.CTkFont(family="Consolas", size=11, weight="bold"),
                fg_color="#111622",
                text_color=accent,
                corner_radius=6,
                pady=3,
            ).pack(side="right", padx=4)

            ctk.CTkButton(
                row_card,
                text=r_def["label"],
                width=142,
                height=26,
                corner_radius=6,
                fg_color="#252d40",
                hover_color="#323d57",
                text_color=THEME["text_main"],
                font=ctk.CTkFont(family="Segoe UI", size=11),
                command=lambda fn=fname: self._cycle_folder_role(fn),
            ).pack(side="right", padx=4)

        self._push_preview_to_mini_timeline(v_order, a_order)

    def _push_preview_to_mini_timeline(self, v_order: list, a_order: list):
        v_rows = []
        for idx, fname in enumerate(v_order, start=1):
            cfg = self.folder_configs[fname]
            r_def = ROLE_DEFS[cfg["role"]]
            n_blocks = min(6, max(1, cfg["count"]))
            span = 88.0 / n_blocks
            clips = []
            for b in range(n_blocks):
                s = 4.0 + b * span
                e = s + span * 0.84
                clips.append({
                    "name": f"{fname} ({cfg['count']} clip)",
                    "folder": fname,
                    "track_code": f"V{idx}",
                    "start_sec": s,
                    "end_sec": e,
                    "wf_thumb": [],
                })
            v_rows.append({
                "code": f"V{idx}",
                "folder": fname,
                "role_short": r_def["short"],
                "ui_hex": r_def["ui_hex"],
                "ui_fill": r_def["ui_fill"],
                "is_muted": False,
                "clips": clips,
            })

        a_rows = []
        for idx, fname in enumerate(a_order, start=1):
            cfg = self.folder_configs[fname]
            r_def = ROLE_DEFS[cfg["role"]]
            is_muted = (cfg["audio_state"] == "mute")
            n_blocks = 1 if cfg["role"] == "MIXER" else min(6, max(1, cfg["count"]))
            span = 90.0 / n_blocks
            fake_wf = [0.35, 0.72, 0.55, 0.92, 0.48, 0.80, 0.62, 0.38] * 4
            clips = []
            for b in range(n_blocks):
                s = 3.0 + b * span
                e = s + span * (0.96 if n_blocks == 1 else 0.84)
                clips.append({
                    "name": f"{fname} ({cfg['count']} file)",
                    "folder": fname,
                    "track_code": f"A{idx}",
                    "start_sec": s,
                    "end_sec": e,
                    "wf_thumb": fake_wf,
                })
            ui_hex = "#84cc16" if (cfg["has_video"] and cfg["audio_state"] == "clean") else r_def["ui_hex"]
            a_rows.append({
                "code": f"A{idx}",
                "folder": fname,
                "role_short": r_def["short"],
                "ui_hex": ui_hex,
                "ui_fill": r_def["ui_fill"],
                "is_muted": is_muted,
                "clips": clips,
            })

        self.mini_timeline.set_preview_layout(v_rows, a_rows)

    def start_sync(self):
        if self.is_running:
            return
        proj_str = self.project_dir.get().strip()
        master_name = self.master_folder.get().strip()
        if not proj_str or not Path(proj_str).is_dir() or master_name not in self.folder_configs:
            messagebox.showwarning(
                "Chưa chọn dự án",
                "Vui lòng kéo thả hoặc chọn thư mục gốc buổi quay trước khi bấm BẮT ĐẦU SYNC."
            )
            return

        self._save_prefs()
        self.is_running = True
        self.btn_run.configure(state="disabled", text="⏳ ĐANG PHÂN TÍCH SÓNG ÂM & ĐỒNG BỘ...")
        self.log_lines.clear()
        if self.log_win is not None and self.log_win.winfo_exists() and self.log_textbox is not None:
            self.log_textbox.configure(state="normal")
            self.log_textbox.delete("1.0", "end")
            self.log_textbox.configure(state="disabled")

        proj = Path(proj_str)
        threading.Thread(target=self._run_worker, args=(proj, master_name), daemon=True).start()

    def _run_worker(self, proj: Path, master_name: str):
        try:
            nle_mode = NLE_SEGMENT_MAP.get(self.nle_seg_var.get(), "both")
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

            total = len(all_files)
            self.set_status(f"Đang giải mã & tách phổ âm thanh {total} file bằng đa luồng CPU...", 0.04)
            self.log(f"=== BẮT ĐẦU ĐỒNG BỘ DỰ ÁN: {proj.name} ({total} file) ===")

            meta_map = {}
            env_map = {}
            rms_map = {}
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
                    self.set_status(
                        f"Đang tách phổ âm thanh đa luồng ({done}/{total}): {fp.name}",
                        (done / total) * 0.50,
                    )

            first_vid = next((m for m in meta_map.values() if m["has_video"]), None)
            fps_key = self.fps_choice.get()
            if fps_key == "Auto":
                fps_key = detect_best_fps_preset(first_vid["fps"] if first_vid else 59.94)
            _, _, exact_fps = FPS_PRESETS[fps_key]
            seq_w = first_vid["width"] if first_vid else 3840
            seq_h = first_vid["height"] if first_vid else 2160
            self.log(f"Chuẩn Timeline đích: {seq_w}x{seq_h} @ {fps_key} fps")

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
                    "path": mf,
                    "orig_path": mf,
                    "meta": meta_map[mf],
                    "offset_sec": start_sec,
                    "drift_slope": 0.0,
                    "raw_ppm": 0.0,
                    "drift_note": "",
                    "z_score": 99.9,
                    "is_master": True,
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

            synced_clip_count = len(master_segments)
            unsynced_clip_count = 0
            drift_fixed_count = 0

            for t_name in other_tracks:
                synced_by_track[t_name] = []
                unsynced_by_track[t_name] = []
                for cf in tracks_files[t_name]:
                    c_env = env_map[cf]
                    c_rms = rms_map[cf]
                    c_meta = meta_map[cf]
                    self.set_status(
                        f"Đang đối chiếu FFT & Clock Drift ({matched_idx + 1}/{total_other}): {t_name}/{cf.name}",
                        0.50 + (matched_idx / total_other) * 0.42,
                    )

                    if c_env is None:
                        unsynced_clip_count += 1
                        self.log(f"  [B-Roll Không tiếng] {t_name}/{cf.name} -> Cuối timeline")
                        unsynced_by_track[t_name].append({"path": cf, "orig_path": cf, "meta": c_meta, "folder": t_name})
                    else:
                        res = analyze_clip_sync_and_drift(
                            full_master_env, master_csum, c_env, c_rms, z_th, min_drift_dur_sec
                        )
                        if res["synced"]:
                            synced_clip_count += 1
                            slope = res["drift_slope"]
                            ppm = slope * 1e6
                            drift_frames = slope * c_meta["duration"] * exact_fps
                            need_comp = (abs(drift_frames) >= 1.0) and (drift_mode != "report_only")

                            active_meta = c_meta
                            applied_slope = 0.0
                            drift_note = ""

                            if abs(slope) > 0.0 and res["total_windows"] > 1:
                                dur_min = c_meta["duration"] / 60.0
                                if need_comp and not c_meta["has_video"]:
                                    out_wav = cache_dir / f"{cf.stem}_drift_{ppm:+.1f}ppm.wav"
                                    self.set_status(f"Đang bù Clock Drift WAV 24-bit ({ppm:+.1f} ppm): {cf.name}")
                                    self.log(f"  [DRIFT AUDIO] {t_name}/{cf.name} ({dur_min:.1f}p) | {ppm:+.1f} ppm ({drift_frames:+.1f}f) -> Xuất WAV 24-bit...")
                                    if out_wav.is_file() or resample_audio_drift_wav(cf, out_wav, c_meta, slope):
                                        active_meta = probe_media(out_wav)
                                        applied_slope = 0.0
                                        drift_fixed_count += 1
                                        drift_note = "Đã bù WAV 24-bit"
                                    else:
                                        self.log(f"    [Cảnh báo] Giữ file gốc cho {cf.name}.")
                                elif need_comp and c_meta["has_video"]:
                                    applied_slope = slope
                                    drift_fixed_count += 1
                                    drift_note = "Smart Micro-Cut" if drift_mode == "microcut" else "XML Time Remap"
                                    self.log(f"  [DRIFT VIDEO] {t_name}/{cf.name} ({dur_min:.1f}p) -> {res['offset_sec']:+.2f}s | {ppm:+.1f} ppm -> {drift_note}")
                                else:
                                    self.log(f"  [OK - Ổn định] {t_name}/{cf.name} ({dur_min:.1f}p) -> {res['offset_sec']:+.2f}s | Drift: {ppm:+.1f} ppm")
                            else:
                                self.log(f"  [OK] {t_name}/{cf.name} -> {res['offset_sec']:+.2f}s (Z={res['z_score']:.1f})")

                            synced_by_track[t_name].append({
                                "path": cf,
                                "orig_path": cf,
                                "meta": active_meta,
                                "offset_sec": res["offset_sec"],
                                "drift_slope": applied_slope,
                                "raw_ppm": ppm,
                                "drift_note": drift_note,
                                "z_score": res["z_score"],
                                "is_master": False,
                            })
                        else:
                            unsynced_clip_count += 1
                            self.log(f"  [Chưa khớp] {t_name}/{cf.name} (Z={res['z_score']:.1f}) -> Cuối timeline")
                            unsynced_by_track[t_name].append({"path": cf, "orig_path": cf, "meta": c_meta, "folder": t_name})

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

            for t_name in tracks_files.keys():
                frame_clips = []
                for c in synced_by_track.get(t_name, []):
                    st_f = int(round((c["offset_sec"] + shift_sec) * exact_fps))
                    seq_dur_f = max(1, int(round(c["meta"]["duration"] * exact_fps)))
                    slope = c.get("drift_slope", 0.0)
                    orig_p = c.get("orig_path", c["path"])
                    c_rms = rms_map.get(orig_p)

                    if abs(slope) > 0.0 and c["meta"]["has_video"]:
                        if drift_mode == "microcut":
                            segs = build_smart_microcut_segments(
                                c["meta"], c_rms, st_f, seq_dur_f, slope, exact_fps,
                                next_seg_uid, z_score=c.get("z_score", 0.0), drift_note=c.get("drift_note", "")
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
                                "z_score": c.get("z_score", 0.0),
                                "drift_ppm": c.get("raw_ppm", 0.0),
                                "drift_note": "XML Time Remap",
                                "is_master": c.get("is_master", False),
                                "wf_thumb": make_waveform_thumb(c_rms, 0.0, c["meta"]["duration"]),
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
                            "z_score": c.get("z_score", 0.0),
                            "drift_ppm": c.get("raw_ppm", 0.0),
                            "drift_note": c.get("drift_note", ""),
                            "is_master": c.get("is_master", False),
                            "wf_thumb": make_waveform_thumb(c_rms, 0.0, c["meta"]["duration"]),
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
                            "folder": fname,
                            "role_short": r_def["short"],
                            "ui_hex": r_def["ui_hex"],
                            "ui_fill": r_def["ui_fill"],
                            "track_name": f"[{cfg['role']}] {fname}{suffix}",
                            "track_enabled": True,
                            "clip_enabled": True,
                            "is_muted": False,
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
                    ui_hex = "#84cc16"
                else:
                    a_col_res = r_def["a_color_res"] or "Green"
                    a_col_ppro = r_def["a_color_ppro"] or "Forest"
                    ui_hex = r_def["ui_hex"]

                prefix = "[SCRATCH - MUTED]" if is_muted else f"[{cfg['role']}]"
                lanes = lanes_by_folder.get(fname, [])
                for idx_l, lane in enumerate(lanes):
                    a_lane = [x for x in lane if x["meta"]["has_audio"]]
                    if a_lane:
                        suffix = f" ({idx_l + 1})" if len(lanes) > 1 else ""
                        audio_tracks_xml.append({
                            "folder": fname,
                            "role_short": r_def["short"],
                            "ui_hex": ui_hex,
                            "ui_fill": r_def["ui_fill"],
                            "track_name": f"{prefix} {fname}{suffix}",
                            "track_enabled": track_en,
                            "clip_enabled": clip_en,
                            "is_muted": is_muted,
                            "color_res": a_col_res,
                            "color_ppro": a_col_ppro,
                            "clips": a_lane,
                        })

            unsynced_all = [u for fname in tracks_files.keys() for u in unsynced_by_track.get(fname, [])]
            unsynced_zone_start_frame = None
            tail_cursor = max_synced_frame + int(round(10.0 * exact_fps))

            if unsynced_all:
                unsynced_zone_start_frame = max_synced_frame + int(round(5.0 * exact_fps))
                u_vid_lane = []
                u_clean_aud_lane = []
                u_scratch_aud_lane = []

                for u in unsynced_all:
                    f_cfg = self.folder_configs[u["folder"]]
                    seq_dur_f = max(1, int(round(u["meta"]["duration"] * exact_fps)))
                    u_rms = rms_map.get(u.get("orig_path", u["path"]))
                    item = {
                        "seg_uid": next_seg_uid(),
                        "meta": u["meta"],
                        "start_frame": tail_cursor,
                        "end_frame": tail_cursor + seq_dur_f,
                        "in_sec": 0.0,
                        "out_sec": u["meta"]["duration"],
                        "speed_pct": None,
                        "is_unsynced": True,
                        "wf_thumb": make_waveform_thumb(u_rms, 0.0, u["meta"]["duration"]),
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
                        "folder": "Unsynced B-Roll",
                        "role_short": "B-ROLL",
                        "ui_hex": "#ec4899",
                        "ui_fill": "#4a1533",
                        "track_name": "[UNSYNCED B-ROLL]",
                        "track_enabled": True,
                        "clip_enabled": True,
                        "is_muted": False,
                        "color_res": "Pink",
                        "color_ppro": "Rose",
                        "clips": u_vid_lane,
                    })
                if u_clean_aud_lane:
                    audio_tracks_xml.append({
                        "folder": "Unsynced Audio",
                        "role_short": "UNSYNCED",
                        "ui_hex": "#ec4899",
                        "ui_fill": "#4a1533",
                        "track_name": "[UNSYNCED AUDIO]",
                        "track_enabled": True,
                        "clip_enabled": True,
                        "is_muted": False,
                        "color_res": "Pink",
                        "color_ppro": "Rose",
                        "clips": u_clean_aud_lane,
                    })
                if u_scratch_aud_lane:
                    audio_tracks_xml.append({
                        "folder": "Unsynced Scratch",
                        "role_short": "SCRATCH",
                        "ui_hex": "#78716c",
                        "ui_fill": "#1c1917",
                        "track_name": "[UNSYNCED SCRATCH - MUTED]",
                        "track_enabled": False,
                        "clip_enabled": (scratch_mode != "mute_and_disable"),
                        "is_muted": True,
                        "color_res": "Tan",
                        "color_ppro": "Tan",
                        "clips": u_scratch_aud_lane,
                    })

            total_frames = max(max_synced_frame, tail_cursor if unsynced_all else max_synced_frame)
            self.set_status("Đang đóng gói cấu trúc Timeline XML...", 0.95)
            exported_files = []

            if nle_mode in ("both", "resolve"):
                out_res = proj / f"Synced_{proj.name}_Resolve.xml"
                build_fcp7_xml(
                    out_res, f"Synced_{proj.name}", fps_key, seq_w, seq_h,
                    video_tracks_xml, audio_tracks_xml, total_frames, target_nle="resolve"
                )
                exported_files.append(f"• DaVinci Resolve:  {out_res.name}")
                self.log(f"[OK] Đã xuất XML DaVinci Resolve: {out_res}")

            if nle_mode in ("both", "premiere"):
                out_ppro = proj / f"Synced_{proj.name}_Premiere.xml"
                build_fcp7_xml(
                    out_ppro, f"Synced_{proj.name}", fps_key, seq_w, seq_h,
                    video_tracks_xml, audio_tracks_xml, total_frames, target_nle="premiere"
                )
                exported_files.append(f"• Adobe Premiere:   {out_ppro.name}")
                self.log(f"[OK] Đã xuất XML Adobe Premiere Pro: {out_ppro}")

            total_sec_ui = max(5.0, total_frames / exact_fps)
            unsynced_sec_ui = (unsynced_zone_start_frame / exact_fps) if unsynced_zone_start_frame is not None else None

            ui_v_tracks = []
            for idx, tr in enumerate(video_tracks_xml, start=1):
                code = f"V{idx}"
                ui_clips = []
                for c in tr["clips"]:
                    ui_clips.append({
                        "name": c["meta"]["path"].name,
                        "folder": tr["folder"],
                        "track_code": code,
                        "start_sec": c["start_frame"] / exact_fps,
                        "end_sec": c["end_frame"] / exact_fps,
                        "z_score": c.get("z_score", 0.0),
                        "drift_ppm": c.get("drift_ppm", 0.0),
                        "drift_note": c.get("drift_note", ""),
                        "is_master": c.get("is_master", False),
                        "is_unsynced": c.get("is_unsynced", False),
                        "wf_thumb": c.get("wf_thumb", []),
                    })
                ui_v_tracks.append({
                    "code": code,
                    "folder": tr["folder"],
                    "role_short": tr["role_short"],
                    "ui_hex": tr["ui_hex"],
                    "ui_fill": tr["ui_fill"],
                    "is_muted": False,
                    "clips": ui_clips,
                })

            ui_a_tracks = []
            for idx, tr in enumerate(audio_tracks_xml, start=1):
                code = f"A{idx}"
                ui_clips = []
                for c in tr["clips"]:
                    ui_clips.append({
                        "name": c["meta"]["path"].name,
                        "folder": tr["folder"],
                        "track_code": code,
                        "start_sec": c["start_frame"] / exact_fps,
                        "end_sec": c["end_frame"] / exact_fps,
                        "z_score": c.get("z_score", 0.0),
                        "drift_ppm": c.get("drift_ppm", 0.0),
                        "drift_note": c.get("drift_note", ""),
                        "is_master": c.get("is_master", False),
                        "is_unsynced": c.get("is_unsynced", False),
                        "wf_thumb": c.get("wf_thumb", []),
                    })
                ui_a_tracks.append({
                    "code": code,
                    "folder": tr["folder"],
                    "role_short": tr["role_short"],
                    "ui_hex": tr["ui_hex"],
                    "ui_fill": tr["ui_fill"],
                    "is_muted": tr["is_muted"],
                    "clips": ui_clips,
                })

            def _finish_ui():
                if not self.winfo_exists():
                    return
                self.last_export_dir = proj
                self.btn_open_xml_dir.configure(state="normal")
                self.kpi_synced.configure(text=f"{synced_clip_count} / {total}")
                self.kpi_drift.configure(text=f"{drift_fixed_count} clip")
                self.kpi_unsynced.configure(text=f"{unsynced_clip_count} clip")
                self.kpi_tracks.configure(text=f"{len(ui_v_tracks)}V • {len(ui_a_tracks)}A")
                self.mini_timeline.set_synced_data(ui_v_tracks, ui_a_tracks, total_sec_ui, unsynced_sec_ui)
                self.set_status(
                    f"Hoàn tất! Đã khớp {synced_clip_count}/{total} clip và xuất XML tại thư mục dự án.",
                    1.0,
                )
                messagebox.showinfo(
                    "Sync & Xuất XML hoàn tất",
                    f"Đã đồng bộ {synced_clip_count}/{total} clip thành công!\n\n"
                    + "\n".join(exported_files)
                    + "\n\n• Mở trong DaVinci Resolve: Ctrl + Shift + I\n"
                    + "• Mở trong Premiere Pro: Ctrl + I\n"
                    + "(Hoặc bấm nút 'Mở thư mục XML' ở góc phải trên màn hình)."
                )

            self.after(0, _finish_ui)

        except Exception as exc:
            self.log(f"\n[LỖI HỆ THỐNG]: {exc}")
            self.set_status(f"Lỗi: {exc}", 0.0)
            self.after(0, lambda msg=str(exc): messagebox.showerror("Lỗi xử lý", msg))
        finally:
            def _reset_btn():
                self.is_running = False
                if self.winfo_exists():
                    self.btn_run.configure(
                        state="normal",
                        text="⚡ BẮT ĐẦU SYNC & XUẤT TIMELINE XML",
                    )
            self.after(0, _reset_btn)


if __name__ == "__main__":
    app = AudioSyncBentoApp()
    app.mainloop()
