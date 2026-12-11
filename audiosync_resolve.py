import os
import re
import sys
import uuid
import json
import math
import time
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
        "Phiên bản Pastel Studio cần thư viện customtkinter.\n\n"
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
# CẤU HÌNH HỆ THỐNG, DSP & BẢNG MÀU PASTEL DỊU MẮT
# ==============================================================================
APP_VERSION = "v3.0 Pastel Complete"
PREFS_FILE = Path.home() / ".audiosync_pro_pastel_v3.json"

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

TRACK_LAYOUT_MODES = {
    "Chuẩn 1 Máy = 1 Track (Gọn nhất - Khuyên dùng)": "single_track",
    "Cho phép tách Track phụ nếu clip trùng giờ": "multi_lane",
}

DRIFT_MODES = {
    "Auto: Micro-Cut + WAV 24-bit (Khuyên dùng)": "microcut",
    "Time Remap XML + WAV 24-bit": "timeremap",
    "Chỉ đo Drift (Không cắt/co giãn)": "report_only",
}

SCRATCH_MUTE_MODES = {
    "Mute Track + Disable Clip (Vẫn thấy sóng âm)": "mute_and_disable",
    "Bỏ hẳn Scratch Audio máy quay (Timeline siêu gọn)": "strip_scratch",
    "Chỉ Mute đầu Track (Giữ Clip sáng)": "mute_track_only",
}

# Bảng màu Nordic Pastel dịu mắt, độ tương phản chữ cao dễ nhìn lâu
PASTEL = {
    "bg_root": "#F4F1EA",          # Kem yến mạch ấm dịu mắt (không chói trắng)
    "bg_card": "#FFFFFF",          # Thẻ Bento trắng sữa sạch sẽ
    "bg_well": "#FAF8F4",          # Lòng khung phụ kem nhạt
    "bg_row": "#F6F4EE",           # Dòng thiết bị pastel
    "bg_row_hover": "#ECE8DF",
    "border": "#E3DEC3",           # Viền đá ấm nhẹ
    "border_soft": "#E6E2D8",
    "text_main": "#2B303A",        # Chữ chính xám than sâu rõ nét
    "text_sub": "#5C6470",         # Chữ phụ xám dịu
    "text_muted": "#8C939E",
    "primary": "#4C6EF5",          # Xanh Periwinkle Pastel (Nút chính)
    "primary_hover": "#3B5BDB",
    "mint_bg": "#DCFCE7",          # Thẻ KPI Xanh Mint
    "mint_fg": "#15803D",
    "sky_bg": "#E0F2FE",           # Thẻ KPI Xanh Sky
    "sky_fg": "#0369A1",
    "peach_bg": "#FFEDD5",         # Thẻ KPI Cam Đào
    "peach_fg": "#C2410C",
    "rose_bg": "#FCE7F3",          # Thẻ KPI Hồng Phấn
    "rose_fg": "#BE185D",
    "lav_bg": "#EDE9FE",           # Thẻ Tím Lavender
    "lav_fg": "#6D28D9",
}

# Phân tầng thiết bị & màu Pastel đồng bộ sang nhãn màu DaVinci Resolve / Premiere Pro
ROLE_DEFS = {
    "MIXER": {
        "label": "Mixer / Bàn âm thanh",
        "short": "MIXER",
        "v_prio": None,
        "a_prio": 10,
        "v_color_res": None,
        "a_color_res": "Green",
        "v_color_ppro": None,
        "a_color_ppro": "Forest",
        "ui_stroke": "#2F9E44",
        "ui_fill": "#D3F9D8",
        "ui_wave": "#2B8A3E",
        "ui_text": "#1B4332",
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
        "ui_stroke": "#0CA678",
        "ui_fill": "#C3FAE8",
        "ui_wave": "#099268",
        "ui_text": "#0B4F3A",
        "default_audio": "clean",
    },
    "AMBIENT_REC": {
        "label": "Máy ghi âm / Boom",
        "short": "RECORDER",
        "v_prio": None,
        "a_prio": 30,
        "v_color_res": None,
        "a_color_res": "Purple",
        "v_color_ppro": None,
        "a_color_ppro": "Lavender",
        "ui_stroke": "#7950F2",
        "ui_fill": "#E5DBFF",
        "ui_wave": "#6741D9",
        "ui_text": "#3B2874",
        "default_audio": "clean",
    },
    "CAM_MAIN": {
        "label": "Máy chính (Cam A)",
        "short": "MÁY CHÍNH",
        "v_prio": 10,
        "a_prio": 80,
        "v_color_res": "Blue",
        "a_color_res": "Tan",
        "v_color_ppro": "Cerulean",
        "a_color_ppro": "Tan",
        "ui_stroke": "#339AF0",
        "ui_fill": "#D0EBFF",
        "ui_wave": "#1C7ED6",
        "ui_text": "#183B56",
        "default_audio": "mute",
    },
    "CAM_SUB": {
        "label": "Máy phụ (Cam B/C)",
        "short": "MÁY PHỤ",
        "v_prio": 20,
        "a_prio": 85,
        "v_color_res": "Orange",
        "a_color_res": "Tan",
        "v_color_ppro": "Mango",
        "a_color_ppro": "Tan",
        "ui_stroke": "#F76707",
        "ui_fill": "#FFE8CC",
        "ui_wave": "#E8590C",
        "ui_text": "#5C2B0E",
        "default_audio": "mute",
    },
    "DRONE": {
        "label": "Flycam / B-Roll S&Q",
        "short": "FLYCAM",
        "v_prio": 30,
        "a_prio": 88,
        "v_color_res": "Yellow",
        "a_color_res": "Tan",
        "v_color_ppro": "Yellow",
        "a_color_ppro": "Tan",
        "ui_stroke": "#F08C00",
        "ui_fill": "#FFF3BF",
        "ui_wave": "#E67700",
        "ui_text": "#5C3C00",
        "default_audio": "strip",
    },
}

AUDIO_SEG_TO_KEY = {
    "Giữ tiếng": "clean",
    "Tắt nháp": "mute",
    "Bỏ tiếng": "strip",
}
AUDIO_KEY_TO_SEG = {v: k for k, v in AUDIO_SEG_TO_KEY.items()}


# ==============================================================================
# NHẬN DIỆN TÊN THƯ MỤC, TRÍCH KHUNG HÌNH THUMBNAIL & XỬ LÝ TÍN HIỆU SỐ DSP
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
    """Nén đường bao RMS thật thành mảng gai sóng âm nhẹ để vẽ trực quan trên Timeline."""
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


def extract_video_ppm_thumb(path: Path, seek_sec: float = 0.5, w: int = 84, h: int = 48):
    """Trích siêu tốc 1 khung hình PPM P6 từ video để hiển thị lên ô Kính lúp khi chạy hiệu ứng Sync."""
    cmd = [
        FFMPEG_BIN, "-v", "error", "-nostdin",
        "-ss", f"{max(0.0, seek_sec):.2f}",
        "-i", str(path),
        "-frames:v", "1",
        "-vf", f"scale={w}:{h}:force_original_aspect_ratio=decrease,pad={w}:{h}:(ow-iw)/2:(oh-ih)/2:color=0x2B303A",
        "-f", "image2pipe", "-vcodec", "ppm", "pipe:1"
    ]
    try:
        proc = subprocess.run(
            cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            timeout=2.5, creationflags=WIN_NO_WINDOW
        )
        if proc.returncode == 0 and proc.stdout and proc.stdout.startswith(b"P6"):
            return proc.stdout
    except Exception:
        pass
    return None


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


# ==============================================================================
# BỘ TỐI ƯU TIMELINE NGHIÊM NGẶT "1 MÁY = 1 TRACK" (CHỐNG ĐẺ TRACK PHỤ)
# ==============================================================================
def consolidate_folder_to_single_track(synced_clips: list, unsynced_clips: list, exact_fps: float):
    """
    Đảm bảo mỗi thư mục thiết bị chỉ nằm gọn trên ĐÚNG 1 TRACK DUY NHẤT:
    1. Nếu 2 clip của cùng 1 máy lấn biên nhẹ (<= 2.0 giây do làm tròn frame hoặc dư pre-roll):
       Tự động cắt khít biên nối (Butt-Splice Trim) không tạo Track mới.
    2. Nếu 2 clip trùng giờ hoàn toàn (> 2.0 giây do file copy đúp hoặc khớp nhầm):
       Giữ lại clip có điểm Z-Score * thời lượng cao hơn, đưa clip trùng về đuôi kiểm tra
       của CHÍNH TRACK ĐÓ.
    """
    max_trim_frames = max(2, int(round(2.0 * exact_fps)))
    min_keep_frames = max(2, int(round(0.4 * exact_fps)))

    candidates = []
    for c in synced_clips:
        dur_sec = max(0.05, float(c["meta"]["duration"]))
        st_f = int(c["st_f"])
        slope = float(c.get("drift_slope", 0.0))
        eff_dur_f = max(1, int(round(dur_sec * (1.0 + slope) * exact_fps)))
        end_f = st_f + eff_dur_f
        prio = (
            1 if c.get("is_master") else 0,
            float(c.get("z_score", 0.0)) * math.log1p(dur_sec),
            -st_f,
        )
        candidates.append({
            "orig": c,
            "st_f": st_f,
            "end_f": end_f,
            "trim_in_sec": 0.0,
            "trim_out_sec": dur_sec,
            "was_trimmed": False,
            "prio": prio,
        })

    candidates.sort(key=lambda x: x["prio"], reverse=True)
    accepted = []
    demoted = list(unsynced_clips)

    for cand in candidates:
        s = cand["st_f"]
        e = cand["end_f"]
        in_s = cand["trim_in_sec"]
        out_s = cand["trim_out_sec"]
        trimmed = False
        conflict = False

        for ex in accepted:
            ex_s, ex_e = ex["st_f"], ex["end_f"]
            if max(s, ex_s) < min(e, ex_e):
                if ex_s <= s and (ex_e - s) <= max_trim_frames and (e - ex_e) >= min_keep_frames:
                    delta_sec = (ex_e - s) / exact_fps
                    s = ex_e
                    in_s += delta_sec
                    trimmed = True
                elif e <= ex_e and (e - ex_s) <= max_trim_frames and (ex_s - s) >= min_keep_frames:
                    delta_sec = (e - ex_s) / exact_fps
                    e = ex_s
                    out_s = max(in_s + 0.1, out_s - delta_sec)
                    trimmed = True
                else:
                    conflict = True
                    break

        if not conflict and (e - s) >= min_keep_frames:
            if any(max(s, ex["st_f"]) < min(e, ex["end_f"]) for ex in accepted):
                conflict = True

        if not conflict and (e - s) >= min_keep_frames:
            cand["st_f"] = s
            cand["end_f"] = e
            cand["trim_in_sec"] = in_s
            cand["trim_out_sec"] = out_s
            cand["was_trimmed"] = trimmed
            accepted.append(cand)
            accepted.sort(key=lambda x: x["st_f"])
        else:
            c_orig = cand["orig"]
            demoted.append({
                "path": c_orig["path"],
                "orig_path": c_orig.get("orig_path", c_orig["path"]),
                "meta": c_orig["meta"],
                "folder": c_orig.get("folder", ""),
                "init_start_sec": c_orig.get("init_start_sec", 0.0),
                "init_end_sec": c_orig.get("init_end_sec", c_orig["meta"]["duration"]),
                "demote_reason": "Trùng giờ trên cùng máy -> Xếp gọn cuối Track",
            })

    return accepted, demoted


def build_smart_microcut_segments(meta: dict, clip_rms: np.ndarray,
                                  base_start_frame: int, seq_dur_frames: int,
                                  drift_slope: float, seq_exact_fps: float,
                                  uid_alloc, z_score: float = 0.0,
                                  drift_note: str = "",
                                  init_start_sec: float = 0.0,
                                  max_end_frame: int = None) -> list:
    n_drifts = int(abs(round(seq_dur_frames * drift_slope)))
    if n_drifts == 0 or abs(drift_slope) < 1e-9:
        end_f = base_start_frame + seq_dur_frames
        if max_end_frame is not None and end_f > max_end_frame:
            end_f = max(base_start_frame + 1, max_end_frame)
        out_s = min(meta["duration"], (end_f - base_start_frame) / seq_exact_fps)
        return [{
            "seg_uid": uid_alloc(),
            "meta": meta,
            "start_frame": base_start_frame,
            "end_frame": end_f,
            "in_sec": 0.0,
            "out_sec": out_s,
            "speed_pct": None,
            "z_score": z_score,
            "drift_ppm": drift_slope * 1e6,
            "drift_note": drift_note,
            "init_start_sec": init_start_sec,
            "init_end_sec": init_start_sec + out_s,
            "wf_thumb": make_waveform_thumb(clip_rms, 0.0, out_s),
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
        end_f = base_start_frame + seq_dur_frames
        if max_end_frame is not None and end_f > max_end_frame:
            end_f = max(base_start_frame + 1, max_end_frame)
        out_s = min(meta["duration"], (end_f - base_start_frame) / seq_exact_fps)
        return [{
            "seg_uid": uid_alloc(),
            "meta": meta,
            "start_frame": base_start_frame,
            "end_frame": end_f,
            "in_sec": 0.0,
            "out_sec": out_s,
            "speed_pct": None,
            "z_score": z_score,
            "drift_ppm": drift_slope * 1e6,
            "drift_note": drift_note,
            "init_start_sec": init_start_sec,
            "init_end_sec": init_start_sec + out_s,
            "wf_thumb": make_waveform_thumb(clip_rms, 0.0, out_s),
        }]

    m_segs = len(cut_frames) - 1
    deltas = []
    for j in range(m_segs):
        mid_f = 0.5 * (cut_frames[j] + cut_frames[j + 1])
        deltas.append(int(round(mid_f * drift_slope)))

    segments = []
    for j in range(m_segs):
        st_f = max(0, base_start_frame + cut_frames[j] + deltas[j])
        if max_end_frame is not None and st_f >= max_end_frame - 1:
            break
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

        if max_end_frame is not None and end_f > max_end_frame:
            end_f = max(st_f + 1, max_end_frame)
            out_f = in_f + (end_f - st_f)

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
            "init_start_sec": init_start_sec + in_sec,
            "init_end_sec": init_start_sec + out_sec,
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
# TRÌNH XUẤT FCP7 XML CHUẨN DUAL-NLE (HỖ TRỢ MÀU RIÊNG CHO CLIP B-ROLL CUỐI TRACK)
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
                        clip_enabled: bool, default_color: str, track_note: str,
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

        # Đổi màu hồng Pastel (Pink/Rose) riêng cho các clip B-Roll nằm ở cuối cùng của Track máy đó
        if c.get("is_unsynced") and media_type == "video":
            eff_color = "Rose" if is_ppro else "Pink"
        else:
            eff_color = default_color

        clip_post_meta.append((ci, eff_color, track_note))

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
                default_color=col,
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
                    default_color=col,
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
                            default_color=col,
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
                        default_color=col,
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
# TIMELINE PASTEL TƯƠNG TÁC + HIỆU ỨNG TRƯỢT KHỚP HÌNH & SÓNG ÂM TRỰC TIẾP
# ==============================================================================
class PastelLiveTimeline(ctk.CTkFrame):
    HEADER_W = 190
    RULER_H = 26
    ROW_H = 38
    ROW_GAP = 6

    def __init__(self, master, **kwargs):
        super().__init__(
            master,
            fg_color=PASTEL["bg_card"],
            border_width=1,
            border_color=PASTEL["border_soft"],
            corner_radius=16,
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

        # Trạng thái hiệu ứng chuyển động khớp sóng âm (0.0 = trước Sync -> 1.0 = khớp chuẩn)
        self.anim_progress = 1.0
        self._anim_after_id = None
        self._anim_start_ts = 0.0
        self._anim_duration = 1.65
        self._laser_flash_alpha = 0.0
        self._scope_photo = None
        self._scope_master_wf = []
        self._scope_clip_wf = []
        self._scope_info_title = "Kính lúp đối chiếu Hình & Sóng âm"
        self._scope_info_sub = "Khi chạy Sync, sóng âm và khung hình của từng máy sẽ trượt khớp trực tiếp vào trục chuẩn"

        self._build_header()
        self._build_live_scope_bar()
        self._build_canvas()
        self._build_inspector()

    def _build_header(self):
        hdr = ctk.CTkFrame(self, fg_color="transparent")
        hdr.pack(fill="x", padx=16, pady=(10, 4))

        left = ctk.CTkFrame(hdr, fg_color="transparent")
        left.pack(side="left")

        ctk.CTkLabel(
            left,
            text="3. SƠ ĐỒ TIMELINE GỌN (1 MÁY = 1 TRACK) & HIỆU ỨNG KHỚP SÓNG",
            font=ctk.CTkFont(family="Segoe UI", size=12, weight="bold"),
            text_color=PASTEL["text_main"],
        ).pack(side="left")

        self.badge_mode = ctk.CTkLabel(
            left,
            text="CHỜ NẠP DỰ ÁN",
            font=ctk.CTkFont(family="Segoe UI", size=10, weight="bold"),
            fg_color=PASTEL["lav_bg"],
            text_color=PASTEL["lav_fg"],
            corner_radius=8,
            padx=10,
            pady=2,
        )
        self.badge_mode.pack(side="left", padx=(10, 0))

        ctrl = ctk.CTkFrame(hdr, fg_color="transparent")
        ctrl.pack(side="right")

        self.btn_replay = ctk.CTkButton(
            ctrl,
            text="▶ Xem hiệu ứng khớp sóng",
            width=162,
            height=26,
            corner_radius=8,
            fg_color=PASTEL["sky_bg"],
            hover_color="#BAE6FD",
            text_color=PASTEL["sky_fg"],
            text_color_disabled="#94A3B8",
            font=ctk.CTkFont(family="Segoe UI", size=11, weight="bold"),
            state="disabled",
            command=self.play_sync_glide_animation,
        )
        self.btn_replay.pack(side="left", padx=(0, 14))

        self.sw_hide_scratch = ctk.CTkSwitch(
            ctrl,
            text="Ẩn Track nháp",
            font=ctk.CTkFont(family="Segoe UI", size=11),
            text_color=PASTEL["text_sub"],
            progress_color=PASTEL["primary"],
            command=self._on_toggle_hide_scratch,
        )
        self.sw_hide_scratch.pack(side="left", padx=(0, 14))

        ctk.CTkLabel(
            ctrl,
            text="Thu phóng:",
            font=ctk.CTkFont(family="Segoe UI", size=11),
            text_color=PASTEL["text_sub"],
        ).pack(side="left", padx=(0, 4))

        self.zoom_slider = ctk.CTkSlider(
            ctrl,
            from_=1.0,
            to=8.0,
            number_of_steps=70,
            width=110,
            button_color=PASTEL["primary"],
            progress_color="#91A7FF",
            fg_color="#E2E8F0",
            command=self._on_zoom_slider,
        )
        self.zoom_slider.set(1.0)
        self.zoom_slider.pack(side="left")

        self.lbl_zoom = ctk.CTkLabel(
            ctrl,
            text="1.0x",
            width=36,
            font=ctk.CTkFont(family="Consolas", size=11, weight="bold"),
            text_color=PASTEL["primary"],
        )
        self.lbl_zoom.pack(side="left", padx=(4, 0))

    def _build_live_scope_bar(self):
        """Thanh Kính lúp đối chiếu khung hình Video + 2 dải sóng âm trượt khớp theo thời gian thực."""
        bar = ctk.CTkFrame(
            self,
            fg_color=PASTEL["bg_well"],
            border_width=1,
            border_color=PASTEL["border_soft"],
            corner_radius=10,
            height=62,
        )
        bar.pack(fill="x", padx=16, pady=(2, 6))

        self.scope_canvas = tk.Canvas(
            bar,
            bg=PASTEL["bg_well"],
            highlightthickness=0,
            bd=0,
            height=58,
        )
        self.scope_canvas.pack(fill="x", expand=True, padx=4, pady=2)
        self.scope_canvas.bind("<Configure>", lambda _e: self._redraw_scope_canvas())

    def _build_canvas(self):
        wrap = ctk.CTkFrame(
            self,
            fg_color=PASTEL["bg_well"],
            corner_radius=12,
            border_width=1,
            border_color=PASTEL["border_soft"],
        )
        wrap.pack(fill="both", expand=True, padx=16, pady=(0, 6))

        self.canvas = tk.Canvas(
            wrap,
            bg=PASTEL["bg_well"],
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
        insp = ctk.CTkFrame(self, fg_color="#F1EFE8", corner_radius=9, height=30)
        insp.pack(fill="x", padx=16, pady=(0, 10))

        self.lbl_inspector = ctk.CTkLabel(
            insp,
            text="💡 Mẹo: Mỗi thư mục thiết bị được tối ưu gọn thành 1 Track duy nhất. Sau khi Sync, bấm vào từng Clip để xem độ khớp Z-Score & Clock Drift.",
            font=ctk.CTkFont(family="Segoe UI", size=11),
            text_color=PASTEL["text_sub"],
            anchor="w",
        )
        self.lbl_inspector.pack(fill="x", padx=12, pady=5)

    def update_live_scope_match(self, title: str, subtitle: str, master_wf: list, clip_wf: list,
                                ppm_bytes=None, slide_ratio: float = 1.0):
        """Cập nhật trực tiếp khung hình Video + 2 dải sóng âm trượt chập vào nhau trên thanh Kính lúp."""
        self._scope_info_title = title
        self._scope_info_sub = subtitle
        self._scope_master_wf = master_wf or []
        self._scope_clip_wf = clip_wf or []
        if ppm_bytes:
            try:
                self._scope_photo = tk.PhotoImage(data=ppm_bytes)
            except Exception:
                self._scope_photo = None
        else:
            self._scope_photo = None
        self._redraw_scope_canvas(slide_ratio=slide_ratio)

    def _redraw_scope_canvas(self, slide_ratio: float = None):
        c = self.scope_canvas
        c.delete("all")
        w = max(360, c.winfo_width())
        h = 58
        ratio = self.anim_progress if slide_ratio is None else slide_ratio

        tx1, ty1, tx2, ty2 = 8, 5, 92, 53
        c.create_rectangle(tx1, ty1, tx2, ty2, fill="#2B303A", outline="#CBD5E1", width=1)
        if self._scope_photo is not None:
            c.create_image((tx1 + tx2) // 2, (ty1 + ty2) // 2, image=self._scope_photo)
        else:
            c.create_rectangle(tx1 + 3, ty1 + 3, tx2 - 3, ty2 - 3, fill="#E0F2FE", outline="")
            c.create_text((tx1 + tx2) // 2, (ty1 + ty2) // 2 - 5, text="🎬 / 🎙", fill="#0369A1", font=("Segoe UI", 12))
            c.create_text((tx1 + tx2) // 2, ty2 - 11, text="LIVE SCOPE", fill="#0284C7", font=("Segoe UI", 6, "bold"))

        info_x = 104
        wave_x1 = min(430, max(270, int(w * 0.43)))
        c.create_text(
            info_x, 18, text=self._scope_info_title[:46],
            anchor="w", fill=PASTEL["text_main"], font=("Segoe UI", 10, "bold")
        )
        c.create_text(
            info_x, 39, text=self._scope_info_sub[:62],
            anchor="w", fill=PASTEL["text_sub"], font=("Segoe UI", 9)
        )

        wx2 = w - 10
        if wx2 - wave_x1 < 90:
            return
        c.create_rectangle(wave_x1, 5, wx2, h - 5, fill="#FFFFFF", outline="#DCE3EC", width=1)
        mid_y = h // 2
        c.create_line(wave_x1 + 1, mid_y, wx2 - 1, mid_y, fill="#E2E8F0", width=1)

        m_wf = self._scope_master_wf if self._scope_master_wf else [0.25, 0.65, 0.9, 0.4, 0.75, 0.35, 0.85, 0.5] * 6
        c_wf = self._scope_clip_wf if self._scope_clip_wf else m_wf

        inner_w = (wx2 - wave_x1) - 16
        n_pts = min(48, len(m_wf))
        step_x = inner_w / max(1, n_pts)
        shift_px = (1.0 - ratio) * 38.0 * math.cos(ratio * math.pi * 1.5)
        locked = (ratio >= 0.97)

        for i in range(n_pts):
            bx = wave_x1 + 8 + i * step_x
            amp_m = m_wf[min(len(m_wf) - 1, int((i / n_pts) * len(m_wf)))]
            hm = max(2.0, amp_m * 18.0)
            c.create_line(bx, mid_y - 2, bx, mid_y - 2 - hm, fill="#2F9E44", width=2)

            cx_bar = bx + shift_px
            if wave_x1 + 4 <= cx_bar <= wx2 - 4:
                amp_c = c_wf[min(len(c_wf) - 1, int((i / n_pts) * len(c_wf)))]
                hc = max(2.0, amp_c * 18.0)
                col_c = "#10B981" if (locked and amp_c > 0.55) else "#3B82F6"
                c.create_line(cx_bar, mid_y + 2, cx_bar, mid_y + 2 + hc, fill=col_c, width=2)

        badge_txt = "✓ KHỚP KHUNG HÌNH" if locked else "⇄ ĐANG DÒ ĐỈNH SÓNG..."
        badge_bg = "#DCFCE7" if locked else "#E0F2FE"
        badge_fg = "#15803D" if locked else "#0369A1"
        c.create_rectangle(wx2 - 126, 8, wx2 - 6, 23, fill=badge_bg, outline="")
        c.create_text(wx2 - 66, 15, text=badge_txt, fill=badge_fg, font=("Segoe UI", 7, "bold"))

    def play_sync_glide_animation(self):
        """Kích hoạt hiệu ứng các cặp khối Hình + Sóng âm trượt mượt 60fps từ vị trí thô vào đúng Timecode khớp sóng."""
        if self.mode != "synced":
            return
        if self._anim_after_id is not None:
            self.after_cancel(self._anim_after_id)
            self._anim_after_id = None

        self.anim_progress = 0.0
        self._laser_flash_alpha = 0.0
        self._anim_start_ts = time.perf_counter()
        self._tick_glide_animation()

    def _tick_glide_animation(self):
        elapsed = time.perf_counter() - self._anim_start_ts
        t = min(1.0, elapsed / self._anim_duration)
        eased = 1.0 - math.pow(1.0 - t, 3) * math.cos(t * math.pi * 0.85)
        self.anim_progress = max(0.0, min(1.03, eased))

        if 0.78 <= t <= 1.0:
            self._laser_flash_alpha = math.sin(((t - 0.78) / 0.22) * math.pi)
        else:
            self._laser_flash_alpha = 0.0

        self._redraw_scope_canvas(slide_ratio=min(1.0, t * 1.08))
        self.redraw()

        if t < 1.0:
            self._anim_after_id = self.after(16, self._tick_glide_animation)
        else:
            self.anim_progress = 1.0
            self._laser_flash_alpha = 0.0
            self._anim_after_id = None
            self._redraw_scope_canvas(slide_ratio=1.0)
            self.redraw()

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
            self.update_live_scope_match(
                title=f"{clicked['name']}  •  {clicked['track_code']} ({clicked['folder']})",
                subtitle=f"Vị trí chuẩn: {format_tc(clicked['start_sec'])} → {format_tc(clicked['end_sec'])}  |  Z-Score: {clicked.get('z_score', 0.0):.1f}",
                master_wf=self._scope_master_wf,
                clip_wf=clicked.get("wf_thumb", []),
                ppm_bytes=clicked.get("ppm_thumb"),
                slide_ratio=1.0,
            )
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
        if self.mode == "synced" and self._anim_after_id is None:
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
        pin = "📌 [Đang chọn] " if locked else "🔎 "
        st_tc = format_tc(info["start_sec"])
        end_tc = format_tc(info["end_sec"])
        z_val = info.get("z_score", 0.0)
        if info.get("is_master"):
            z_txt = "Track chuẩn làm mốc (Master)"
        elif info.get("is_unsynced"):
            reason = info.get("drift_note") or "B-Roll không tiếng -> Xếp gọn cuối Track máy này"
            z_txt = reason
        else:
            quality = "Khớp tuyệt đối" if z_val >= 14.0 else ("Khớp tốt" if z_val >= 8.0 else "Khớp vừa")
            z_txt = f"Z-Score: {z_val:.1f} ({quality})"

        ppm = info.get("drift_ppm", 0.0)
        d_note = info.get("drift_note", "")
        if not info.get("is_unsynced") and abs(ppm) >= 1.0 and d_note:
            drift_txt = f"  |  Clock Drift: {ppm:+.1f} ppm ({d_note})"
        else:
            drift_txt = ""

        self.lbl_inspector.configure(
            text=f"{pin}{info['name']}   •   {info['track_code']} ({info['folder']})   •   {st_tc} → {end_tc}   •   {z_txt}{drift_txt}",
            text_color=PASTEL["text_main"],
        )

    def set_preview_layout(self, v_rows: list, a_rows: list):
        self.mode = "preview"
        self.anim_progress = 1.0
        self.btn_replay.configure(state="disabled")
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
            text=f"GỌN {len(v_rows)}V + {len(a_rows)}A (1 MÁY = 1 TRACK)",
            fg_color=PASTEL["sky_bg"],
            text_color=PASTEL["sky_fg"],
        )
        self.update_live_scope_match(
            title=f"Sẵn sàng đồng bộ {len(v_rows)} Track Hình & {len(a_rows)} Track Tiếng",
            subtitle="Mỗi máy quay đã được gom gọn vào đúng 1 Track duy nhất — Bấm BẮT ĐẦU ĐỒNG BỘ để chạy khớp sóng",
            master_wf=[],
            clip_wf=[],
            ppm_bytes=None,
            slide_ratio=0.0,
        )
        self.redraw()

    def set_synced_data(self, v_tracks: list, a_tracks: list, total_sec: float,
                        unsynced_start_sec=None, master_wf: list = None,
                        hero_clip: dict = None, animate: bool = True):
        self.mode = "synced"
        self.selected_clip = None
        self.video_tracks = v_tracks
        self.audio_tracks = a_tracks
        self.total_sec = max(10.0, float(total_sec))
        self.unsynced_start_sec = unsynced_start_sec
        self.pan_px = 0.0
        self.btn_replay.configure(state="normal")
        self.badge_mode.configure(
            text=f"ĐÃ KHỚP CHUẨN • {len(v_tracks)}V + {len(a_tracks)}A",
            fg_color=PASTEL["mint_bg"],
            text_color=PASTEL["mint_fg"],
        )
        if master_wf:
            self._scope_master_wf = master_wf
        if hero_clip:
            self.update_live_scope_match(
                title=f"Đã khớp sóng & hình: {hero_clip['name']} ({hero_clip['folder']})",
                subtitle=f"Khóa chính xác tại {format_tc(hero_clip['start_sec'])}  |  Z-Score: {hero_clip.get('z_score', 0.0):.1f}",
                master_wf=self._scope_master_wf,
                clip_wf=hero_clip.get("wf_thumb", []),
                ppm_bytes=hero_clip.get("ppm_thumb"),
                slide_ratio=0.0 if animate else 1.0,
            )
        if animate:
            self.play_sync_glide_animation()
        else:
            self.anim_progress = 1.0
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
            fill="#16A34A", width=1, dash=(4, 2), tags="playhead_overlay"
        )
        tc_str = format_tc(t_sec)
        bx = min(w - 38, max(self.HEADER_W + 32, self.hover_x))
        self.canvas.create_rectangle(
            bx - 30, 3, bx + 30, 19,
            fill="#DCFCE7", outline="#16A34A", width=1, tags="playhead_overlay"
        )
        self.canvas.create_text(
            bx, 11, text=tc_str, fill="#14532D",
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
                text="CHƯA CHỌN THƯ MỤC BUỔI QUAY",
                fill=PASTEL["text_main"],
                font=("Segoe UI", 12, "bold"),
            )
            self.canvas.create_text(
                w // 2, h // 2 + 14,
                text="Kéo thả thư mục dự án (gồm các folder Mixer, Mic cài áo, Cam_A, Cam_B...) vào cửa sổ để bắt đầu",
                fill=PASTEL["text_sub"],
                font=("Segoe UI", 10),
            )
            return

        vis_v = list(reversed(self.video_tracks))
        vis_a = [t for t in self.audio_tracks if not (self.hide_scratch and t.get("is_muted"))]

        top_pad = 8
        content_h = (
            top_pad
            + len(vis_v) * (self.ROW_H + self.ROW_GAP)
            + self.RULER_H + 6
            + len(vis_a) * (self.ROW_H + self.ROW_GAP)
            + 12
        )
        self._content_h = max(h, content_h)
        self.canvas.configure(scrollregion=(0, 0, w, self._content_h))

        avail_w = max(120.0, float(w - self.HEADER_W - 18))
        virtual_w = avail_w * self.zoom

        def sec_to_x(sec_val: float) -> float:
            return self.HEADER_W + (sec_val / max(1e-3, self.total_sec)) * virtual_w - self.pan_px

        self.canvas.create_rectangle(0, 0, w, self._content_h, fill=PASTEL["bg_well"], outline="")
        if self.mode == "synced" and self.unsynced_start_sec is not None:
            ux = max(float(self.HEADER_W), sec_to_x(self.unsynced_start_sec))
            if ux < w:
                self.canvas.create_rectangle(ux, 0, w, self._content_h, fill="#FDF2F8", outline="")
                self.canvas.create_line(ux, 0, ux, self._content_h, fill="#F472B6", width=1, dash=(4, 3))
                if ux + 95 < w:
                    self.canvas.create_text(
                        ux + 8, 12, text="VÙNG B-ROLL CUỐI TRACK", anchor="w",
                        fill="#BE185D", font=("Segoe UI", 8, "bold")
                    )

        if self.mode == "synced":
            raw_step = (self.total_sec / max(4.0, (avail_w / 110.0) * self.zoom))
            nice_steps = [1, 2, 5, 10, 15, 30, 60, 120, 300, 600, 900, 1800]
            tick_step = next((s for s in nice_steps if s >= raw_step), 1800)
        else:
            tick_step = 20

        t_cur = 0.0
        tick_positions = []
        while t_cur <= self.total_sec + 1e-3:
            tx = sec_to_x(t_cur)
            if self.HEADER_W + 4 <= tx <= w - 8:
                self.canvas.create_line(tx, 0, tx, self._content_h, fill="#EAE6DD", width=1)
                tick_positions.append((tx, t_cur))
            t_cur += tick_step

        uid_video_centers = {}
        laser_lock_xs = []

        y_cursor = top_pad
        for tr in vis_v:
            self._draw_track_row(tr, y_cursor, w, sec_to_x, is_video=True,
                                 uid_centers=uid_video_centers, laser_xs=laser_lock_xs)
            y_cursor += self.ROW_H + self.ROW_GAP

        ruler_y1 = y_cursor + 1
        ruler_y2 = ruler_y1 + self.RULER_H
        self.canvas.create_rectangle(0, ruler_y1, w, ruler_y2, fill="#EFECE4", outline="#DFDBD0")
        for tx, t_val in tick_positions:
            self.canvas.create_line(tx, ruler_y1, tx, ruler_y1 + 5, fill="#94A3B8", width=1)
            self.canvas.create_line(tx, ruler_y2 - 5, tx, ruler_y2, fill="#94A3B8", width=1)
            if self.mode == "synced":
                self.canvas.create_text(
                    tx + 3, (ruler_y1 + ruler_y2) // 2,
                    text=format_tc(t_val), anchor="w", fill="#475569", font=("Consolas", 8)
                )

        y_cursor = ruler_y2 + 5
        for tr in vis_a:
            self._draw_track_row(tr, y_cursor, w, sec_to_x, is_video=False,
                                 uid_centers=uid_video_centers, laser_xs=laser_lock_xs)
            y_cursor += self.ROW_H + self.ROW_GAP

        if self._laser_flash_alpha > 0.08 and laser_lock_xs:
            for lx in laser_lock_xs[:18]:
                if self.HEADER_W + 4 < lx < w - 4:
                    self.canvas.create_line(
                        lx, top_pad, lx, y_cursor,
                        fill="#10B981", width=2, dash=(3, 2)
                    )

        self._redraw_left_headers_mask(vis_v, vis_a, top_pad, ruler_y1, ruler_y2)
        if self.mode == "synced" and self.hover_x is not None and self._anim_after_id is None:
            self.redraw_playhead_only()

    def _draw_track_row(self, tr: dict, y1: int, canvas_w: int, sec_to_x,
                        is_video: bool, uid_centers: dict, laser_xs: list):
        y2 = y1 + self.ROW_H
        is_muted = tr.get("is_muted", False)
        row_bg = "#F3F1EC" if is_muted else "#FFFFFF"
        self.canvas.create_rectangle(self.HEADER_W + 1, y1, canvas_w, y2, fill=row_bg, outline="#ECE8DF")

        p = self.anim_progress
        mute_visual = is_muted and (p >= 0.92)

        for clip in tr.get("clips", []):
            s_init = clip.get("init_start_sec", clip["start_sec"])
            e_init = clip.get("init_end_sec", clip["end_sec"])
            cur_s = s_init + (clip["start_sec"] - s_init) * p
            cur_e = e_init + (clip["end_sec"] - e_init) * p

            x1 = sec_to_x(cur_s)
            x2 = sec_to_x(cur_e)
            if x2 < self.HEADER_W + 1 or x1 > canvas_w:
                continue
            cx1 = max(float(self.HEADER_W + 2), x1)
            cx2 = min(float(canvas_w - 2), max(cx1 + 4.0, x2))
            cw = cx2 - cx1

            is_unsync = clip.get("is_unsynced", False)
            if mute_visual:
                fill_col, stroke_col, wave_col, txt_col = "#EFECE6", "#B8B2A6", "#A8A29E", "#78716C"
            elif is_unsync:
                fill_col, stroke_col, wave_col, txt_col = "#FCE7F3", "#EC4899", "#DB2777", "#831843"
            else:
                fill_col = tr.get("ui_fill", "#D0EBFF")
                stroke_col = tr.get("ui_stroke", "#339AF0")
                wave_col = tr.get("ui_wave", "#1C7ED6")
                txt_col = tr.get("ui_text", "#183B56")

            is_sel = (self.selected_clip is clip)
            out_w = 2 if (is_sel or (0.01 < p < 0.99 and not clip.get("is_master"))) else 1
            out_col = "#2B303A" if is_sel else stroke_col

            self.canvas.create_rectangle(
                cx1, y1 + 2, cx2, y2 - 2,
                fill=fill_col, outline=out_col, width=out_w
            )

            if is_video:
                self.canvas.create_rectangle(cx1 + 1, y1 + 2, cx2 - 1, y1 + 8, fill=stroke_col, outline="")
                if cw >= 24:
                    hole_x = cx1 + 5
                    while hole_x < cx2 - 6:
                        self.canvas.create_rectangle(hole_x, y1 + 4, hole_x + 4, y1 + 6, fill="#FFFFFF", outline="")
                        hole_x += 10
            else:
                self.canvas.create_rectangle(cx1 + 1, y1 + 2, cx2 - 1, y1 + 5, fill=stroke_col, outline="")

            wf = clip.get("wf_thumb")
            if wf and cw >= 12.0:
                n_bars = min(len(wf), max(4, int(cw // 4)))
                max_bar_h = (self.ROW_H - 16) if is_video else (self.ROW_H - 13)
                base_y = y2 - 3
                step_px = (cw - 4.0) / n_bars
                for b_i in range(n_bars):
                    src_idx = min(len(wf) - 1, int((b_i / n_bars) * len(wf)))
                    amp = wf[src_idx]
                    bh = max(2.0, amp * max_bar_h)
                    bx = cx1 + 2.0 + b_i * step_px + step_px * 0.5
                    self.canvas.create_line(
                        bx, base_y, bx, base_y - bh,
                        fill=wave_col, width=2 if step_px > 3.4 else 1
                    )

            if cw >= 48.0:
                max_chars = max(5, int((cw - 10) // 6.5))
                disp_name = clip["name"]
                if len(disp_name) > max_chars:
                    disp_name = disp_name[:max_chars - 2] + ".."
                ty = (y1 + 15) if is_video else (y1 + 12)
                self.canvas.create_text(
                    cx1 + 5, ty,
                    text=disp_name, anchor="w",
                    fill=txt_col, font=("Segoe UI", 8, "bold")
                )

            uid = clip.get("seg_uid")
            mid_cx = 0.5 * (cx1 + cx2)
            if uid is not None:
                if is_video:
                    uid_centers[uid] = (mid_cx, y2 - 2, stroke_col)
                    if not is_unsync:
                        laser_xs.append(cx1 + min(18.0, cw * 0.3))
                elif uid in uid_centers and (0.01 < p < 0.99 or is_sel):
                    vx, vy, vcol = uid_centers[uid]
                    if abs(vx - mid_cx) < 6.0:
                        self.canvas.create_line(
                            vx, vy, mid_cx, y1 + 2,
                            fill=vcol, width=1, dash=(2, 2)
                        )

            if self.mode == "synced":
                self.hit_boxes.append((cx1, y1 + 2, cx2, y2 - 2, clip))

    def _redraw_left_headers_mask(self, vis_v, vis_a, top_pad, ruler_y1, ruler_y2):
        self.canvas.create_rectangle(0, 0, self.HEADER_W, self._content_h, fill="#EFECE6", outline="")
        self.canvas.create_line(self.HEADER_W, 0, self.HEADER_W, self._content_h, fill="#D8D3C8", width=1)

        self.canvas.create_rectangle(0, ruler_y1, self.HEADER_W, ruler_y2, fill="#E5E0D5", outline="#D5CFC2")
        self.canvas.create_text(
            12, (ruler_y1 + ruler_y2) // 2,
            text="HÌNH ▲  │  ▼ TIẾNG",
            anchor="w", fill="#475569", font=("Segoe UI", 8, "bold")
        )

        y
