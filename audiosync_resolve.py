import os
import re
import sys
import time
import uuid
import json
import wave
import struct
import shutil
import socket
import zlib
import base64
import hashlib
import threading
import webbrowser
import unicodedata
import subprocess
from datetime import datetime
from pathlib import Path
from collections import deque
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import xml.etree.ElementTree as ET
from xml.dom import minidom

import numpy as np
from scipy.fft import rfft, irfft, next_fast_len
from scipy.signal import stft
from scipy.ndimage import uniform_filter1d

try:
    import webview
    HAS_WEBVIEW = True
except Exception:
    webview = None
    HAS_WEBVIEW = False

# ==============================================================================
# 1. CẤU HÌNH HỆ THỐNG & HẰNG SỐ DSP (v6.0 12-BAND + 8kHz GCC-PHAT + WLS GRAPH)
# ==============================================================================
APP_VERSION = "v6.0 Ultra 12-Band GCC-PHAT & Smart Chronology"
PREFS_FILE = Path.home() / ".audiosync_pro_v5_prefs.json"

RAW_SR = 8000
NPERSEG = 128
NOVERLAP = 96
HOP = NPERSEG - NOVERLAP              # 32 mẫu
FINE_SR = RAW_SR // HOP               # 250 Hz (4ms/mẫu cho Tầng 2 + Waveform Thumb)
COARSE_DECIM = 5
COARSE_SR = FINE_SR // COARSE_DECIM   # 50 Hz (20ms/mẫu cho Tầng 1 Compound FFT)
N_SPEC_BANDS = 12                     # 12 dải tần logarit từ 187 Hz -> 3937 Hz
PPRO_TICKS_PER_SEC = 254016000000

# Các lát cắt bin STFT (NPERSEG=128 tại 8000Hz -> mỗi bin 62.5Hz)
BAND_SLICES = (
    (3, 5), (5, 7), (7, 9), (9, 12),
    (12, 15), (15, 19), (19, 24), (24, 30),
    (30, 37), (37, 45), (45, 54), (54, 63),
)

VIDEO_EXTS = {".mp4", ".mov", ".mxf", ".mkv", ".avi", ".mts", ".m2ts"}
AUDIO_EXTS = {".wav", ".mp3", ".m4a", ".aac", ".flac", ".aif", ".aiff"}
MEDIA_EXTS = VIDEO_EXTS | AUDIO_EXTS

FP_CACHE_DIRNAME = ".audiosync_cache_v6"
DRIFT_FIX_DIRNAME = "_DriftFixed_Audio"
IGNORE_DIRS = {
    FP_CACHE_DIRNAME, ".audiosync_cache_v5", DRIFT_FIX_DIRNAME,
    ".git", "__pycache__", "build", "dist", "$RECYCLE.BIN", "System Volume Information"
}
PROXY_DIR_NAMES = {
    "sub", "thmbnl", "proxy", "proxies", "optimized media",
    "render files", ".peakfiles", "cacheclip", ".gallery"
}
CARD_WRAPPER_NAMES = {
    "private", "m4root", "clip", "dcim", "avchd", "bdmv",
    "stream", "xdroot", "contents", "video", "general"
}
GROUP_CONTAINER_NAMES = {
    "video", "videos", "audio", "audios", "sound", "sounds",
    "am_thanh", "amthanh", "footage", "media", "source", "sources",
    "raw", "cam", "cams", "camera", "cameras", "may_quay", "mayquay",
    "quay", "mic", "mics", "recorder", "recorders"
}

AUTO_GRAPH_MASTER = "__AUTO_GRAPH__"
WIN_NO_WINDOW = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0


def _resolve_bundled_bin(name: str) -> str:
    exe = f"{name}.exe" if sys.platform == "win32" else name
    if hasattr(sys, "_MEIPASS"):
        p = Path(sys._MEIPASS) / exe
        if p.is_file():
            return str(p)

    bases = [Path(sys.executable).resolve().parent]
    if "__file__" in globals():
        bases.append(Path(__file__).resolve().parent)
    for base in bases:
        cand = base / exe
        if cand.is_file():
            return str(cand)

    found = shutil.which(name) or shutil.which(exe)
    if found:
        return found

    if sys.platform == "win32":
        local_app = os.environ.get("LOCALAPPDATA", "")
        if local_app:
            winget_dir = Path(local_app) / "Microsoft" / "WinGet" / "Packages"
            if winget_dir.is_dir():
                hits = list(winget_dir.rglob(exe))
                if hits:
                    return str(hits[0])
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

ROLE_DEFS = {
    "MIXER": {
        "label": "Mixer / Soundboard", "short": "MIXER",
        "v_prio": None, "a_prio": 10,
        "v_color_res": None, "a_color_res": "Green",
        "v_color_ppro": None, "a_color_ppro": "Forest",
        "stroke": "#10B981", "fill": "#DCFCE7", "wave": "#34D399", "text": "#065F46", "badge": "#A7F3D0",
        "default_audio": "clean",
    },
    "LAV": {
        "label": "Mic cài áo / Wireless", "short": "MIC CÀI ÁO",
        "v_prio": None, "a_prio": 20,
        "v_color_res": None, "a_color_res": "Teal",
        "v_color_ppro": None, "a_color_ppro": "Caribbean",
        "stroke": "#14B8A6", "fill": "#CCFBF1", "wave": "#2DD4BF", "text": "#115E59", "badge": "#99F6E4",
        "default_audio": "clean",
    },
    "AMBIENT_REC": {
        "label": "Recorder / Boom", "short": "RECORDER",
        "v_prio": None, "a_prio": 30,
        "v_color_res": None, "a_color_res": "Purple",
        "v_color_ppro": None, "a_color_ppro": "Lavender",
        "stroke": "#A855F7", "fill": "#F3E8FF", "wave": "#C084FC", "text": "#6B21A8", "badge": "#E9D5FF",
        "default_audio": "clean",
    },
    "CAM_MAIN": {
        "label": "Máy chính (Cam A)", "short": "CAM CHÍNH",
        "v_prio": 10, "a_prio": 80,
        "v_color_res": "Blue", "a_color_res": "Tan",
        "v_color_ppro": "Cerulean", "a_color_ppro": "Tan",
        "stroke": "#3B82F6", "fill": "#DBEAFE", "wave": "#60A5FA", "text": "#1E40AF", "badge": "#BFDBFE",
        "default_audio": "mute",
    },
    "CAM_SUB": {
        "label": "Máy phụ (Cam B/C)", "short": "CAM PHỤ",
        "v_prio": 20, "a_prio": 85,
        "v_color_res": "Orange", "a_color_res": "Tan",
        "v_color_ppro": "Mango", "a_color_ppro": "Tan",
        "stroke": "#F97316", "fill": "#FFEDD5", "wave": "#FB923C", "text": "#9A3412", "badge": "#FED7AA",
        "default_audio": "mute",
    },
    "DRONE": {
        "label": "Flycam / B-Roll", "short": "FLYCAM",
        "v_prio": 30, "a_prio": 88,
        "v_color_res": "Yellow", "a_color_res": "Tan",
        "v_color_ppro": "Rose", "a_color_ppro": "Tan",
        "stroke": "#EC4899", "fill": "#FCE7F3", "wave": "#F472B6", "text": "#9D174D", "badge": "#FBCFE8",
        "default_audio": "strip",
    },
}


# ==============================================================================
# 2. BỘ ƯỚC TÍNH THỜI GIAN SYNC & TIỆN ÍCH SẮP XẾP TỰ NHIÊN
# ==============================================================================
def format_eta_vn(seconds: float) -> str:
    seconds = max(0.0, float(seconds))
    if seconds < 1.0:
        return "< 1 giây"
    if seconds < 60.0:
        return f"~{seconds:.1f} giây"
    mins = int(seconds // 60)
    secs = int(round(seconds % 60))
    return f"~{mins} phút {secs:02d} giây"


def natural_sort_key(path_or_str) -> tuple:
    s = path_or_str.name if isinstance(path_or_str, Path) else str(path_or_str)
    parts = re.split(r"(\d+)", s.lower())
    return tuple(int(p) if p.isdigit() else p for p in parts)


def cache_key_for_file(path: Path, st_stat=None) -> str:
    st = st_stat or path.stat()
    sig = f"v6|{path.resolve()}|{st.st_size}|{st.st_mtime_ns}"
    return hashlib.sha1(sig.encode("utf-8")).hexdigest()[:20]


def estimate_project_sync_time(tracks_files: dict, cache_root: Path, speed_factor: float = 1.0) -> dict:
    workers = min(12, max(2, os.cpu_count() or 4))
    total_files = 0
    cached_files = 0
    wav_mb = 0.0
    video_mb = 0.0
    uncached_video_count = 0
    uncached_audio_count = 0

    for flist in tracks_files.values():
        for fp in flist:
            total_files += 1
            try:
                st = fp.stat()
                sz_mb = st.st_size / (1024.0 * 1024.0)
                c_file = cache_root / f"{cache_key_for_file(fp, st)}.npz"
                if c_file.is_file():
                    cached_files += 1
                    continue
                if fp.suffix.lower() == ".wav":
                    wav_mb += sz_mb
                    uncached_audio_count += 1
                elif fp.suffix.lower() in AUDIO_EXTS:
                    video_mb += sz_mb * 1.5
                    uncached_audio_count += 1
                else:
                    video_mb += sz_mb
                    uncached_video_count += 1
            except Exception:
                uncached_video_count += 1

    eff_parallel = max(1.5, workers * 0.62)
    t_cache = cached_files * 0.004
    t_wav = (wav_mb / 320.0) + (uncached_audio_count * 0.020 / eff_parallel)
    t_vid_spawn = ((uncached_video_count + uncached_audio_count) * 0.085) / eff_parallel
    t_vid_decode = (video_mb / (68.0 * eff_parallel))

    decode_sec = (t_cache + t_wav + t_vid_spawn + t_vid_decode) * max(0.35, min(3.0, speed_factor))

    n_tracks = max(1, len(tracks_files))
    est_queries = total_files * max(1, n_tracks - 1)
    match_sec = 0.15 + (est_queries * 0.012)
    xml_sec = 0.08 + total_files * 0.002

    total_est = max(0.25, decode_sec + match_sec + xml_sec)
    total_mb = wav_mb + video_mb
    return {
        "estimated_sec": round(total_est, 2),
        "estimated
