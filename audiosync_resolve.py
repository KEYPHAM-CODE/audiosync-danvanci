import os
import re
import sys
import time
import uuid
import json
import wave
import shutil
import socket
import zlib
import base64
import hashlib
import threading
import webbrowser
import unicodedata
import subprocess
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
# 1. CẤU HÌNH HỆ THỐNG & HẰNG SỐ DSP (v5.0 COARSE-TO-FINE + GCC-PHAT + ETA)
# ==============================================================================
APP_VERSION = "v5.0 Turbo GCC-PHAT & ETA"
PREFS_FILE = Path.home() / ".audiosync_pro_v5_prefs.json"

RAW_SR = 8000
NPERSEG = 64
NOVERLAP = 48
HOP = NPERSEG - NOVERLAP              # 16 mẫu
FINE_SR = RAW_SR // HOP               # 500 Hz (độ mịn 2ms = 1/8 frame ở 60fps)
COARSE_DECIM = 10
COARSE_SR = FINE_SR // COARSE_DECIM   # 50 Hz (tầng quét thô toàn cục siêu tốc)
PPRO_TICKS_PER_SEC = 254016000000

VIDEO_EXTS = {".mp4", ".mov", ".mxf", ".mkv", ".avi", ".mts", ".m2ts"}
AUDIO_EXTS = {".wav", ".mp3", ".m4a", ".aac", ".flac", ".aif", ".aiff"}
MEDIA_EXTS = VIDEO_EXTS | AUDIO_EXTS

FP_CACHE_DIRNAME = ".audiosync_cache_v5"
IGNORE_DIRS = {FP_CACHE_DIRNAME, "_DriftFixed_Audio", ".git", "__pycache__", "build", "dist"}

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
# 2. BỘ ƯỚC TÍNH THỜI GIAN SYNC & ĐẾM NGƯỢC ETA THEO THỜI GIAN THỰC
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

def cache_key_for_file(path: Path, st_stat=None) -> str:
    st = st_stat or path.stat()
    sig = f"v5|{path.resolve()}|{st.st_size}|{st.st_mtime_ns}"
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

    # Mô hình thời gian thực nghiệm trên Windows SSD/NVMe đa luồng (hiệu chỉnh tự động bằng speed_factor):
    # - File có sẵn Cache: ~0.004s / file
    # - File WAV đọc trực tiếp bằng NumPy: ~320 MB/s + 0.015s STFT/file
    # - File Video giải mã Single-Pass FFmpeg (-vn): ~55 MB/s trên mỗi nhân * hệ số song song + 0.07s khởi tạo tiến trình/worker
    eff_parallel = max(1.5, workers * 0.62)
    t_cache = cached_files * 0.004
    t_wav = (wav_mb / 320.0) + (uncached_audio_count * 0.018 / eff_parallel)
    t_vid_spawn = ((uncached_video_count + uncached_audio_count) * 0.085) / eff_parallel
    t_vid_decode = (video_mb / (68.0 * eff_parallel))

    decode_sec = (t_cache + t_wav + t_vid_spawn + t_vid_decode) * max(0.35, min(3.0, speed_factor))

    # Giai đoạn 2: Khớp phổ Coarse-to-Fine 50Hz -> 500Hz GCC-PHAT (~18ms / cặp kiểm tra) + xuất XML
    n_tracks = max(1, len(tracks_files))
    est_pairs = total_files * min(5, max(1, n_tracks - 1))
    match_sec = 0.12 + (est_pairs * 0.018)
    xml_sec = 0.08 + total_files * 0.002

    total_est = max(0.25, decode_sec + match_sec + xml_sec)
    total_mb = wav_mb + video_mb
    return {
        "estimated_sec": round(total_est, 2),
        "estimated_label": format_eta_vn(total_est),
        "decode_sec": round(decode_sec, 2),
        "match_sec": round(match_sec + xml_sec, 2),
        "cached_files": cached_files,
        "total_files": total_files,
        "uncached_mb": round(total_mb, 1),
        "cpu_threads": workers,
    }

# ==============================================================================
# 3. GIẢI MÃ SINGLE-PASS (GỘP FFPROBE + FFMPEG) & VÂN TAY PHỔ KÉP 50Hz/500Hz
# ==============================================================================
def strip_vn_accents(text: str) -> str:
    text = text.replace("đ", "d").replace("Đ", "D")
    nfkd = unicodedata.normalize("NFKD", text)
    return "".join(ch for ch in nfkd if not unicodedata.combining(ch))

def auto_discover_tracks(root_dir: Path) -> dict:
    subdirs = sorted([d for d in root_dir.iterdir() if d.is_dir() and d.name not in IGNORE_DIRS and not d.name.startswith(".")])
    tracks = {}
    for d in subdirs:
        files = sorted(
            [f for f in d.rglob("*") if f.is_file() and f.suffix.lower() in MEDIA_EXTS and FP_CACHE_DIRNAME not in f.parts],
            key=lambda x: x.stat().st_mtime
        )
        if files:
            tracks[d.name] = files
    if tracks:
        return tracks

    flat_files = sorted(
        [f for f in root_dir.iterdir() if f.is_file() and f.suffix.lower() in MEDIA_EXTS],
        key=lambda x: x.stat().st_mtime
    )
    for fp in flat_files:
        is_aud = fp.suffix.lower() in AUDIO_EXTS
        m = re.match(r"^([A-Za-z]+)", fp.stem)
        prefix = m.group(1).upper() if m else ("AUDIO" if is_aud else "CAM")
        group_name = f"Audio_{prefix}" if is_aud else f"Cam_{prefix}"
        tracks.setdefault(group_name, []).append(fp)
    return tracks

def classify_device_folder(folder_name: str, has_video_files: bool) -> tuple:
    clean_ascii = strip_vn_accents(folder_name).lower()
    slug = re.sub(r"[^a-z0-9]+", "_", clean_ascii).strip("_")
    tokens = set(slug.split("_")) if slug else set()

    if not has_video_files:
        mixer_tokens = {"mixer", "mix", "soundboard", "board", "console", "line", "lineout", "pa", "foh", "banmix", "zoom"}
        mixer_phrases = ("ban_mix", "line_out", "line_in", "master_audio", "main_audio", "am_thanh_ban")
        if (tokens & mixer_tokens) or any(p in slug for p in mixer_phrases):
            return "MIXER", "clean"

        lav_tokens = {
            "lav", "lavalier", "caiao", "dji", "rode", "hollyland", "lark",
            "saramonic", "sennheiser", "wireless", "tx", "tx1", "tx2", "rx",
            "mc", "host", "speaker", "lapel", "bodypack", "interview"
        }
        lav_phrases = ("cai_ao", "khong_day", "chu_re", "co_dau", "phat_bieu", "mic_1", "mic_2", "mic_3", "mic_4")
        ambient_hint = {"boom", "ambient", "ambience", "room", "crowd", "shotgun"}
        if (tokens & lav_tokens) or any(p in slug for p in lav_phrases) or ("mic" in tokens and not (tokens & ambient_hint)):
            return "LAV", "clean"
        return "AMBIENT_REC", "clean"

    if tokens & {"drone", "flycam", "mavic", "air3", "mini3", "mini4", "fpv", "inspire"}:
        return "DRONE", "strip"

    cam_audio_state = "clean" if ((tokens & {"clean", "xlr", "nomute", "giutieng"}) or "giu_tieng" in slug) else "mute"
    main_cam_tokens = {"cama", "cam1", "maya", "may1", "main", "primary", "wide", "chinh", "toan", "center"}
    main_cam_phrases = ("cam_a", "cam_01", "cam_1", "may_a", "may_01", "may_1", "may_chinh", "goc_toan")
    sub_explicit = (
        bool(tokens & {"camb", "camc", "camd", "cam2", "cam3", "cam4", "mayb", "mayc", "may2", "may3", "phu", "gimbal", "ronin", "close", "can"})
        or any(p in slug for p in ("cam_b", "cam_c", "cam_2", "cam_3", "may_b", "may_2", "may_phu", "goc_can"))
    )
    if not sub_explicit and ((tokens & main_cam_tokens) or any(p in slug for p in main_cam_phrases)):
        return "CAM_MAIN", cam_audio_state
    return "CAM_SUB", cam_audio_state

def make_waveform_thumb(rms_env, in_sec: float = 0.0, out_sec: float = None, n_bins: int = 96) -> list:
    if rms_env is None or len(rms_env) == 0:
        return []
    s_idx = max(0, int(round(in_sec * FINE_SR)))
    e_idx = len(rms_env) if out_sec is None else min(len(rms_env), max(s_idx + 1, int(round(out_sec * FINE_SR))))
    sub = rms_env[s_idx:e_idx]
    if len(sub) == 0:
        return []
    if len(sub) <= n_bins:
        vals = sub.astype(np.float32)
    else:
        edges = np.linspace(0, len(sub), n_bins + 1, dtype=np.int64)
        vals = np.array([float(np.max(sub[edges[i]:max(edges[i] + 1, edges[i + 1])])) for i in range(n_bins)], dtype=np.float32)
    p98 = float(np.percentile(vals, 98)) if len(vals) > 0 else 1.0
    if p98 <= 1e-6:
        return [0.08] * len(vals)
    return [round(float(x), 3) for x in np.clip(vals / p98, 0.08, 1.0)]

def _try_fast_native_wav_read(path: Path):
    if path.suffix.lower() != ".wav":
        return None, None
    try:
        st = path.stat()
        with wave.open(str(path), "rb") as wf:
            if wf.getcomptype() != "NONE":
                return None, None
            n_ch = max(1, wf.getnchannels())
            sr = wf.getframerate()
            sw = wf.getsampwidth()
            n_frames = wf.getnframes()
            if sr <= 0 or n_frames <= 0 or sw not in (2, 3, 4):
                return None, None

            meta = {
                "path": path, "mtime": st.st_mtime, "size_bytes": st.st_size,
                "duration": n_frames / float(sr), "has_video": False, "has_audio": True,
                "width": 1920, "height": 1080, "fps": 0.0, "channels": n_ch, "sample_rate": sr,
            }
            raw_bytes = wf.readframes(n_frames)
            if sw == 2:
                pcm = np.frombuffer(raw_bytes, dtype="<i2").astype(np.float32) / 32768.0
            elif sw == 4:
                pcm = np.frombuffer(raw_bytes, dtype="<i4").astype(np.float32) / 2147483648.0
            else:
                u8 = np.frombuffer(raw_bytes, dtype=np.uint8).reshape(-1, 3)
                i32 = u8[:, 0].astype(np.int32) | (u8[:, 1].astype(np.int32) << 8) | (u8[:, 2].astype(np.int32) << 16)
                i32 = np.where(i32 & 0x800000, i32 - 0x1000000, i32)
                pcm = i32.astype(np.float32) / 8388608.0

            if n_ch > 1:
                valid_len = (len(pcm) // n_ch) * n_ch
                mono = np.mean(pcm[:valid_len].reshape(-1, n_ch), axis=1)
            else:
                mono = pcm

            if sr == RAW_SR:
                samples_8k = mono
            elif sr % RAW_SR == 0:
                step = sr // RAW_SR
                trim = (len(mono) // step) * step
                samples_8k = np.mean(mono[:trim].reshape(-1, step), axis=1).astype(np.float32)
            else:
                target_len = int(round(len(mono) * (RAW_SR / float(sr))))
                if target_len < RAW_SR:
                    return meta, None
                samples_8k = np.interp(
                    np.linspace(0.0, 1.0, target_len, endpoint=False),
                    np.linspace(0.0, 1.0, len(mono), endpoint=False),
                    mono
                ).astype(np.float32)
            return meta, samples_8k
    except Exception:
        return None, None

def _parse_ffmpeg_stderr_metadata(stderr_text: str, path: Path, st_stat) -> dict:
    is_audio_ext = path.suffix.lower() in AUDIO_EXTS
    info = {
        "path": path, "mtime": st_stat.st_mtime, "size_bytes": st_stat.st_size,
        "duration": 0.0, "has_video": False, "has_audio": False,
        "width": 1920, "height": 1080, "fps": 0.0, "channels": 2, "sample_rate": 48000,
    }
    if not stderr_text:
        return info

    # Chỉ đọc phần Input #0 (trước phần Output #0) để không nhầm với luồng mono 8000Hz xuất ra
    inp_section = stderr_text.split("Output #0", 1)[0]

    m_dur = re.search(r"Duration:\s*(\d+):(\d+):(\d+(?:\.\d+)?)", inp_section)
    if m_dur:
        info["duration"] = int(m_dur.group(1)) * 3600.0 + int(m_dur.group(2)) * 60.0 + float(m_dur.group(3))

    for line in inp_section.splitlines():
        if "Stream #" not in line:
            continue
        if "Video:" in line and not is_audio_ext and not info["has_video"]:
            # Bỏ qua ảnh thumbnail đính kèm (mjpeg attached pic) trong file MP3/M4A
            if "attached pic" in line.lower():
                continue
            info["has_video"] = True
            m_res = re.search(r"\b([1-9]\d{2,4})x([1-9]\d{2,4})\b", line)
            if m_res:
                info["width"] = int(m_res.group(1))
                info["height"] = int(m_res.group(2))
            m_fps = re.search(r"(\d+(?:\.\d+)?)\s*fps", line) or re.search(r"(\d+(?:\.\d+)?)\s*tbr", line)
            if m_fps:
                info["fps"] = float(m_fps.group(1))
        elif "Audio:" in line and not info["has_audio"]:
            info["has_audio"] = True
            m_sr = re.search(r"(\d{4,6})\s*Hz", line)
            if m_sr:
                info["sample_rate"] = int(m_sr.group(1))
            low = line.lower()
            if "mono" in low or "1 channels" in low:
                info["channels"] = 1
            elif "stereo" in low or "2 channels" in low:
                info["channels"] = 2
            else:
                m_ch = re.search(r"(\d+)\s*channels", low)
                if m_ch:
                    info["channels"] = max(1, int(m_ch.group(1)))
    return info

def probe_media_fallback(path: Path, st_stat) -> dict:
    info = {
        "path": path, "mtime": st_stat.st_mtime, "size_bytes": st_stat.st_size,
        "duration": 0.0, "has_video": False, "has_audio": False,
        "width": 1920, "height": 1080, "fps": 0.0, "channels": 2, "sample_rate": 48000,
    }
    cmd = [
        FFPROBE_BIN, "-v", "error",
        "-show_entries", "format=duration:stream=codec_type,width,height,r_frame_rate,channels,sample_rate,duration",
        "-of", "json", str(path)
    ]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf-8", errors="replace", creationflags=WIN_NO_WINDOW)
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

def compute_dual_res_fingerprint(samples: np.ndarray):
    if samples is None or len(samples) < RAW_SR:
        return None, None, None

    _, _, zxx = stft(samples, fs=RAW_SR, nperseg=NPERSEG, noverlap=NOVERLAP, boundary="zeros", padded=True)
    mag = np.abs(zxx)
    if mag.shape[1] < FINE_SR:
        return None, None, None

    bands = np.vstack([
        np.mean(mag[2:6, :], axis=0),    # 250 - 750 Hz (Âm giọng trầm)
        np.mean(mag[6:17, :], axis=0),   # 750 - 2125 Hz (Formant lời thoại)
        np.mean(mag[17:31, :], axis=0),  # 2125 - 3875 Hz (Phụ âm bật & vỗ tay)
    ])

    p90 = np.percentile(bands, 90, axis=1, keepdims=True)
    scale = np.maximum(p90, np.max(bands, axis=1, keepdims=True) * 0.05) + 1e-7
    log_b = np.log1p((bands / scale) * 8.0)

    win_04s = max(5, int(0.4 * FINE_SR))
    mod_zm = log_b - uniform_filter1d(log_b, size=win_04s, axis=1)

    sm = uniform_filter1d(log_b, size=4, axis=1)
    attack = np.pad(np.maximum(0.0, sm[:, 2:] - sm[:, :-2]), ((0, 0), (1, 1)), mode="edge")
    att_zm = attack - uniform_filter1d(attack, size=win_04s, axis=1)

    mod_std = np.std(mod_zm, axis=1, keepdims=True) + 1e-7
    att_std = np.std(att_zm, axis=1, keepdims=True) + 1e-7

    fine_fp = (0.60 * (mod_zm / mod_std) + 0.90 * (att_zm / att_std)).astype(np.float32)

    n_coarse = fine_fp.shape[1] // COARSE_DECIM
    if n_coarse < COARSE_SR:
        return None, None, None
    coarse_fp = np.mean(fine_fp[:, :n_coarse * COARSE_DECIM].reshape(3, n_coarse, COARSE_DECIM), axis=2).astype(np.float32)
    broad_rms = np.mean(log_b, axis=0).astype(np.float32)
    return fine_fp, coarse_fp, broad_rms

def decode_and_fingerprint_single_pass(path: Path, cache_root: Path):
    st_stat = path.stat()
    c_key = cache_key_for_file(path, st_stat)
    cache_file = cache_root / f"{c_key}.npz"

    if cache_file.is_file():
        try:
            with np.load(str(cache_file), allow_pickle=False) as npz:
                meta = json.loads(str(npz["meta_json"]))
                meta["path"] = path
                meta["size_bytes"] = st_stat.st_size
                has_fp = bool(npz["has_fp"])
                if has_fp:
                    fine_fp = npz["fine_fp"].astype(np.float32)
                    coarse_fp = npz["coarse_fp"].astype(np.float32)
                    rms = npz["rms"].astype(np.float32)
                else:
                    fine_fp, coarse_fp, rms = None, None, None
                return meta, fine_fp, coarse_fp, rms, True
        except Exception:
            pass

    wav_meta, wav_pcm = _try_fast_native_wav_read(path)
    if wav_meta is not None:
        fine_fp, coarse_fp, rms = compute_dual_res_fingerprint(wav_pcm)
        meta = wav_meta
    else:
        # Single-Pass FFmpeg: lấy header thông số ở stderr + giải mã luồng âm thanh 8kHz ra stdout cùng lúc!
        cmd = [
            FFMPEG_BIN, "-hide_banner", "-nostats", "-nostdin", "-threads", "1",
            "-i", str(path),
            "-vn", "-ac", "1", "-ar", str(RAW_SR),
            "-af", "highpass=f=180,lowpass=f=3850",
            "-f", "f32le", "pipe:1"
        ]
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=WIN_NO_WINDOW)
        stderr_txt = proc.stderr.decode("utf-8", errors="replace")
        meta = _parse_ffmpeg_stderr_metadata(stderr_txt, path, st_stat)

        if meta["duration"] <= 0.0 or (meta["has_video"] and meta["fps"] <= 0.0):
            meta = probe_media_fallback(path, st_stat)

        if proc.returncode == 0 and proc.stdout:
            samples = np.frombuffer(proc.stdout, dtype=np.float32)
            fine_fp, coarse_fp, rms = compute_dual_res_fingerprint(samples)
        else:
            fine_fp, coarse_fp, rms = None, None, None

    try:
        cache_root.mkdir(parents=True, exist_ok=True)
        meta_ser = {k: v for k, v in meta.items() if k != "path"}
        if fine_fp is not None and coarse_fp is not None:
            np.savez_compressed(
                str(cache_file),
                meta_json=json.dumps(meta_ser),
                has_fp=True,
                fine_fp=fine_fp.astype(np.float16),
                coarse_fp=coarse_fp.astype(np.float16),
                rms=rms.astype(np.float16),
            )
        else:
            np.savez_compressed(str(cache_file), meta_json=json.dumps(meta_ser), has_fp=False)
    except Exception:
        pass

    return meta, fine_fp, coarse_fp, rms, False

# ==============================================================================
# 4. ĐỘNG CƠ KHỚP PHỔ 2 TẦNG COARSE-TO-FINE + GCC-PHAT & CHRONOLOGY GRAPH SYNC
# ==============================================================================
class CoarseToFineGccPhatMatcher:
    def __init__(self, ref_fine: np.ndarray, ref_coarse: np.ndarray, max_qry_coarse_len: int):
        self.ref_fine = ref_fine
        self.ref_coarse = ref_coarse
        self.nf = ref_fine.shape[1]
        self.nc = ref_coarse.shape[1]

        self.fft_len_c = next_fast_len(self.nc + max(1, max_qry_coarse_len) - 1)
        self.ref_rfft_c = rfft(ref_coarse, n=self.fft_len_c, axis=1)
        self.ref_csum_c = np.concatenate(([0.0], np.cumsum(np.sum(ref_coarse.astype(np.float64) ** 2, axis=0))))
        self.mean_pwr_c = self.ref_csum_c[-1] / max(1, self.nc)
        self.ref_csum_f = np.concatenate(([0.0], np.cumsum(np.sum(ref_fine.astype(np.float64) ** 2, axis=0))))

    @staticmethod
    def _pick_best_15s_window(qry_fine: np.ndarray, qry_rms: np.ndarray):
        lf = qry_fine.shape[1]
        max_win = int(15.0 * FINE_SR)
        if lf <= max_win:
            return 0, lf
        if qry_rms is not None and len(qry_rms) == lf:
            cs = np.concatenate(([0.0], np.cumsum(qry_rms.astype(np.float64))))
        else:
            cs = np.concatenate(([0.0], np.cumsum(np.sum(np.abs(qry_fine), axis=0, dtype=np.float64))))
        win_sums = cs[max_win:] - cs[:-max_win]
        best_s = int(np.argmax(win_sums))
        return best_s, best_s + max_win

    def match(self, qry_fine: np.ndarray, qry_coarse: np.ndarray, qry_rms: np.ndarray = None,
              z_threshold: float = 7.5, expected_offset_sec: float = None,
              chrono_tolerance_sec: float = 1200.0):
        lc, lf = qry_coarse.shape[1], qry_fine.shape[1]
        nc, nf = self.nc, self.nf
        if nc < COARSE_SR or lc < COARSE_SR:
            return None, 0.0, 0.0

        # --- TẦNG 1: QUÉT THÔ TOÀN CỤC 50 Hz ---
        full_c = nc + lc - 1
        if full_c <= self.fft_len_c:
            corr_c = irfft(np.sum(self.ref_rfft_c * rfft(qry_coarse[:, ::-1], n=self.fft_len_c, axis=1), axis=0), n=self.fft_len_c)[:full_c]
        else:
            fl = next_fast_len(full_c)
            corr_c = irfft(np.sum(rfft(self.ref_coarse, n=fl, axis=1) * rfft(qry_coarse[:, ::-1], n=fl, axis=1), axis=0), n=fl)[:full_c]

        offsets_c = np.arange(full_c) - (lc - 1)
        ms_c, me_c = np.maximum(0, offsets_c), np.minimum(nc, offsets_c + lc)
        cs_c, ce_c = np.maximum(0, -offsets_c), np.minimum(lc, nc - offsets_c)
        ov_c = me_c - ms_c

        shorter_c = min(nc, lc)
        min_ov_c = max(int(1.2 * COARSE_SR), min(int(4.0 * COARSE_SR), shorter_c // 2))
        q_csum_c = np.concatenate(([0.0], np.cumsum(np.sum(qry_coarse.astype(np.float64) ** 2, axis=0))))
        m_en_c = self.ref_csum_c[me_c] - self.ref_csum_c[ms_c]
        c_en_c = q_csum_c[ce_c] - q_csum_c[cs_c]
        mean_qc_pwr = q_csum_c[-1] / max(1, lc)

        valid_c = (ov_c >= min_ov_c) & (m_en_c >= 0.03 * self.mean_pwr_c * ov_c) & (c_en_c >= 0.03 * mean_qc_pwr * ov_c)
        if not np.any(valid_c):
            return None, 0.0, 0.0

        raw_ncc_c = np.clip(corr_c / np.sqrt(np.maximum(1e-12, m_en_c * c_en_c)), -1.0, 1.0)
        ov_w_c = np.sqrt(np.minimum(1.0, ov_c / max(1.0, float(min(shorter_c, int(15.0 * COARSE_SR))))))
        weighted_c = np.where(valid_c, raw_ncc_c * ov_w_c, -2.0)

        v_scores_c = weighted_c[valid_c]
        mean_vc, std_vc = float(np.mean(v_scores_c)), float(np.std(v_scores_c)) + 1e-9

        work_c = weighted_c.copy()
        guard_c = max(2, int(0.8 * COARSE_SR))
        candidates = []
        for _ in range(3):
            idx = int(np.argmax(work_c))
            val = float(work_c[idx])
            if val <= -1.5:
                break
            candidates.append((float(offsets_c[idx]) / COARSE_SR, (val - mean_vc) / std_vc, float(raw_ncc_c[idx]), val))
            work_c[max(0, idx - guard_c):min(len(work_c), idx + guard_c + 1)] = -2.0

        if not candidates:
            return None, 0.0, 0.0

        second_coarse_val = candidates[1][3] if len(candidates) > 1 else 0.0

        # --- TẦNG 2: TINH CHỈNH 500 Hz TRÊN CỬA SỔ 15s + PARTIAL GCC-PHAT O(1) ---
        q_s, q_e = self._pick_best_15s_window(qry_fine, qry_rms)
        q_win = qry_fine[:, q_s:q_e]
        lw = q_e - q_s
        q_win_energy = float(np.sum(q_win.astype(np.float64) ** 2))
        radius_f = int(0.12 * FINE_SR)  # Bán kính tinh chỉnh ±120ms quanh đỉnh thô 50Hz

        best_res = None
        for off_approx, z_c, raw_c_val, w_c_val in candidates:
            center_lag = int(round(off_approx * FINE_SR))
            lag_min, lag_max = center_lag - radius_f, center_lag + radius_f

            r_s = max(0, lag_min + q_s)
            r_e = min(nf, lag_max + q_e)
            if r_e - r_s < int(0.8 * FINE_SR) or q_win_energy < 1e-9:
                continue

            r_sub = self.ref_fine[:, r_s:r_e]
            sub_full = (r_e - r_s) + lw - 1
            f_len = next_fast_len(sub_full)

            R_F = rfft(r_sub, n=f_len, axis=1)
            Q_F = rfft(q_win[:, ::-1], n=f_len, axis=1)
            cross_spec = np.sum(R_F * Q_F, axis=0)

            corr_f = irfft(cross_spec, n=f_len)[:sub_full]
            # Partial GCC-PHAT (beta=0.35) làm sắc đỉnh tương quan mà không bị lệch tâm vang
            phat_w = np.power(np.abs(cross_spec) + 1e-6, 0.35)
            phat_f = irfft(cross_spec / phat_w, n=f_len)[:sub_full]

            # Ánh xạ chỉ số cục bộ k về độ lệch toàn cục: global_lag = r_s - q_s + k - (lw - 1)
            k_min = max(0, lag_min - (r_s - q_s) + (lw - 1))
            k_max = min(sub_full - 1, lag_max - (r_s - q_s) + (lw - 1))
            if k_max < k_min:
                continue

            ks = np.arange(k_min, k_max + 1)
            g_lags = (r_s - q_s) + ks - (lw - 1)

            ms_w = np.maximum(0, g_lags + q_s)
            me_w = np.minimum(nf, g_lags + q_e)
            valid_f = (me_w - ms_w) >= max(int(0.8 * FINE_SR), lw // 2)
            if not np.any(valid_f):
                continue

            m_en_f = self.ref_csum_f[me_w] - self.ref_csum_f[ms_w]
            denom_f = np.sqrt(np.maximum(1e-12, m_en_f * q_win_energy))
            local_ncc = np.where(valid_f, np.clip(corr_f[ks] / denom_f, -1.0, 1.0), -2.0)

            loc_i = int(np.argmax(local_ncc))
            fine_ncc_val = float(local_ncc[loc_i])

            # Tinh chỉnh dưới mẫu trên đường cong GCC-PHAT ngay sát đỉnh NCC (±3 mẫu = ±6ms)
            phat_slice = phat_f[ks]
            p_lo, p_hi = max(0, loc_i - 3), min(len(phat_slice) - 1, loc_i + 3)
            p_i = p_lo + int(np.argmax(phat_slice[p_lo:p_hi + 1]))

            frac = 0.0
            if 0 < p_i < len(phat_slice) - 1:
                y0, y1, y2 = float(phat_slice[p_i - 1]), float(phat_slice[p_i]), float(phat_slice[p_i + 1])
                d = y0 - 2.0 * y1 + y2
                if abs(d) > 1e-12:
                    frac = float(np.clip(0.5 * (y0 - y2) / d, -1.0, 1.0))

            exact_off_sec = (float(g_lags[p_i]) + frac) / FINE_SR

            # Chronology Logic (học từ Syncaila 3.x): Điểm Z rất cao khớp tự do; điểm Z trung bình ưu tiên đúng trật tự giờ quay
            chrono_mult = 1.0
            if expected_offset_sec is not None:
                if abs(exact_off_sec - expected_offset_sec) <= chrono_tolerance_sec:
                    chrono_mult = 1.06
                elif z_c < 11.5:
                    chrono_mult = 0.82

            eff_z = z_c * chrono_mult
            if best_res is None or eff_z > best_res["z_score"]:
                best_res = {
                    "offset_sec": exact_off_sec,
                    "z_score": eff_z,
                    "ncc": max(fine_ncc_val, raw_c_val),
                    "coarse_w": w_c_val,
                }

        if best_res is None:
            return None, 0.0, 0.0

        peak_ratio = best_res["coarse_w"] / max(1e-6, second_coarse_val) if second_coarse_val > 0 else 9.9
        is_synced = (
            (best_res["z_score"] >= z_threshold)
            and (best_res["ncc"] >= 0.11)
            and (peak_ratio >= 1.20 or best_res["z_score"] >= 12.5)
        )
        return (best_res["offset_sec"] if is_synced else None), best_res["z_score"], best_res["ncc"]

def solve_chronology_graph_sync(clips: list, z_threshold: float, progress_cb=None) -> int:
    audio_indices = [i for i, c in enumerate(clips) if c["fine_fp"] is not None and c["coarse_fp"] is not None]
    if not audio_indices:
        for c in clips:
            c["synced"] = False
        return 0

    # Tính thời điểm bắt đầu ghi file ước lượng: start_ts = mtime - duration
    for c in clips:
        c["rec_start_ts"] = c["meta"]["mtime"] - c["meta"]["duration"]

    sorted_by_len = sorted(
        audio_indices,
        key=lambda i: (0 if not clips[i]["meta"]["has_video"] else 1, -clips[i]["coarse_fp"].shape[1])
    )
    parent_dsu = {i: i for i in audio_indices}
    deg = {i: 0 for i in audio_indices}

    def find_root(x):
        while parent_dsu[x] != x:
            parent_dsu[x] = parent_dsu[parent_dsu[x]]
            x = parent_dsu[x]
        return x

    def unite(a, b):
        ra, rb = find_root(a), find_root(b)
        if ra != rb:
            parent_dsu[rb] = ra

    edges = []
    anchors_used = 0
    pair_evals = 0
    n_unique_tracks = len(set(clips[i]["track"] for i in audio_indices))
    max_anchors = min(22, max(6, n_unique_tracks * 4))
    track_clock_diff = {}  # (track_u, track_v) -> expected (rec_start_v - rec_start_u) bias

    for pos_u, u in enumerate(sorted_by_len):
        if anchors_used >= max_anchors or len({find_root(i) for i in audio_indices}) <= 1:
            break
        if deg[u] > 0 and clips[u]["meta"]["duration"] < 75.0:
            continue

        candidates_v = [
            v for v in sorted_by_len[pos_u + 1:]
            if clips[v]["track"] != clips[u]["track"] and find_root(v) != find_root(u)
        ]
        if not candidates_v:
            continue

        anchors_used += 1
        if progress_cb:
            progress_cb(anchors_used / float(max_anchors), clips[u]["path"].name)

        max_qc = max(clips[v]["coarse_fp"].shape[1] for v in candidates_v)
        matcher = CoarseToFineGccPhatMatcher(clips[u]["fine_fp"], clips[u]["coarse_fp"], max_qc)

        for v in candidates_v:
            if find_root(v) == find_root(u):
                continue

            pair_key = (clips[u]["track"], clips[v]["track"])
            raw_ts_diff = clips[v]["rec_start_ts"] - clips[u]["rec_start_ts"]
            expected_off = (raw_ts_diff + track_clock_diff[pair_key]) if pair_key in track_clock_diff else None

            # Nếu hai file bấm máy cách nhau > 3.5 tiếng và chưa có thông tin lệch đồng hồ máy, nâng nhẹ ngưỡng Z chống khớp nhầm cảnh
            eff_z = max(z_threshold, 11.0) if (expected_off is None and abs(raw_ts_diff) > 12600) else z_threshold

            pair_evals += 1
            off_sec, z_sc, ncc_val = matcher.match(
                clips[v]["fine_fp"], clips[v]["coarse_fp"], clips[v]["rms"],
                z_threshold=eff_z, expected_offset_sec=expected_off
            )
            if off_sec is not None:
                edges.append((z_sc, u, v, off_sec))
                deg[u] += 1
                deg[v] += 1
                if z_sc >= 10.5:
                    track_clock_diff[pair_key] = off_sec - raw_ts_diff
                    track_clock_diff[(clips[v]["track"], clips[u]["track"])] = -(off_sec - raw_ts_diff)
                    unite(u, v)

    # Giải Cây khung cực đại Kruskal + BFS
    edges.sort(key=lambda e: -e[0])
    dsu_mst = {i: i for i in audio_indices}

    def mst_find(x):
        while dsu_mst[x] != x:
            dsu_mst[x] = dsu_mst[dsu_mst[x]]
            x = dsu_mst[x]
        return x

    adj = {i: [] for i in audio_indices}
    for z_sc, u, v, off_uv in edges:
        ru, rv = mst_find(u), mst_find(v)
        if ru != rv:
            dsu_mst[rv] = ru
            adj[u].append((v, +off_uv, z_sc))
            adj[v].append((u, -off_uv, z_sc))

    visited = set()
    components = []
    primary_track = clips[sorted_by_len[0]]["track"]

    for start_node in sorted_by_len:
        if start_node in visited:
            continue
        comp = []
        q = deque([start_node])
        visited.add(start_node)
        clips[start_node]["rel_offset"] = 0.0
        clips[start_node]["z_score"] = 99.9
        clips[start_node]["is_master"] = True

        while q:
            curr = q.popleft()
            comp.append(curr)
            for nxt, d_off, edge_z in adj[curr]:
                if nxt not in visited:
                    visited.add(nxt)
                    clips[nxt]["rel_offset"] = clips[curr]["rel_offset"] + d_off
                    clips[nxt]["z_score"] = edge_z
                    clips[nxt]["is_master"] = False
                    q.append(nxt)
        components.append(comp)

    synced_comps = [comp for comp in components if len(comp) >= 2 or clips[comp[0]]["track"] == primary_track]
    synced_comps.sort(key=lambda comp: min(clips[i]["rec_start_ts"] for i in comp))

    scene_cursor = 0.0
    synced_set = set()
    for scene_idx, comp in enumerate(synced_comps, start=1):
        min_rel = min(clips[i]["rel_offset"] for i in comp)
        max_end = 0.0
        for i in comp:
            c = clips[i]
            c["synced"] = True
            c["sync_method"] = "audio"
            c["scene"] = scene_idx
            c["timeline_sec"] = scene_cursor + (c["rel_offset"] - min_rel)
            max_end = max(max_end, c["timeline_sec"] + c["meta"]["duration"])
            synced_set.add(i)
        scene_cursor = max_end + 2.5

    for idx, c in enumerate(clips):
        if idx not in synced_set:
            c["synced"] = False
            c["sync_method"] = "unsynced"
            c["timeline_sec"] = 0.0

    return pair_evals

def place_unsynced_chronologically(clips: list) -> int:
    synced_clips = [c for c in clips if c.get("synced")]
    if not synced_clips:
        return 0

    bias_by_track = {}
    all_biases = []
    for c in synced_clips:
        b = c["timeline_sec"] - c["rec_start_ts"]
        bias_by_track.setdefault(c["track"], []).append(b)
        all_biases.append(b)

    global_med_bias = float(np.median(all_biases))
    track_med_bias = {t: float(np.median(vals)) for t, vals in bias_by_track.items()}
    max_tl = max(c["timeline_sec"] + c["meta"]["duration"] for c in synced_clips)

    placed = 0
    for c in clips:
        if c.get("synced"):
            continue
        bias = track_med_bias.get(c["track"], global_med_bias)
        est_tl_sec = c["rec_start_ts"] + bias
        # Chỉ đặt vào bên trong timeline nếu thời điểm bấm máy rơi hợp lý trong phạm vi buổi quay (±10 phút)
        if -120.0 <= est_tl_sec <= max_tl + 600.0:
            c["synced"] = True
            c["sync_method"] = "chrono_time"
            c["timeline_sec"] = max(0.0, est_tl_sec)
            c["z_score"] = 0.0
            c["is_master"] = False
            placed += 1
    return placed

def compact_timeline_empty_gaps(all_track_lanes: list, max_gap_frames: int) -> int:
    intervals = []
    for lane in all_track_lanes:
        for c in lane:
            if not c.get("is_unsynced"):
                intervals.append((c["start_frame"], c["end_frame"]))
    if not intervals:
        return 0

    intervals.sort()
    merged_spans = [list(intervals[0])]
    for s, e in intervals[1:]:
        if s <= merged_spans[-1][1]:
            merged_spans[-1][1] = max(merged_spans[-1][1], e)
        else:
            merged_spans.append([s, e])

    # Xây bảng dịch chuyển tích lũy cho mỗi cụm cảnh
    shifts = []  # (orig_start, cumulative_left_shift)
    cum_shift = 0
    gaps_closed = 0

    if merged_spans[0][0] > max_gap_frames:
        cum_shift += merged_spans[0][0]
        gaps_closed += 1
    shifts.append((merged_spans[0][0], cum_shift))

    for idx in range(1, len(merged_spans)):
        gap = merged_spans[idx][0] - merged_spans[idx - 1][1]
        if gap > max_gap_frames:
            cum_shift += (gap - max_gap_frames)
            gaps_closed += 1
        shifts.append((merged_spans[idx][0], cum_shift))

    if cum_shift == 0:
        return 0

    for lane in all_track_lanes:
        for c in lane:
            st = c["start_frame"]
            active_shift = 0
            for orig_s, sh in shifts:
                if st >= orig_s:
                    active_shift = sh
                else:
                    break
            dur = c["end_frame"] - c["start_frame"]
            c["start_frame"] = max(0, st - active_shift)
            c["end_frame"] = c["start_frame"] + dur

    return gaps_closed

# ==============================================================================
# 5. GỘP "1 MÁY = 1 TRACK" & XUẤT FCP7 XML CHUẨN RESOLVE + PREMIERE PRO
# ==============================================================================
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
        clip_in_f = max(0, int(round(c["in_sec"] * c_exact)))

        if c_key == fps_key:
            clip_seg_f = min(tl_seq_frames, max(1, file_native_frames - clip_in_f))
            tl_seq_frames = clip_seg_f
        else:
            clip_seg_f = min(max(1, int(round((tl_seq_frames / seq_exact_fps) * c_exact))), max(1, file_native_frames - clip_in_f))
            tl_seq_frames = max(1, int(round((clip_seg_f / c_exact) * seq_exact_fps)))

        clip_out_f = clip_in_f + clip_seg_f
        end_seq_f = st_seq_f + tl_seq_frames

        cid = f"clipitem-{clip_counter}"
        clip_counter += 1
        ci_attrs = {"id": cid}
        if is_ppro and ppro_chan_type:
            ci_attrs["premiereChannelType"] = ppro_chan_type

        ci = ET.SubElement(tr_el, "clipitem", **ci_attrs)
        ET.SubElement(ci, "masterclipid").text = master_id
        ET.SubElement(ci, "name").text = meta["path"].name
        ET.SubElement(ci, "enabled").text = "TRUE" if clip_enabled else "FALSE"
        ET.SubElement(ci, "duration").text = str(max(1, file_native_frames))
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
# 6. BACKEND QUẢN LÝ DỰ ÁN, ĐỒNG HỒ ETA THỰC TẾ & TỰ HIỆU CHỈNH TỐC ĐỘ PHẦN CỨNG
# ==============================================================================
class AudioSyncBackend:
    def __init__(self):
        self.lock = threading.Lock()
        self.main_window = None
        self.project_dir = ""
        self.master_folder = AUTO_GRAPH_MASTER
        self.tracks_files = {}
        self.folder_configs = {}
        self.settings = {
            "nle": "both",
            "fps": "Auto",
            "track_layout": "single_track",
            "broll_mode": "chrono_time",     # "chrono_time" (kiểu Syncaila 3) | "tail" (cuối track)
            "remove_gaps": False,            # Thu gọn khoảng trống chết > 10s (kiểu KlikSync)
            "scratch_mode": "mute_and_disable",
            "z_thresh": 7.5,
            "hw_speed_factor": 1.0,          # Tự học tốc độ SSD/CPU sau mỗi lần chạy
        }
        self.pre_estimate = None
        self.is_running = False
        self.progress = 0.0
        self.elapsed_sec = 0.0
        self.eta_sec = 0.0
        self.speed_mb_s = 0.0
        self.status_text = "Sẵn sàng — Chọn thư mục quay để xem ngay Thời gian Sync ước tính"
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

    def update_live_eta(self, pct: float, start_t: float, done_mb: float, total_mb: float, text: str):
        now = time.perf_counter()
        elapsed = max(0.01, now - start_t)
        pct_clamped = max(0.01, min(0.99, float(pct)))
        mb_s = (done_mb / elapsed) if done_mb > 0 else 0.0

        # Kết hợp ước tính ban đầu với tốc độ thực tế đang chạy (Bayesian blend) để ETA không bị giật ở những giây đầu
        init_est = self.pre_estimate["estimated_sec"] if self.pre_estimate else 5.0
        empirical_total = elapsed / pct_clamped
        weight_emp = min(1.0, pct_clamped * 1.6)
        blended_total = weight_emp * empirical_total + (1.0 - weight_emp) * init_est
        rem = max(0.0, blended_total - elapsed)

        with self.lock:
            self.progress = max(0.0, min(1.0, float(pct)))
            self.elapsed_sec = round(elapsed, 1)
            self.eta_sec = round(rem, 1)
            self.speed_mb_s = round(mb_s, 1)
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
            keep_name = self.master_folder if self.master_folder in self.folder_configs else None
            if not keep_name:
                v_ord, _ = self.compute_sorted_orders()
                keep_name = v_ord[0] if v_ord else next(iter(self.folder_configs.keys()))
            for fname, cfg in self.folder_configs.items():
                if cfg["role"] != "DRONE":
                    cfg["audio_state"] = "clean" if fname == keep_name else "mute"

    def refresh_time_estimate(self):
        if not self.project_dir or not self.tracks_files:
            self.pre_estimate = None
            return None
        cache_root = Path(self.project_dir) / FP_CACHE_DIRNAME
        active_tracks = {k: v for k, v in self.tracks_files.items() if k in self.folder_configs and v}
        self.pre_estimate = estimate_project_sync_time(
            active_tracks, cache_root, speed_factor=float(self.settings.get("hw_speed_factor", 1.0))
        )
        return self.pre_estimate

    def serialize_project_state(self) -> dict:
        v_order, a_order = self.compute_sorted_orders()
        v_idx = {n: i + 1 for i, n in enumerate(v_order)}
        a_idx = {n: i + 1 for i, n in enumerate(a_order)}
        scratch_mode = self.settings.get("scratch_mode", "mute_and_disable")
        est = self.refresh_time_estimate()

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
                "is_master": (fname == self.master_folder),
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
            "estimate": est,
            "can_open_export": bool(self.last_export_dir and Path(self.last_export_dir).is_dir()),
        }

    def browse_folder_dialog(self) -> str:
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

        if sys.platform == "win32":
            ps_script = (
                "Add-Type -AssemblyName System.Windows.Forms; "
                "$f = New-Object System.Windows.Forms.FolderBrowserDialog; "
                "$f.Description = 'Chon thu muc buoi quay can Sync am thanh'; "
                "$f.ShowNewFolderButton = $false; "
                "if ($f.ShowDialog() -eq 'OK') { [Console]::Out.Write($f.SelectedPath) }"
            )
            proc = subprocess.run(["powershell", "-NoProfile", "-STA", "-Command", ps_script], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf-8", errors="replace", creationflags=WIN_NO_WINDOW)
            return proc.stdout.strip()
        return ""

    def load_project_path(self, folder_str: str) -> dict:
        p = Path(folder_str.strip().strip('"'))
        if p.is_file():
            p = p.parent
        if not p.is_dir():
            return {"ok": False, "error": f"Không tìm thấy thư mục: {folder_str}"}

        subdirs_here = [d for d in p.iterdir() if d.is_dir() and d.name not in IGNORE_DIRS and not d.name.startswith(".")]
        has_sub_media = any(any(f.is_file() and f.suffix.lower() in MEDIA_EXTS for f in sd.rglob("*")) for sd in subdirs_here)
        if not has_sub_media and p.parent.is_dir():
            parent_siblings = [
                d for d in p.parent.iterdir()
                if d.is_dir() and d.name not in IGNORE_DIRS and not d.name.startswith(".")
                and any(f.is_file() and f.suffix.lower() in MEDIA_EXTS for f in d.iterdir())
            ]
            if len(parent_siblings) >= 2 and p in parent_siblings:
                p = p.parent

        discovered = auto_discover_tracks(p)
        if not discovered:
            return {"ok": False, "error": "Không tìm thấy file Video (.MP4, .MOV, .MXF...) hay Audio (.WAV, .MP3...) nào trong thư mục này."}

        self.project_dir = str(p)
        self.tracks_files = discovered
        self.folder_configs.clear()
        for t_name, files in discovered.items():
            has_vid = any(f.suffix.lower() in VIDEO_EXTS for f in files)
            role, a_state = classify_device_folder(t_name, has_vid)
            self.folder_configs[t_name] = {
                "role": role, "audio_state": a_state,
                "has_video": has_vid, "count": len(files),
            }

        self.master_folder = AUTO_GRAPH_MASTER
        self.apply_no_external_audio_guard()
        self.last_result = None
        st = self.serialize_project_state()
        est = st["estimate"]
        est_txt = est["estimated_label"] if est else "~vài giây"
        with self.lock:
            self.progress = 0.0
            self.status_text = f"Đã nạp '{p.name}' ({st['total_clips']} file) • Ước tính thời gian Sync: {est_txt}"
        self.add_log(f"Đã nạp dự án: {p} ({len(self.folder_configs)} track, {st['total_clips']} file) | Ước tính: {est_txt}")
        return {"ok": True, "state": st}

    def start_sync_job(self, blocking: bool = False) -> dict:
        if self.is_running:
            return {"ok": False, "error": "Đang xử lý đồng bộ, vui lòng đợi..."}
        if not self.project_dir or not Path(self.project_dir).is_dir() or not self.folder_configs:
            return {"ok": False, "need_folder": True, "error": "Chưa chọn thư mục buổi quay."}

        self.refresh_time_estimate()
        self._save_prefs()
        with self.lock:
            self.is_running = True
            self.progress = 0.02
            self.elapsed_sec = 0.0
            self.eta_sec = self.pre_estimate["estimated_sec"] if self.pre_estimate else 3.0
            self.speed_mb_s = 0.0
            self.status_text = "Đang khởi động giải mã Single-Pass & tách phổ 2 tầng..."
            self.log_lines.clear()
            self.last_result = None

        if blocking:
            self._worker_sync()
            return {"ok": self.last_result is not None, "result": self.last_result}

        threading.Thread(target=self._worker_sync, daemon=True).start()
        return {"ok": True}

    def _worker_sync(self):
        t_job_start = time.perf_counter()
        try:
            proj = Path(self.project_dir)
            master_choice = self.master_folder
            nle_mode = self.settings.get("nle", "both")
            single_track_mode = (self.settings.get("track_layout", "single_track") == "single_track")
            broll_mode = self.settings.get("broll_mode", "chrono_time")
            remove_gaps = bool(self.settings.get("remove_gaps", False))
            scratch_mode = self.settings.get("scratch_mode", "mute_and_disable")
            z_th = float(self.settings.get("z_thresh", 7.5))
            fps_choice = self.settings.get("fps", "Auto")

            tracks_files = {k: v for k, v in self.tracks_files.items() if k in self.folder_configs and v}
            all_entries = [(t_name, fp) for t_name, flist in tracks_files.items() for fp in flist]
            total = len(all_entries)
            if total == 0:
                raise RuntimeError("Không có file media hợp lệ để phân tích.")

            total_bytes = sum(fp.stat().st_size for _, fp in all_entries)
            total_mb = total_bytes / (1024.0 * 1024.0)
            cache_root = proj / FP_CACHE_DIRNAME
            est_init = self.pre_estimate["estimated_sec"] if self.pre_estimate else 3.0
            self.add_log(
                f"=== BẮT ĐẦU SYNC v5.0: {proj.name} ({total} file, {total_mb:.1f} MB) | Dự kiến: {format_eta_vn(est_init)} ==="
            )

            clips_list = [None] * total
            done = 0
            done_mb = 0.0
            cache_hits = 0

            def process_one(idx_item):
                idx, (t_name, fp) = idx_item
                m, f_fp, c_fp, rms_e, hit = decode_and_fingerprint_single_pass(fp, cache_root)
                return idx, t_name, fp, m, f_fp, c_fp, rms_e, hit

            workers = min(12, max(2, os.cpu_count() or 4))
            t_decode_start = time.perf_counter()
            with ThreadPoolExecutor(max_workers=workers) as ex:
                futures = [ex.submit(process_one, (i, item)) for i, item in enumerate(all_entries)]
                for fut in as_completed(futures):
                    idx, t_name, fp, m, f_fp, c_fp, rms_e, hit = fut.result()
                    if hit:
                        cache_hits += 1
                    done += 1
                    done_mb += m.get("size_bytes", 0) / (1024.0 * 1024.0)
                    clips_list[idx] = {
                        "track": t_name, "path": fp, "meta": m,
                        "fine_fp": f_fp, "coarse_fp": c_fp, "rms": rms_e,
                    }
                    tag_c = " [Cache]" if hit else ""
                    self.update_live_eta(
                        (done / total) * 0.65, t_job_start, done_mb, total_mb,
                        f"Giải mã & tách phổ ({done}/{total}){tag_c}: {fp.name}"
                    )

            t_decode_elapsed = time.perf_counter() - t_decode_start
            if cache_hits < total and self.pre_estimate and self.pre_estimate["decode_sec"] > 0.2:
                # Tự học tốc độ SSD + CPU của máy người dùng để dự đoán lần sau càng chuẩn xác hơn
                ratio = t_decode_elapsed / max(0.1, self.pre_estimate["decode_sec"])
                old_f = float(self.settings.get("hw_speed_factor", 1.0))
                self.settings["hw_speed_factor"] = round(max(0.35, min(3.0, 0.65 * old_f + 0.35 * (old_f * ratio))), 3)
                self._save_prefs()

            pre_cursor_by_track = {k: 0.0 for k in tracks_files}
            for c in clips_list:
                t_n = c["track"]
                c["pre_start_sec"] = pre_cursor_by_track[t_n]
                pre_cursor_by_track[t_n] += max(0.5, c["meta"]["duration"]) + 1.5

            first_vid = next((c["meta"] for c in clips_list if c["meta"]["has_video"]), None)
            fps_key = detect_best_fps_preset(first_vid["fps"] if first_vid else 59.94) if fps_choice == "Auto" else fps_choice
            _, _, exact_fps = FPS_PRESETS[fps_key]
            seq_w = first_vid["width"] if first_vid else 3840
            seq_h = first_vid["height"] if first_vid else 2160

            # --- GIAI ĐOẠN 2: KHỚP SÓNG ÂM COARSE-TO-FINE + GCC-PHAT ---
            t_match_start = time.perf_counter()
            if master_choice == AUTO_GRAPH_MASTER or master_choice not in tracks_files:
                pair_evals = solve_chronology_graph_sync(
                    clips_list,
                    z_threshold=z_th,
                    progress_cb=lambda frac, anchor_name: self.update_live_eta(
                        0.65 + frac * 0.25, t_job_start, total_mb, total_mb,
                        f"Khớp phổ 50Hz->500Hz GCC-PHAT quanh trục: {anchor_name}"
                    ),
                )
            else:
                master_clips = [c for c in clips_list if c["track"] == master_choice]
                f_pieces, c_pieces = [], []
                cur_f = 0
                gap_f = int(2.0 * FINE_SR)
                gap_c = gap_f // COARSE_DECIM

                for mc in master_clips:
                    mc["rec_start_ts"] = mc["meta"]["mtime"] - mc["meta"]["duration"]
                    ffp, cfp = mc["fine_fp"], mc["coarse_fp"]
                    seg_f = ffp.shape[1] if ffp is not None else max(COARSE_DECIM, int(mc["meta"]["duration"] * FINE_SR))
                    seg_c = max(1, seg_f // COARSE_DECIM)
                    mc["synced"] = True
                    mc["sync_method"] = "audio"
                    mc["timeline_sec"] = cur_f / FINE_SR
                    mc["z_score"] = 99.9
                    mc["is_master"] = True
                    f_pieces.append(ffp if ffp is not None else np.zeros((3, seg_f), dtype=np.float32))
                    f_pieces.append(np.zeros((3, gap_f), dtype=np.float32))
                    c_pieces.append(cfp if cfp is not None else np.zeros((3, seg_c), dtype=np.float32))
                    c_pieces.append(np.zeros((3, gap_c), dtype=np.float32))
                    cur_f += seg_f + gap_f

                full_f = np.hstack(f_pieces)
                full_c = np.hstack(c_pieces)
                slaves = [c for c in clips_list if c["track"] != master_choice]
                max_qc = max((c["coarse_fp"].shape[1] for c in slaves if c["coarse_fp"] is not None), default=COARSE_SR)
                matcher = CoarseToFineGccPhatMatcher(full_f, full_c, max_qc)
                pair_evals = len(slaves)

                for s_i, sc in enumerate(slaves, start=1):
                    sc["rec_start_ts"] = sc["meta"]["mtime"] - sc["meta"]["duration"]
                    self.update_live_eta(0.65 + (s_i / max(1, len(slaves))) * 0.25, t_job_start, total_mb, total_mb, f"Khớp GCC-PHAT ({s_i}/{len(slaves)}): {sc['path'].name}")
                    if sc["fine_fp"] is None or sc["coarse_fp"] is None:
                        sc["synced"] = False
                        sc["sync_method"] = "unsynced"
                    else:
                        off_s, z_s, _ = matcher.match(sc["fine_fp"], sc["coarse_fp"], sc["rms"], z_threshold=z_th)
                        sc["synced"] = off_s is not None
                        sc["sync_method"] = "audio" if off_s is not None else "unsynced"
                        sc["timeline_sec"] = off_s if off_s is not None else 0.0
                        sc["z_score"] = z_s
                        sc["is_master"] = False

                synced_offs = [c["timeline_sec"] for c in clips_list if c.get("synced")]
                min_off = min(synced_offs) if synced_offs else 0.0
                if min_off < 0:
                    for c in clips_list:
                        if c.get("synced"):
                            c["timeline_sec"] -= min_off

            chrono_placed = 0
            if broll_mode == "chrono_time":
                chrono_placed = place_unsynced_chronologically(clips_list)

            t_match_elapsed = time.perf_counter() - t_match_start
            self.add_log(
                f"  [Hiệu năng] Tách phổ: {t_decode_elapsed:.2f}s (Cache: {cache_hits}/{total}) | Khớp đồ thị ({pair_evals} cặp): {t_match_elapsed:.2f}s"
            )

            # --- GIAI ĐOẠN 3: GỘP 1 MÁY = 1 TRACK, ĐÓNG KHOẢNG TRỐNG & XUẤT XML ---
            synced_by_track = {k: [] for k in tracks_files}
            unsynced_by_track = {k: [] for k in tracks_files}
            report_rows = []
            audio_synced_count = 0
            unsynced_clip_count = 0

            seg_uid_counter = 0
            def next_seg_uid():
                nonlocal seg_uid_counter
                seg_uid_counter += 1
                return seg_uid_counter

            for c in clips_list:
                t_name = c["track"]
                cf = c["path"]
                c_meta = c["meta"]
                if c.get("synced"):
                    if c.get("sync_method") == "audio":
                        audio_synced_count += 1
                        tag = "NEO GỐC" if c.get("is_master") else f"Z={c.get('z_score', 0.0):.1f}"
                        self.add_log(f"  [KHỚP ÂM] {t_name}/{cf.name} -> {c['timeline_sec']:+.3f}s ({tag})")
                    else:
                        self.add_log(f"  [XẾP THEO GIỜ QUAY] {t_name}/{cf.name} -> {c['timeline_sec']:+.3f}s (Chronological)")

                    st_f = max(0, int(round(c["timeline_sec"] * exact_fps)))
                    seq_dur_f = max(1, int(round(c_meta["duration"] * exact_fps)))
                    pre_s = c.get("pre_start_sec", 0.0)
                    synced_by_track[t_name].append({
                        "seg_uid": next_seg_uid(),
                        "meta": c_meta,
                        "start_frame": st_f,
                        "end_frame": st_f + seq_dur_f,
                        "in_sec": 0.0,
                        "out_sec": c_meta["duration"],
                        "pre_start_sec": pre_s,
                        "pre_end_sec": pre_s + c_meta["duration"],
                        "z_score": c.get("z_score", 0.0),
                        "sync_method": c.get("sync_method", "audio"),
                        "is_master": c.get("is_master", False),
                        "wf_thumb": make_waveform_thumb(c["rms"], 0.0, c_meta["duration"]),
                    })
                    report_rows.append({
                        "track": t_name, "file": cf.name, "synced": True,
                        "method": c.get("sync_method", "audio"),
                        "timeline_sec": round(float(c["timeline_sec"]), 4),
                        "z_score": round(float(c.get("z_score", 0.0)), 2),
                    })
                else:
                    unsynced_clip_count += 1
                    unsynced_by_track[t_name].append(c)
                    self.add_log(f"  [B-ROLL CUỐI TRACK] {t_name}/{cf.name}")
                    report_rows.append({"track": t_name, "file": cf.name, "synced": False, "method": "tail"})

            lanes_by_folder = {}
            total_trimmed = 0
            for t_name in tracks_files.keys():
                f_clips = synced_by_track.get(t_name, [])
                if single_track_mode:
                    single_lane, trim_cnt = merge_single_track_no_overlap(f_clips, exact_fps)
                    total_trimmed += trim_cnt
                    lanes_by_folder[t_name] = [single_lane] if single_lane else []
                else:
                    lanes_by_folder[t_name] = allocate_non_overlapping_lanes(f_clips)

            if remove_gaps:
                all_lanes_flat = [ln for lns in lanes_by_folder.values() for ln in lns]
                closed = compact_timeline_empty_gaps(all_lanes_flat, max_gap_frames=int(round(10.0 * exact_fps)))
                if closed > 0:
                    self.add_log(f"  [Remove Gaps] Đã thu gọn {closed} khoảng nghỉ trống dài trên toàn bộ Timeline.")

            max_synced_frame = max(
                [0] + [c["end_frame"] for lns in lanes_by_folder.values() for ln in lns for c in ln]
            )

            v_order, a_order = self.compute_sorted_orders()
            unsynced_all = [u for fname in tracks_files.keys() for u in unsynced_by_track.get(fname, [])]
            unsynced_zone_start_frame = None
            tail_cursor = max_synced_frame + int(round(6.0 * exact_fps))

            if single_track_mode and unsynced_all:
                unsynced_zone_start_frame = max_synced_frame + int(round(3.0 * exact_fps))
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
                        st_tail = max(tail_cursor, (target_lane[-1]["end_frame"] + int(round(1.0 * exact_fps))) if target_lane else tail_cursor)
                        pre_s = u.get("pre_start_sec", 0.0)
                        target_lane.append({
                            "seg_uid": next_seg_uid(), "meta": u["meta"],
                            "start_frame": st_tail, "end_frame": st_tail + seq_dur_f,
                            "in_sec": 0.0, "out_sec": u["meta"]["duration"],
                            "pre_start_sec": pre_s, "pre_end_sec": pre_s + u["meta"]["duration"],
                            "sync_method": "tail", "is_unsynced": True,
                            "wf_thumb": make_waveform_thumb(u["rms"], 0.0, u["meta"]["duration"]),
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
                unsynced_zone_start_frame = max_synced_frame + int(round(3.0 * exact_fps))
                u_vid, u_clean, u_scratch = [], [], []
                for u in unsynced_all:
                    f_cfg = self.folder_configs[u["track"]]
                    seq_dur_f = max(1, int(round(u["meta"]["duration"] * exact_fps)))
                    pre_s = u.get("pre_start_sec", 0.0)
                    item = {
                        "seg_uid": next_seg_uid(), "meta": u["meta"],
                        "start_frame": tail_cursor, "end_frame": tail_cursor + seq_dur_f,
                        "in_sec": 0.0, "out_sec": u["meta"]["duration"],
                        "pre_start_sec": pre_s, "pre_end_sec": pre_s + u["meta"]["duration"],
                        "sync_method": "tail", "is_unsynced": True,
                        "wf_thumb": make_waveform_thumb(u["rms"], 0.0, u["meta"]["duration"]),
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

            all_end_frames = [max_synced_frame] + [c["end_frame"] for tr in (video_tracks_xml + audio_tracks_xml) for c in tr["clips"]]
            total_frames = max(1, max(all_end_frames))

            self.update_live_eta(0.95, t_job_start, total_mb, total_mb, "Đang ghi file Timeline XML chuẩn Resolve & Premiere...")
            exported = []

            if nle_mode in ("both", "resolve"):
                out_res = proj / f"Synced_{proj.name}_Resolve.xml"
                build_fcp7_xml(out_res, f"Synced_{proj.name}", fps_key, seq_w, seq_h, video_tracks_xml, audio_tracks_xml, total_frames, "resolve")
                exported.append(out_res.name)
                self.add_log(f"[XUẤT FILE] DaVinci Resolve XML: {out_res}")

            if nle_mode in ("both", "premiere"):
                out_ppro = proj / f"Synced_{proj.name}_Premiere.xml"
                build_fcp7_xml(out_ppro, f"Synced_{proj.name}", fps_key, seq_w, seq_h, video_tracks_xml, audio_tracks_xml, total_frames, "premiere")
                exported.append(out_ppro.name)
                self.add_log(f"[XUẤT FILE] Adobe Premiere Pro XML: {out_ppro}")

            total_elapsed_sec = round(time.perf_counter() - t_job_start, 2)
            report_payload = {
                "project": proj.name,
                "actual_sync_time_sec": total_elapsed_sec,
                "estimated_sync_time_sec": est_init,
                "audio_synced_clips": audio_synced_count,
                "chrono_placed_clips": chrono_placed,
                "total_clips": total,
                "clips": report_rows,
            }
            (proj / "Sync_Analysis_Report.json").write_text(json.dumps(report_payload, ensure_ascii=False, indent=2), encoding="utf-8")

            total_sec_ui = max(5.0, (total_frames / exact_fps) * 1.02)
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
                            "sync_method": c.get("sync_method", "audio"),
                            "trimmed": bool(c.get("trimmed_overlap", False)),
                            "is_master": bool(c.get("is_master", False)),
                            "is_unsynced": bool(c.get("is_unsynced", False)),
                            "wf": c.get("wf_thumb", []),
                        })
                    out.append({
                        "code": code, "folder": tr["folder"], "role_short": tr["role_short"],
                        "stroke": tr["stroke"], "fill": tr["fill"], "wave": tr["wave"],
                        "text": tr["text"], "badge": tr["badge"],
                        "is_muted": bool(tr["is_muted"]), "clips": clips_js,
                    })
                return out

            ui_v = pack_ui_tracks(video_tracks_xml, "V")
            ui_a = pack_ui_tracks(audio_tracks_xml, "A")

            result_payload = {
                "exported_files": exported,
                "synced_count": audio_synced_count + chrono_placed,
                "audio_synced_count": audio_synced_count,
                "chrono_count": chrono_placed,
                "total_count": total,
                "trimmed_count": total_trimmed,
                "actual_time_sec": total_elapsed_sec,
                "estimated_time_sec": est_init,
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
                self.elapsed_sec = total_elapsed_sec
                self.eta_sec = 0.0
                self.status_text = (
                    f"Hoàn tất trong {total_elapsed_sec:.2f}s! Đã khớp {audio_synced_count + chrono_placed}/{total} clip "
                    f"({len(ui_v)}V • {len(ui_a)}A) — Xuất {', '.join(exported)}"
                )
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
# 7. GIAO DIỆN PASTEL BENTO v5.0 (ƯỚC TÍNH THỜI GIAN & ĐẾM NGƯỢC ETA TRỰC TIẾP)
# ==============================================================================

# ==============================================================================
# 7. GIAO DIEN PASTEL BENTO v5.0 (NEN ZLIB+BASE64 CHONG LOI DAU NHAY BA 100%)
# ==============================================================================
_PASTEL_HTML_B64 = (
    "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"
)
PASTEL_BENTO_HTML = zlib.decompress(base64.b64decode(_PASTEL_HTML_B64)).decode("utf-8")

# ==============================================================================
# 8. LOCAL HTTP SERVER, CLI HEADLESS MODE & CUA SO WEBVIEW2
# ==============================================================================
class LocalStudioHandler(BaseHTTPRequestHandler):
    def log_message(self, format, *args):
        return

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
            st = BACKEND.serialize_project_state() if BACKEND.folder_configs else None
            self._send_json({"settings": BACKEND.settings, "state": st})
        elif parsed.path == "/api/status":
            with BACKEND.lock:
                payload = {
                    "is_running": BACKEND.is_running,
                    "progress": BACKEND.progress,
                    "elapsed_sec": BACKEND.elapsed_sec,
                    "eta_sec": BACKEND.eta_sec,
                    "speed_mb_s": BACKEND.speed_mb_s,
                    "status_text": BACKEND.status_text,
                    "logs": list(BACKEND.log_lines[-150:]),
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
            for k in ("nle", "fps", "track_layout", "broll_mode", "remove_gaps", "scratch_mode", "z_thresh"):
                if k in body:
                    BACKEND.settings[k] = body[k]
            BACKEND._save_prefs()
            state = BACKEND.serialize_project_state() if BACKEND.folder_configs else None
            self._send_json({"ok": True, "state": state})

        elif parsed.path == "/api/update_device":
            if "master_folder" in body:
                mf = body["master_folder"]
                if mf == AUTO_GRAPH_MASTER or mf in BACKEND.folder_configs:
                    BACKEND.master_folder = mf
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

def run_cli_headless(folder_arg: str):
    print(f"=== AudioSync Pro {APP_VERSION} (CLI Direct Mode) ===")
    loaded = BACKEND.load_project_path(folder_arg)
    if not loaded.get("ok"):
        print("LOI:", loaded.get("error"))
        sys.exit(1)

    est = loaded["state"].get("estimate") or {}
    print(f"Thoi gian Sync uoc tinh: {est.get('estimated_label', '--')}")
    res = BACKEND.start_sync_job(blocking=True)
    for ln in BACKEND.log_lines:
        print(ln)
    if not res.get("ok"):
        print("LOI:", BACKEND.status_text)
        sys.exit(1)
    print("\n" + BACKEND.status_text)

def main():
    if len(sys.argv) > 1 and Path(sys.argv[1]).exists():
        run_cli_headless(sys.argv[1])
        return

    port = start_local_server()
    app_url = f"http://127.0.0.1:{port}/"
    win_title = f"AudioSync Pro {APP_VERSION} — DaVinci Resolve & Premiere Pro"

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
