import os
import re
import sys
import time
import uuid
import json
import wave
import shutil
import socket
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
    """Tự động tìm ffmpeg/ffprobe trong bản đóng gói .exe, thư mục cạnh file, PATH hoặc WinGet."""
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
    """
    Dự đoán thời gian Sync ngay khi nạp thư mục (trước khi bấm Sync):
    - Phân tích số file đã có sẵn trong Cache (.npz), dung lượng WAV PCM đọc trực tiếp,
      dung lượng Video MP4/MOV cần giải mã FFmpeg và số nhân CPU của máy.
    """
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
    """Đọc trực tiếp PCM WAV 16/24/32-bit bằng NumPy (>400 MB/s), bỏ qua FFmpeg."""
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
    """Bóc tách trực tiếp Duration, Resolution, FPS, Audio Channels từ header stderr của FFmpeg (tiết kiệm 1 lần gọi ffprobe)."""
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
    """Chỉ gọi ffprobe dự phòng khi header stderr bị thiếu thông tin."""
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
    """
    Trích xuất đồng thời 2 tầng vân tay phổ 3 băng tần STFT (250-3875 Hz):
      - fine_fp (500 Hz, 2ms/mẫu): Dùng để khóa chính xác sub-frame bằng GCC-PHAT.
      - coarse_fp (50 Hz, 20ms/mẫu): Nhẹ gấp 10 lần, dùng để quét toàn cục siêu tốc.
    """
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
    """Giải mã Single-Pass (1 tiến trình FFmpeg lấy cả Metadata lẫn Audio 8kHz) + Lưu Cache .npz."""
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
    """
    Thuật toán khớp âm thanh 2 tầng tốc độ cao:
      - Tầng 1 (50 Hz float32 RFFT): Quét toàn bộ trục thời gian dài trong vài mili-giây để lọc Top-3 vị trí ứng viên.
      - Tầng 2 (500 Hz Cửa sổ năng lượng cao 15s + Partial GCC-PHAT): Trích đúng đoạn 15 giây rõ tiếng nhất của clip
        để tinh chỉnh độ lệch xuống dưới 1/8 frame với chi phí cố định O(1) (~0.2 ms).
    """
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
    """
    Đồng bộ Đồ thị đa chiều kết hợp Chronology Logic:
    - Tự động lấy các file dài nhất làm Trụ cột RFFT 50Hz.
    - Ước lượng độ lệch đồng hồ giữa hai máy quay (mtime_start) để kiểm chứng trình tự thời gian.
    - Trả về tổng số phép đối chiếu cặp đã thực hiện.
    """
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
    """
    Tính năng học từ Syncaila 3.x:
    Nội suy độ lệch đồng hồ thực tế của từng máy quay từ các clip đã khớp âm thanh,
    sau đó đặt các clip B-Roll không tiếng / Slow-Motion (S&Q) vào đúng thời điểm diễn ra cảnh quay!
    """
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
    """
    Tính năng Remove Empty Gaps học từ KlikSync:
    Thu gọn các khoảng trống không có bất kỳ máy nào ghi hình (dài hơn max_gap_frames)
    trên toàn bộ Timeline mà vẫn bảo toàn tuyệt đối độ khớp từng frame giữa mọi góc máy.
    """
    intervals = []
    for lane in all_track_lanes:
        for c in lane:
            if not c.get("is_unsynced"):
                intervals.append((c["start_frame"], c["end_frame"]))
    if not intervals:
        return 0

    intervals.sort()
    merged_ spans = [list(intervals[0])]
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
PASTEL_BENTO_HTML = r"""<!DOCTYPE html>
<html lang="vi">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<title>AudioSync Pro v5.0 — Turbo GCC-PHAT & Sync Time Estimator</title>
<style>
  :root {
    --bg: #F4F6FB; --card: #FFFFFF; --card-soft: #F8FAFC;
    --border: #E2E8F0; --border-strong: #CBD5E1;
    --text: #1E293B; --sub: #475569; --muted: #94A3B8;
    --indigo: #4F46E5; --indigo-hover: #4338CA; --indigo-soft: #EEF2FF;
    --mint: #10B981; --mint-soft: #DCFCE7; --mint-text: #065F46;
    --shadow: 0 8px 24px -6px rgba(15, 23, 42, 0.06), 0 2px 6px -1px rgba(15, 23, 42, 0.03);
  }
  * { box-sizing: border-box; margin: 0; padding: 0; user-select: none; }
  html, body {
    height: 100%; background: var(--bg); color: var(--text);
    font-family: "Segoe UI", Inter, -apple-system, sans-serif; font-size: 13px; overflow: hidden;
  }
  .app-shell { display: flex; flex-direction: column; height: 100vh; padding: 12px 16px 14px; gap: 10px; }
  .topbar { display: flex; align-items: center; justify-content: space-between; gap: 12px; }
  .brand { display: flex; align-items: center; gap: 10px; }
  .logo-pill {
    width: 34px; height: 34px; border-radius: 11px;
    background: linear-gradient(135deg, #4F46E5, #14B8A6);
    display: flex; align-items: center; justify-content: center;
    color: #fff; font-weight: 800; font-size: 16px; box-shadow: 0 4px 12px rgba(79, 70, 229, 0.25);
  }
  .brand h1 { font-size: 18px; font-weight: 800; letter-spacing: -0.3px; }
  .tag-pill {
    background: var(--indigo-soft); color: var(--indigo); border: 1px solid #C7D2FE;
    font-size: 10.5px; font-weight: 700; padding: 3px 10px; border-radius: 999px;
  }
  .toast-pill {
    background: var(--mint-soft); color: var(--mint-text); border: 1px solid #86EFAC;
    font-size: 11px; font-weight: 700; padding: 3px 11px; border-radius: 999px; display: none;
  }
  .top-actions { display: flex; align-items: center; gap: 8px; }
  .btn {
    border: 1px solid var(--border); background: var(--card); color: var(--sub);
    padding: 6px 12px; border-radius: 10px; font-size: 12px; font-weight: 600;
    cursor: pointer; transition: all 0.14s ease; display: inline-flex; align-items: center; gap: 6px;
  }
  .btn:hover:not(:disabled) { background: #F1F5F9; border-color: var(--border-strong); color: var(--text); }
  .btn:disabled { opacity: 0.48; cursor: not-allowed; }
  .btn-mint { background: var(--mint-soft); color: var(--mint-text); border-color: #86EFAC; font-weight: 700; }
  .btn-primary {
    background: linear-gradient(135deg, #4F46E5, #6366F1); color: #fff; border: none; font-weight: 700;
    box-shadow: 0 6px 16px rgba(79, 70, 229, 0.26);
  }
  .btn-primary:hover:not(:disabled) { background: linear-gradient(135deg, #4338CA, #4F46E5); color: #fff; }

  .bento-top { display: grid; grid-template-columns: 1.05fr 1.05fr; gap: 10px; }
  .bento-mid { display: grid; grid-template-columns: 1.45fr 0.88fr; gap: 10px; min-height: 175px; max-height: 198px; }
  .card {
    background: var(--card); border: 1px solid var(--border); border-radius: 16px;
    padding: 11px 14px; box-shadow: var(--shadow); display: flex; flex-direction: column; gap: 8px;
  }
  .card-hdr { display: flex; align-items: center; justify-content: space-between; gap: 8px; }
  .card-title { font-size: 11.5px; font-weight: 800; letter-spacing: 0.3px; text-transform: uppercase; }
  .card-hint { font-size: 11px; color: var(--indigo); font-weight: 700; }

  .folder-box {
    display: flex; align-items: center; gap: 8px; background: var(--card-soft);
    border: 1.5px dashed var(--border-strong); border-radius: 12px; padding: 6px 8px 6px 11px;
  }
  .folder-input { flex: 1; border: none; background: transparent; color: var(--text); font-size: 12.5px; font-weight: 600; outline: none; user-select: text; }
  .opt-row { display: flex; align-items: center; gap: 10px; flex-wrap: wrap; }
  .opt-label { font-size: 11.5px; color: var(--sub); font-weight: 600; white-space: nowrap; }
  select {
    background: #F1F5F9; border: 1px solid var(--border); color: var(--text);
    border-radius: 8px; padding: 4px 8px; font-size: 11.5px; font-weight: 600; outline: none; cursor: pointer;
  }

  .seg-group { display: flex; background: #F1F5F9; padding: 3px; border-radius: 10px; gap: 3px; }
  .seg-btn {
    flex: 1; border: none; background: transparent; color: var(--sub);
    padding: 5px 8px; border-radius: 8px; font-size: 11.5px; font-weight: 700; cursor: pointer;
  }
  .seg-btn.active { background: var(--indigo); color: #fff; box-shadow: 0 2px 6px rgba(79, 70, 229, 0.25); }

  .device-list { flex: 1; overflow-y: auto; display: flex; flex-direction: column; gap: 5px; padding-right: 3px; }
  .device-empty { margin: auto; text-align: center; color: var(--muted); font-size: 12px; line-height: 1.55; }
  .dev-row {
    display: flex; align-items: center; gap: 8px; background: var(--card-soft);
    border: 1px solid var(--border); border-radius: 11px; padding: 5px 9px;
  }
  .dev-bar { width: 6px; height: 24px; border-radius: 4px; flex-shrink: 0; }
  .dev-name { font-weight: 700; font-size: 12px; flex: 1; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .dev-count { font-size: 10.5px; font-weight: 700; color: var(--sub); background: #E2E8F0; padding: 2px 7px; border-radius: 99px; }
  .role-chip { border: none; padding: 4px 9px; border-radius: 8px; font-size: 11px; font-weight: 700; cursor: pointer; }
  .track-chip { font-family: Consolas, monospace; font-size: 11px; font-weight: 800; padding: 3px 8px; border-radius: 7px; min-width: 58px; text-align: center; }
  .mini-seg { display: flex; background: #E2E8F0; padding: 2px; border-radius: 8px; gap: 2px; }
  .mini-seg button { border: none; background: transparent; color: var(--sub); padding: 3px 7px; border-radius: 6px; font-size: 10.5px; font-weight: 700; cursor: pointer; }
  .mini-seg button.on-clean { background: #10B981; color: #fff; }
  .mini-seg button.on-mute  { background: #F59E0B; color: #fff; }
  .mini-seg button.on-strip { background: #64748B; color: #fff; }

  .kpi-grid { display: grid; grid-template-columns: 1fr 1fr; gap: 6px; }
  .kpi-box { border-radius: 11px; padding: 6px 10px; display: flex; flex-direction: column; gap: 1px; }
  .kpi-lbl { font-size: 9.5px; font-weight: 800; letter-spacing: 0.2px; opacity: 0.85; }
  .kpi-val { font-size: 14.5px; font-weight: 800; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
  .cta-wrap { margin-top: auto; display: flex; flex-direction: column; gap: 5px; }
  .eta-row { display: flex; align-items: center; justify-content: space-between; font-size: 11px; font-weight: 700; color: var(--sub); }
  .eta-badge { font-family: Consolas, monospace; color: var(--indigo); background: #EEF2FF; padding: 1px 7px; border-radius: 6px; }
  .prog-track { height: 7px; background: #E2E8F0; border-radius: 99px; overflow: hidden; }
  .prog-fill { height: 100%; width: 0%; background: linear-gradient(90deg, #4F46E5, #14B8A6); transition: width 0.12s ease; }
  .btn-cta { width: 100%; justify-content: center; padding: 9px 14px; font-size: 13px; border-radius: 11px; }

  .timeline-card {
    flex: 1; min-height: 0; background: var(--card); border: 1px solid var(--border);
    border-radius: 18px; padding: 10px 14px; box-shadow: var(--shadow);
    display: flex; flex-direction: column; gap: 7px;
  }
  .tl-controls { display: flex; align-items: center; gap: 10px; flex-wrap: wrap; }
  .switch-lbl { display: inline-flex; align-items: center; gap: 6px; font-size: 11.5px; font-weight: 600; color: var(--sub); cursor: pointer; }
  .canvas-wrap { flex: 1; min-height: 0; position: relative; background: #FAFBFD; border: 1px solid var(--border); border-radius: 13px; overflow: hidden; }
  canvas#tlCanvas { width: 100%; height: 100%; display: block; cursor: grab; }
  .inspector-bar {
    background: #F1F5F9; border-radius: 10px; padding: 6px 12px; font-size: 11.5px; font-weight: 600; color: var(--sub);
    display: flex; align-items: center; justify-content: space-between; gap: 12px;
  }

  .modal-backdrop {
    position: fixed; inset: 0; background: rgba(15, 23, 42, 0.35); backdrop-filter: blur(3px);
    display: none; align-items: center; justify-content: center; z-index: 50;
  }
  .modal-box {
    width: 780px; max-width: 92vw; height: 480px; background: #fff; border-radius: 18px;
    border: 1px solid var(--border); box-shadow: 0 20px 50px rgba(15, 23, 42, 0.18);
    display: flex; flex-direction: column; padding: 14px 16px; gap: 10px;
  }
  .log-pre {
    flex: 1; background: #F8FAFC; border: 1px solid var(--border); border-radius: 12px;
    padding: 10px 12px; font-family: Consolas, monospace; font-size: 11.5px; overflow-y: auto; white-space: pre-wrap; user-select: text;
  }
</style>
</head>
<body>
<div class="app-shell">
  <!-- TOP HEADER -->
  <div class="topbar">
    <div class="brand">
      <div class="logo-pill">⚡</div>
      <h1>AudioSync Pro v5</h1>
      <span class="tag-pill">50Hz→500Hz GCC-PHAT • CHRONOLOGY • ETA ENGINE</span>
      <span id="toastPill" class="toast-pill"></span>
    </div>
    <div class="top-actions">
      <button id="btnOpenDir" class="btn btn-mint" disabled onclick="openExportDir()">📂 Mở thư mục chứa XML</button>
      <button class="btn" onclick="toggleLogModal(true)">📋 Nhật ký kỹ thuật</button>
    </div>
  </div>

  <!-- ROW 1: CARD 1 & CARD 2 -->
  <div class="bento-top">
    <div class="card">
      <div class="card-hdr">
        <span class="card-title">1. Thư mục buổi quay & Dự báo thời gian Sync</span>
        <span id="estHeaderBadge" class="card-hint">⏱ Chọn thư mục để tính thời gian Sync</span>
      </div>
      <div class="folder-box">
        <span>📁</span>
        <input id="pathInput" class="folder-input" type="text" placeholder="Dán đường dẫn thư mục quay vào đây (Enter) hoặc bấm Chọn thư mục..." onkeydown="if(event.key==='Enter') loadFromInput()" />
        <button class="btn btn-primary" style="padding:5px 12px;" onclick="browseFolder()">Chọn thư mục...</button>
      </div>
      <div class="opt-row">
        <span class="opt-label">Chế độ mốc Sync:</span>
        <select id="masterSelect" style="min-width:230px;background:#EEF2FF;color:#4338CA;border-color:#C7D2FE;" onchange="onMasterChange()">
          <option value="__AUTO_GRAPH__">✨ Tự động Graph Sync + Chronology</option>
        </select>
        <span class="opt-label" style="margin-left:6px;">FPS:</span>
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
        <span class="card-title">2. Phần mềm dựng & Tối ưu Timeline hiện đại</span>
        <span class="card-hint">Đã gỡ Clock Drift • Chạy nguyên bản 100%</span>
      </div>
      <div class="seg-group" id="nleGroup">
        <button class="seg-btn active" data-val="both" onclick="setNle('both')">Cả Resolve + Premiere</button>
        <button class="seg-btn" data-val="resolve" onclick="setNle('resolve')">DaVinci Resolve</button>
        <button class="seg-btn" data-val="premiere" onclick="setNle('premiere')">Adobe Premiere Pro</button>
      </div>
      <div class="opt-row" style="justify-content:space-between;">
        <div style="display:flex;align-items:center;gap:6px;">
          <span class="opt-label" style="color:var(--indigo);font-weight:800;">Bố cục Track:</span>
          <select id="layoutSelect" style="background:#EEF2FF;color:#4338CA;border-color:#C7D2FE;" onchange="pushSettings(true)">
            <option value="single_track">✨ 1 Máy = 1 Track Gọn (Tự cắt khít mép)</option>
            <option value="multi_lane">Tách Track phụ khi đè thời gian</option>
          </select>
        </div>
        <div style="display:flex;align-items:center;gap:6px;">
          <span class="opt-label">Độ nhạy Z:</span>
          <input id="zSlider" type="range" min="5" max="14" step="0.5" value="7.5" style="width:70px;accent-color:var(--indigo);" oninput="document.getElementById('zVal').innerText=parseFloat(this.value).toFixed(1);pushSettings();" />
          <span id="zVal" style="font-family:Consolas,monospace;font-weight:800;color:var(--indigo);width:26px;">7.5</span>
        </div>
      </div>
      <div class="opt-row" style="justify-content:space-between;">
        <div style="display:flex;align-items:center;gap:6px;">
          <span class="opt-label">B-Roll không tiếng:</span>
          <select id="brollSelect" onchange="pushSettings()">
            <option value="chrono_time">Xếp đúng giờ quay (Kiểu Syncaila 3)</option>
            <option value="tail">Gom gọn về cuối Track</option>
          </select>
        </div>
        <div style="display:flex;align-items:center;gap:8px;">
          <label class="switch-lbl" title="Thu gọn các khoảng trống không có máy nào quay (>10s) học từ KlikSync">
            <input id="chkRemoveGaps" type="checkbox" style="accent-color:var(--indigo);" onchange="pushSettings()" />
            Đóng khoảng trống
          </label>
          <select id="scratchSelect" onchange="pushSettings(true)">
            <option value="mute_and_disable">Mute + Disable Nháp</option>
            <option value="mute_track_only">Chỉ Mute Track</option>
            <option value="strip_scratch">Bỏ hẳn Tiếng Nháp</option>
          </select>
        </div>
      </div>
    </div>
  </div>

  <!-- ROW 2: CARD 3 (DEVICES) & CARD 4 (KPI + ETA + RUN) -->
  <div class="bento-mid">
    <div class="card" style="min-height:0;">
      <div class="card-hdr">
        <span class="card-title">3. Danh sách Track thiết bị thật</span>
        <span id="cacheInfoHint" style="font-size:11px;color:var(--muted);font-weight:600;">Bấm nhãn màu đổi Vai trò • Gạt Giữ / Mute / Bỏ tiếng</span>
      </div>
      <div id="deviceList" class="device-list">
        <div class="device-empty">
          Chưa chọn thư mục quay.<br/>
          Chọn thư mục để xem <b>⏱ Thời gian Sync ước tính</b> hoặc bấm thẳng nút <b>⚡ PHÂN TÍCH & XUẤT XML</b> bên phải!
        </div>
      </div>
    </div>

    <div class="card">
      <div class="kpi-grid">
        <div class="kpi-box" style="background:#DCFCE7;color:#065F46;">
          <span class="kpi-lbl">CLIP ĐÃ ĐỒNG BỘ</span>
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
          <span id="kpiTimeLbl" class="kpi-lbl">ƯỚC TÍNH THỜI GIAN</span>
          <span id="kpiTimeVal" class="kpi-val">— giây</span>
        </div>
      </div>

      <div class="cta-wrap">
        <div class="eta-row">
          <span id="statusText" style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap;max-width:68%;">Sẵn sàng phân tích sóng âm thật</span>
          <span id="liveEtaBadge" class="eta-badge">ETA: --</span>
        </div>
        <div class="prog-track"><div id="progFill" class="prog-fill"></div></div>
        <button id="btnRunSync" class="btn btn-primary btn-cta" onclick="runRealSync()">⚡ PHÂN TÍCH SÓNG ÂM & XUẤT XML NGAY</button>
      </div>
    </div>
  </div>

  <!-- ROW 3: PASTEL TIMELINE -->
  <div class="timeline-card">
    <div class="card-hdr">
      <div style="display:flex;align-items:center;gap:10px;">
        <span class="card-title">4. Sơ đồ Timeline đã đồng bộ (Xanh: Khớp sóng âm • Tím: Xếp theo giờ quay)</span>
        <span id="tlBadge" class="tag-pill" style="background:#E2E8F0;color:#475569;border-color:#CBD5E1;">SẴN SÀNG</span>
      </div>
      <div class="tl-controls">
        <button id="btnReplay" class="btn" style="padding:4px 10px;background:#EEF2FF;color:#4F46E5;border-color:#C7D2FE;font-weight:700;" disabled onclick="startQuickSlideAnimation()">▶ Xem chuyển động khớp (0.8s)</button>
        <label class="switch-lbl">
          <input id="chkHideScratch" type="checkbox" style="accent-color:var(--indigo);" onchange="drawTimeline()" />
          Ẩn Tiếng Nháp
        </label>
        <div style="display:flex;align-items:center;gap:5px;">
          <span class="opt-label">Zoom:</span>
          <input id="zoomRange" type="range" min="1" max="10" step="0.1" value="1" style="width:92px;accent-color:var(--indigo);" oninput="setZoom(parseFloat(this.value))" />
          <span id="zoomLbl" style="font-family:Consolas,monospace;font-weight:800;color:var(--indigo);width:36px;">1.0x</span>
        </div>
      </div>
    </div>

    <div class="canvas-wrap" id="canvasWrap">
      <canvas id="tlCanvas"></canvas>
    </div>

    <div class="inspector-bar">
      <span id="inspectorText">💡 Chọn thư mục quay để phần mềm tính trước thời gian Sync và xuất file _Resolve.xml & _Premiere.xml.</span>
      <span style="font-size:11px;color:var(--muted);white-space:nowrap;">Ctrl + Lăn chuột: Thu phóng • Kéo chuột: Trượt ngang</span>
    </div>
  </div>
</div>

<!-- LOG MODAL -->
<div id="logModal" class="modal-backdrop" onclick="if(event.target===this) toggleLogModal(false)">
  <div class="modal-box">
    <div class="card-hdr">
      <span class="card-title">Nhật ký kỹ thuật Coarse-to-Fine GCC-PHAT, Chronology & Thời gian Sync</span>
      <button class="btn" onclick="toggleLogModal(false)">Đóng ✕</button>
    </div>
    <pre id="logPre" class="log-pre">Chưa có nhật ký phân tích.</pre>
  </div>
</div>

<script>
const HEADER_W = 192, RULER_H = 26, ROW_H = 40, ROW_GAP = 6;
let appState = { nle: 'both', hasProject: false };
let tlMode = 'empty', vTracks = [], aTracks = [], totalSec = 100.0, unsyncedSec = null;
let zoom = 1.0, panPx = 0.0, scrollY = 0.0, contentH = 240, hoverX = null, selectedClip = null, hitBoxes = [];
let animReq = null, isAnimating = false, animStartMs = 0, pollTimer = null;

const canvas = document.getElementById('tlCanvas');
const ctx = canvas.getContext('2d');

function formatTC(sec) {
  sec = Math.max(0, Number(sec) || 0);
  const h = Math.floor(sec / 3600), m = Math.floor((sec % 3600) / 60), s = (sec % 60).toFixed(1).padStart(4, '0');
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

async function apiCall(path, body = null) {
  const opts = body ? { method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify(body) } : { method: 'GET' };
  const res = await fetch(path, opts);
  return await res.json();
}

async function initApp() {
  try {
    const st = await apiCall('/api/init');
    if (st && st.settings) applySettingsToInputs(st.settings);
    if (st && st.state && st.state.project_dir) renderProjectState(st.state);
  } catch (e) {}
  drawTimeline();
}

function applySettingsToInputs(s) {
  appState.nle = s.nle || 'both';
  document.querySelectorAll('#nleGroup .seg-btn').forEach(b => b.classList.toggle('active', b.dataset.val === appState.nle));
  document.getElementById('fpsSelect').value = s.fps || 'Auto';
  document.getElementById('layoutSelect').value = s.track_layout || 'single_track';
  document.getElementById('brollSelect').value = s.broll_mode || 'chrono_time';
  document.getElementById('chkRemoveGaps').checked = Boolean(s.remove_gaps);
  document.getElementById('scratchSelect').value = s.scratch_mode || 'mute_and_disable';
  document.getElementById('zSlider').value = s.z_thresh || 7.5;
  document.getElementById('zVal').innerText = Number(s.z_thresh || 7.5).toFixed(1);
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
    broll_mode: document.getElementById('brollSelect').value,
    remove_gaps: document.getElementById('chkRemoveGaps').checked,
    scratch_mode: document.getElementById('scratchSelect').value,
    z_thresh: parseFloat(document.getElementById('zSlider').value)
  };
  const resp = await apiCall('/api/settings', payload);
  if (refreshPreview && resp.state) renderProjectState(resp.state);
}

async function browseFolder() {
  const resp = await apiCall('/api/browse', {});
  if (resp.cancelled) return false;
  if (!resp.ok) { alert(resp.error || 'Không thể mở thư mục.'); return false; }
  renderProjectState(resp.state);
  return true;
}

async function loadFromInput() {
  const p = document.getElementById('pathInput').value.trim();
  if (!p) return false;
  const resp = await apiCall('/api/load_path', { path: p });
  if (!resp.ok) { alert(resp.error); return false; }
  renderProjectState(resp.state);
  return true;
}

async function onMasterChange() {
  const m = document.getElementById('masterSelect').value;
  const resp = await apiCall('/api/update_device', { master_folder: m });
  if (resp.ok) renderProjectState(resp.state);
}

async function cycleDeviceRole(folder) {
  const resp = await apiCall('/api/update_device', { folder, action: 'cycle_role' });
  if (resp.ok) renderProjectState(resp.state);
}

async function setDeviceAudio(folder, audio_state) {
  const resp = await apiCall('/api/update_device', { folder, action: 'set_audio', audio_state });
  if (resp.ok) renderProjectState(resp.state);
}

function renderProjectState(st) {
  appState.hasProject = Boolean(st.project_dir);
  document.getElementById('pathInput').value = st.project_dir || '';
  document.getElementById('btnOpenDir').disabled = !st.can_open_export;

  const est = st.estimate;
  if (est) {
    document.getElementById('estHeaderBadge').innerText =
      `⏱ Ước tính: ${est.estimated_label} (${est.cpu_threads} luồng CPU)`;
    document.getElementById('kpiTimeLbl').innerText = 'ƯỚC TÍNH THỜI GIAN';
    document.getElementById('kpiTimeVal').innerText = est.estimated_label;
    document.getElementById('liveEtaBadge').innerText = `Dự kiến: ${est.estimated_label}`;
    document.getElementById('cacheInfoHint').innerText =
      `Cache sẵn có: ${est.cached_files}/${est.total_files} file • Dữ liệu giải mã mới: ${est.uncached_mb} MB`;
  }

  const sel = document.getElementById('masterSelect');
  sel.innerHTML = '';
  const autoOpt = document.createElement('option');
  autoOpt.value = '__AUTO_GRAPH__';
  autoOpt.innerText = '✨ Tự động Graph Sync + Chronology';
  if (st.master_folder === '__AUTO_GRAPH__') autoOpt.selected = true;
  sel.appendChild(autoOpt);

  st.folder_list.forEach(fn => {
    const opt = document.createElement('option');
    opt.value = fn; opt.innerText = `📌 Khóa theo Master: ${fn}`;
    if (fn === st.master_folder) opt.selected = true;
    sel.appendChild(opt);
  });

  renderDeviceRows(st.devices);
  document.getElementById('kpiSynced').innerText = `— / ${st.total_clips}`;
  document.getElementById('kpiTracks').innerText = `${st.v_count}V • ${st.a_count}A`;
  document.getElementById('kpiTrimmed').innerText = '0 điểm';
  document.getElementById('toastPill').style.display = 'none';
  document.getElementById('statusText').innerText =
    `Đã nạp '${st.project_name}' (${st.total_clips} file) — Bấm PHÂN TÍCH & XUẤT XML NGAY`;

  buildPreviewTracksFromDevices(st.devices);
}

function renderDeviceRows(devices) {
  const box = document.getElementById('deviceList');
  if (!devices || !devices.length) {
    box.innerHTML = '<div class="device-empty">Chưa chọn thư mục quay.</div>';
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
      <span class="dev-count">${d.count} file</span>
      <button class="role-chip" style="background:${d.fill};color:${d.text};" onclick="cycleDeviceRole('${d.folder.replace(/'/g,"\\'")}')">${d.role_label}</button>
      <span class="track-chip" style="background:${d.fill};color:${d.text};">${d.track_badge}</span>
      <div class="mini-seg">${segHtml}</div>
    `;
    box.appendChild(row);
  });
}

function buildPreviewTracksFromDevices(devices) {
  stopAnim();
  tlMode = 'preview'; totalSec = 100.0; unsyncedSec = null; vTracks = []; aTracks = [];
  const scratchMode = document.getElementById('scratchSelect').value;

  devices.filter(d => d.has_video).forEach((d, i) => {
    const n = Math.min(6, Math.max(1, d.count)), span = 88 / n, clips = [];
    for (let b = 0; b < n; b++) {
      const s = 4 + b * span, e = s + span * 0.86;
      clips.push({ uid: i*10+b, name: `${d.folder} (${d.count} clip)`, folder: d.folder, track_code: `V${i+1}`, pre_s: s, pre_e: e, target_s: s, target_e: e, cur_s: s, cur_e: e, wf: [] });
    }
    vTracks.push({ code: `V${i+1}`, folder: d.folder, role_short: d.role_short, stroke: d.stroke, fill: d.fill, wave: d.wave, text: d.text, badge: d.badge, is_muted: false, clips });
  });

  devices.filter(d => d.audio_state !== 'strip' && !(d.audio_state === 'mute' && scratchMode === 'strip_scratch')).forEach((d, i) => {
    const n = d.role === 'MIXER' ? 1 : Math.min(6, Math.max(1, d.count)), span = 90 / n, clips = [];
    for (let b = 0; b < n; b++) {
      const s = 3 + b * span, e = s + span * (n===1 ? 0.96 : 0.86);
      clips.push({ uid: 100+i*10+b, name: `${d.folder} (${d.count} file)`, folder: d.folder, track_code: `A${i+1}`, pre_s: s, pre_e: e, target_s: s, target_e: e, cur_s: s, cur_e: e, wf: [] });
    }
    aTracks.push({ code: `A${i+1}`, folder: d.folder, role_short: d.role_short, stroke: d.stroke, fill: d.fill, wave: d.wave, text: d.text, badge: d.badge, is_muted: d.audio_state === 'mute', clips });
  });

  setBadge('ĐÃ TÍNH XONG THỜI GIAN DỰ KIẾN — SẴN SÀNG SYNC', '#EEF2FF', '#4F46E5');
  document.getElementById('btnReplay').disabled = true;
  drawTimeline();
}

async function runRealSync() {
  const typedPath = document.getElementById('pathInput').value.trim();
  if (!appState.hasProject) {
    const ok = typedPath ? await loadFromInput() : await browseFolder();
    if (!ok) return;
  }

  const resp = await apiCall('/api/start_sync', {});
  if (resp.need_folder) {
    const ok = await browseFolder();
    if (!ok) return;
    return runRealSync();
  }
  if (!resp.ok) { alert(resp.error); return; }

  document.getElementById('btnRunSync').disabled = true;
  document.getElementById('btnRunSync').innerText = '⏳ ĐANG CHẠY COARSE-TO-FINE GCC-PHAT...';
  document.getElementById('kpiTimeLbl').innerText = 'ĐANG CHẠY / CÒN LẠI';
  setBadge('ĐANG ĐỒNG BỘ SÓNG ÂM ĐA LUỒNG...', '#FEF3C7', '#B45309');

  if (pollTimer) clearInterval(pollTimer);
  pollTimer = setInterval(pollSyncStatus, 110);
}

async function pollSyncStatus() {
  try {
    const st = await apiCall('/api/status');
    document.getElementById('progFill').style.width = `${Math.round((st.progress || 0) * 100)}%`;
    document.getElementById('statusText').innerText = st.status_text || '';

    if (st.is_running) {
      const etaTxt = st.eta_sec < 1.0 ? '< 1s' : `~${st.eta_sec.toFixed(1)}s`;
      const spdTxt = st.speed_mb_s > 0 ? ` • ${st.speed_mb_s.toFixed(0)} MB/s` : '';
      document.getElementById('liveEtaBadge').innerText = `Đã chạy: ${st.elapsed_sec.toFixed(1)}s | Còn: ${etaTxt}${spdTxt}`;
      document.getElementById('kpiTimeVal').innerText = `Còn ${etaTxt}`;
    }

    if (st.logs && st.logs.length) document.getElementById('logPre').innerText = st.logs.join('\n');

    if (!st.is_running) {
      clearInterval(pollTimer);
      pollTimer = null;
      document.getElementById('btnRunSync').disabled = false;
      document.getElementById('btnRunSync').innerText = '⚡ PHÂN TÍCH SÓNG ÂM & XUẤT XML NGAY';
      if (st.result) applySyncResultInstant(st.result);
    }
  } catch (e) {}
}

function applySyncResultInstant(r) {
  document.getElementById('kpiSynced').innerText = `${r.synced_count} / ${r.total_count}`;
  document.getElementById('kpiTracks').innerText = `${r.v_tracks.length}V • ${r.a_tracks.length}A`;
  document.getElementById('kpiTrimmed').innerText = `${r.trimmed_count} điểm`;
  document.getElementById('kpiTimeLbl').innerText = 'THỜI GIAN THỰC TẾ';
  document.getElementById('kpiTimeVal').innerText = `${r.actual_time_sec.toFixed(2)} giây`;
  document.getElementById('liveEtaBadge').innerText = `Xong trong ${r.actual_time_sec.toFixed(2)}s (Dự kiến: ${r.estimated_time_sec.toFixed(1)}s)`;
  document.getElementById('btnOpenDir').disabled = false;

  const toast = document.getElementById('toastPill');
  toast.innerText = `✓ Hoàn tất ${r.actual_time_sec.toFixed(2)}s • Đã xuất ${r.exported_files.join(' & ')}`;
  toast.style.display = 'inline-block';

  vTracks = r.v_tracks; aTracks = r.a_tracks; totalSec = r.total_sec; unsyncedSec = r.unsynced_sec;
  tlMode = 'synced';
  document.getElementById('btnReplay').disabled = false;

  snapAllClips();
  const chronoNote = r.chrono_count > 0 ? ` (${r.audio_synced_count} khớp âm + ${r.chrono_count} xếp theo giờ quay)` : '';
  setBadge(`✓ ĐÃ ĐỒNG BỘ ${r.synced_count}/${r.total_count} CLIP TRONG ${r.actual_time_sec.toFixed(2)}s`, '#DCFCE7', '#065F46');
  document.getElementById('inspectorText').innerText =
    `✅ Hoàn tất${chronoNote}! Đã xuất ${r.exported_files.join(' & ')} ngay trong thư mục gốc.`;
  drawTimeline();
}

async function openExportDir() { await apiCall('/api/open_export_dir', {}); }

async function toggleLogModal(show) {
  const m = document.getElementById('logModal');
  if (show) {
    try {
      const st = await apiCall('/api/status');
      if (st.logs && st.logs.length) document.getElementById('logPre').innerText = st.logs.join('\n');
    } catch (e) {}
    m.style.display = 'flex';
  } else m.style.display = 'none';
}

function setBadge(text, bg, color) {
  const b = document.getElementById('tlBadge');
  b.innerText = text; b.style.background = bg; b.style.color = color; b.style.borderColor = color + '44';
}

function stopAnim() { if (animReq) cancelAnimationFrame(animReq); animReq = null; isAnimating = false; }

function snapAllClips() {
  [...vTracks, ...aTracks].forEach(tr => tr.clips.forEach(c => {
    c.cur_s = c.target_s; c.cur_e = c.target_e; c.state = 'locked';
  }));
}

function startQuickSlideAnimation() {
  if (tlMode !== 'synced') return;
  stopAnim();
  [...vTracks, ...aTracks].forEach(tr => tr.clips.forEach(c => {
    if (c.is_master) { c.cur_s = c.target_s; c.cur_e = c.target_e; c.state = 'locked'; }
    else { c.cur_s = c.pre_s; c.cur_e = c.pre_e; c.state = 'sliding'; }
  }));
  animStartMs = performance.now(); isAnimating = true;
  animReq = requestAnimationFrame(tickQuickAnim);
}

function tickQuickAnim(now) {
  const u = Math.min(1, (now - animStartMs) / 760), ease = 1 - Math.pow(1 - u, 3);
  [...vTracks, ...aTracks].forEach(tr => tr.clips.forEach(c => {
    if (c.is_master) return;
    const len = c.target_e - c.target_s;
    c.cur_s = c.pre_s + (c.target_s - c.pre_s) * ease;
    c.cur_e = c.cur_s + len;
    c.state = u < 1 ? 'sliding' : 'locked';
  }));
  drawTimeline();
  if (u < 1) animReq = requestAnimationFrame(tickQuickAnim);
  else { isAnimating = false; snapAllClips(); drawTimeline(); }
}

function setZoom(val) {
  zoom = Math.max(1.0, Math.min(10.0, val));
  document.getElementById('zoomRange').value = zoom;
  document.getElementById('zoomLbl').innerText = zoom.toFixed(1) + 'x';
  clampPan(); drawTimeline();
}

function clampPan() {
  const rect = canvas.getBoundingClientRect();
  const availW = Math.max(120, rect.width - HEADER_W - 16);
  panPx = Math.max(0, Math.min(panPx, Math.max(0, availW * zoom - availW)));
  scrollY = Math.max(0, Math.min(scrollY, Math.max(0, contentH - rect.height)));
}

function drawTimeline() {
  const wrap = document.getElementById('canvasWrap'), rect = wrap.getBoundingClientRect();
  const dpr = window.devicePixelRatio || 1, W = Math.max(300, rect.width), H = Math.max(160, rect.height);
  if (canvas.width !== Math.floor(W * dpr) || canvas.height !== Math.floor(H * dpr)) {
    canvas.width = Math.floor(W * dpr); canvas.height = Math.floor(H * dpr);
  }
  ctx.save(); ctx.scale(dpr, dpr); ctx.clearRect(0, 0, W, H); hitBoxes = [];

  if (tlMode === 'empty') {
    ctx.fillStyle = '#475569'; ctx.font = '700 13.5px "Segoe UI", sans-serif'; ctx.textAlign = 'center';
    ctx.fillText('CHỌN THƯ MỤC ĐỂ XEM THỜI GIAN SYNC ƯỚC TÍNH & ĐỒNG BỘ', W / 2, H / 2 - 8);
    ctx.fillStyle = '#94A3B8'; ctx.font = '600 12px "Segoe UI", sans-serif';
    ctx.fillText('Hỗ trợ cả thư mục chia sẵn từng máy lẫn thư mục phẳng chứa chung tất cả file MP4 / MOV / WAV', W / 2, H / 2 + 15);
    ctx.restore(); return;
  }

  const hideScratch = document.getElementById('chkHideScratch').checked;
  const visV = [...vTracks].reverse(), visA = aTracks.filter(t => !(hideScratch && t.is_muted));
  const topPad = 8;
  contentH = topPad + visV.length * (ROW_H + ROW_GAP) + RULER_H + 8 + visA.length * (ROW_H + ROW_GAP) + 10;
  clampPan();

  ctx.save(); ctx.translate(0, -scrollY);
  const availW = Math.max(120, W - HEADER_W - 16), virtualW = availW * zoom;
  const secToX = (s) => HEADER_W + (s / Math.max(0.01, totalSec)) * virtualW - panPx;

  if (tlMode === 'synced' && unsyncedSec !== null) {
    const ux = Math.max(HEADER_W, secToX(unsyncedSec));
    if (ux < W) {
      ctx.fillStyle = '#FDF2F8'; ctx.fillRect(ux, 0, W - ux, Math.max(H, contentH));
      ctx.strokeStyle = '#F472B6'; ctx.setLineDash([4, 3]);
      ctx.beginPath(); ctx.moveTo(ux, 0); ctx.lineTo(ux, Math.max(H, contentH)); ctx.stroke(); ctx.setLineDash([]);
    }
  }

  const rawStep = totalSec / Math.max(4, (availW / 105) * zoom);
  const niceSteps = [0.5, 1, 2, 5, 10, 15, 30, 60, 120, 300, 600, 1800];
  const tickStep = niceSteps.find(s => s >= rawStep) || 1800, ticks = [];
  for (let t = 0; t <= totalSec + 1e-4; t += tickStep) {
    const tx = secToX(t);
    if (tx >= HEADER_W + 2 && tx <= W - 6) {
      ticks.push([tx, t]);
      ctx.strokeStyle = '#EEF2F7'; ctx.lineWidth = 1;
      ctx.beginPath(); ctx.moveTo(tx, 0); ctx.lineTo(tx, Math.max(H, contentH)); ctx.stroke();
    }
  }

  let y = topPad;
  visV.forEach(tr => { drawTrackLane(tr, y, W, secToX, true); y += ROW_H + ROW_GAP; });

  const ry1 = y + 1;
  ctx.fillStyle = '#F1F5F9'; ctx.fillRect(HEADER_W, ry1, W - HEADER_W, RULER_H);
  ctx.strokeStyle = '#E2E8F0'; ctx.strokeRect(HEADER_W, ry1, W - HEADER_W, RULER_H);
  ticks.forEach(([tx, tv]) => {
    ctx.strokeStyle = '#94A3B8';
    ctx.beginPath(); ctx.moveTo(tx, ry1); ctx.lineTo(tx, ry1 + 5); ctx.moveTo(tx, ry1 + RULER_H - 5); ctx.lineTo(tx, ry1 + RULER_H); ctx.stroke();
    if (tlMode === 'synced') {
      ctx.fillStyle = '#64748B'; ctx.font = '600 10px Consolas, monospace'; ctx.textAlign = 'left';
      ctx.fillText(formatTC(tv), tx + 4, ry1 + 16);
    }
  });

  y = ry1 + RULER_H + 6;
  visA.forEach(tr => { drawTrackLane(tr, y, W, secToX, false); y += ROW_H + ROW_GAP; });
  drawLeftHeaders(visV, visA, topPad, ry1, Math.max(H, contentH));
  ctx.restore();

  if (tlMode === 'synced' && !isAnimating && hoverX !== null && hoverX > HEADER_W) {
    const rel = (hoverX - HEADER_W) + panPx;
    if (rel >= 0 && rel <= virtualW) {
      const tSec = (rel / virtualW) * totalSec;
      ctx.strokeStyle = '#10B981'; ctx.lineWidth = 1.2; ctx.setLineDash([4, 3]);
      ctx.beginPath(); ctx.moveTo(hoverX, 0); ctx.lineTo(hoverX, H); ctx.stroke(); ctx.setLineDash([]);
      const bx = Math.min(W - 34, Math.max(HEADER_W + 34, hoverX));
      roundRect(ctx, bx - 30, 4, 60, 17, 5);
      ctx.fillStyle = '#DCFCE7'; ctx.fill(); ctx.strokeStyle = '#10B981'; ctx.stroke();
      ctx.fillStyle = '#065F46'; ctx.font = '700 10px Consolas, monospace'; ctx.textAlign = 'center';
      ctx.fillText(formatTC(tSec), bx, 16);
    }
  }
  ctx.restore();
}

function drawTrackLane(tr, y1, W, secToX, isVideo) {
  ctx.fillStyle = tr.is_muted ? '#F8FAFC' : '#FFFFFF';
  ctx.fillRect(HEADER_W + 1, y1, W - HEADER_W, ROW_H);
  ctx.strokeStyle = '#F1F5F9'; ctx.beginPath(); ctx.moveTo(HEADER_W, y1 + ROW_H); ctx.lineTo(W, y1 + ROW_H); ctx.stroke();

  tr.clips.forEach(clip => {
    const s = clip.cur_s !== undefined ? clip.cur_s : clip.target_s;
    const e = clip.cur_e !== undefined ? clip.cur_e : clip.target_e;
    const x1 = secToX(s), x2 = secToX(e);
    if (x2 < HEADER_W + 2 || x1 > W) return;

    const cx1 = Math.max(HEADER_W + 2, x1), cx2 = Math.min(W - 3, Math.max(cx1 + 5, x2));
    const cw = cx2 - cx1, ch = ROW_H - 4, cy = y1 + 2;
    const isSel = (selectedClip === clip), mutedLook = tr.is_muted && (clip.state || 'locked') === 'locked';
    const isChrono = clip.sync_method === 'chrono_time';

    const bg = mutedLook ? '#F1F5F9' : (isChrono ? '#F3E8FF' : tr.fill);
    const border = isSel ? '#1E293B' : (mutedLook ? '#94A3B8' : (isChrono ? '#9333EA' : tr.stroke));

    ctx.save();
    roundRect(ctx, cx1, cy, cw, ch, 7);
    ctx.fillStyle = bg; ctx.fill();
    ctx.lineWidth = isSel ? 2 : 1.2;
    if (mutedLook && !isSel) ctx.setLineDash([4, 3]);
    ctx.strokeStyle = border; ctx.stroke(); ctx.setLineDash([]);
    ctx.clip();

    if (isVideo) {
      ctx.fillStyle = isChrono ? '#E9D5FF' : tr.badge;
      ctx.fillRect(cx1, cy, cw, 7);
    } else {
      ctx.fillStyle = border; ctx.fillRect(cx1, cy, cw, 3);
    }

    const wf = clip.wf || [];
    if (wf.length && cw >= 10) {
      const nBars = Math.min(wf.length, Math.max(4, Math.floor(cw / 3.6)));
      const maxH = isVideo ? (ch - 13) : (ch - 10), baseY = cy + ch - 2, step = (cw - 4) / nBars;
      ctx.fillStyle = mutedLook ? '#CBD5E1' : tr.wave;
      for (let i = 0; i < nBars; i++) {
        const amp = wf[Math.min(wf.length - 1, Math.floor((i / nBars) * wf.length))];
        const bh = Math.max(2, amp * maxH);
        ctx.fillRect(cx1 + 2 + i * step, baseY - bh, Math.max(1.4, step * 0.62), bh);
      }
    }

    if (cw >= 38) {
      const tag = isChrono ? '🕒 ' : (clip.trimmed ? '✂ ' : '');
      ctx.fillStyle = mutedLook ? '#64748B' : (isChrono ? '#6B21A8' : tr.text);
      ctx.font = '700 10.5px "Segoe UI", sans-serif'; ctx.textAlign = 'left';
      ctx.fillText(tag + clip.name, cx1 + 6, cy + (isVideo ? 18 : 15));
    }
    ctx.restore();

    if (tlMode === 'synced') hitBoxes.push({ x1: cx1, y1: cy - scrollY, x2: cx2, y2: cy + ch - scrollY, clip });
  });
}

function drawLeftHeaders(visV, visA, topPad, ry1, totalH) {
  ctx.fillStyle = '#F8FAFC'; ctx.fillRect(0, 0, HEADER_W, totalH);
  ctx.strokeStyle = '#CBD5E1'; ctx.beginPath(); ctx.moveTo(HEADER_W, 0); ctx.lineTo(HEADER_W, totalH); ctx.stroke();
  ctx.fillStyle = '#F1F5F9'; ctx.fillRect(0, ry1, HEADER_W, RULER_H);
  ctx.strokeStyle = '#E2E8F0'; ctx.strokeRect(0, ry1, HEADER_W, RULER_H);
  ctx.fillStyle = '#64748B'; ctx.font = '800 9.5px "Segoe UI", sans-serif'; ctx.textAlign = 'left';
  ctx.fillText('HÌNH (V) ▲   │   ▼ TIẾNG (A)', 12, ry1 + 16);
