import os
import re
import sys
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
from scipy.signal import stft, fftconvolve
from scipy.ndimage import uniform_filter1d

try:
    import webview
    HAS_WEBVIEW = True
except Exception:
    webview = None
    HAS_WEBVIEW = False


# ==============================================================================
# 1. CẤU HÌNH HỆ THỐNG & LÕI DSP PLURALEYES 4 (v4.0 FAST REAL ENGINE)
# ==============================================================================
APP_VERSION = "v4.0 Fast STFT Graph Engine"
PREFS_FILE = Path.home() / ".audiosync_pro_v4_prefs.json"

RAW_SR = 8000
NPERSEG = 64
NOVERLAP = 48
HOP = NPERSEG - NOVERLAP          # 16 mẫu
FEAT_SR = RAW_SR // HOP           # 500 Hz (độ mịn 2ms = 1/8 frame ở 60fps)
PPRO_TICKS_PER_SEC = 254016000000

VIDEO_EXTS = {".mp4", ".mov", ".mxf", ".mkv", ".avi", ".mts", ".m2ts"}
AUDIO_EXTS = {".wav", ".mp3", ".m4a", ".aac", ".flac", ".aif", ".aiff"}
MEDIA_EXTS = VIDEO_EXTS | AUDIO_EXTS

DRIFT_CACHE_FOLDER = "_DriftFixed_Audio"
FP_CACHE_SUBDIR = ".spectral_cache_v4"
IGNORE_DIRS = {DRIFT_CACHE_FOLDER, FP_CACHE_SUBDIR, ".git", "__pycache__", "build", "dist"}

AUTO_GRAPH_MASTER = "__AUTO_GRAPH__"
WIN_NO_WINDOW = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0


def _resolve_bundled_bin(name: str) -> str:
    """Tự động tìm ffmpeg/ffprobe trong bản đóng gói .exe, thư mục cạnh file, PATH hoặc gói WinGet."""
    exe = f"{name}.exe" if sys.platform == "win32" else name
    if hasattr(sys, "_MEIPASS"):
        p = Path(sys._MEIPASS) / exe
        if p.is_file():
            return str(p)

    bases = [Path(sys.executable).resolve().parent] + ([Path(__file__).resolve().parent] if "__file__" in globals() else [])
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
# 2. TỰ ĐỘNG PHÁT HIỆN TRACK, ĐỌC WAV SIÊU TỐC & CACHE VÂN TAY PHỔ 3 BĂNG TẦN
# ==============================================================================
def strip_vn_accents(text: str) -> str:
    text = text.replace("đ", "d").replace("Đ", "D")
    nfkd = unicodedata.normalize("NFKD", text)
    return "".join(ch for ch in nfkd if not unicodedata.combining(ch))


def auto_discover_tracks(root_dir: Path) -> dict:
    """
    Hỗ trợ cả 2 kiểu thư mục giống PluralEyes 4:
    - Chia sẵn thư mục con theo máy (01_Mixer, 02_Mic_DJI, 03_Cam_A, 04_Cam_B...)
    - Thư mục phẳng chứa chung tất cả file -> Tự gom nhóm Track theo tiền tố thiết bị.
    """
    subdirs = sorted([d for d in root_dir.iterdir() if d.is_dir() and d.name not in IGNORE_DIRS and not d.name.startswith(".")])
    tracks = {}
    for d in subdirs:
        files = sorted(
            [f for f in d.rglob("*") if f.is_file() and f.suffix.lower() in MEDIA_EXTS and DRIFT_CACHE_FOLDER not in f.parts],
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
    s_idx = max(0, int(round(in_sec * FEAT_SR)))
    e_idx = len(rms_env) if out_sec is None else min(len(rms_env), max(s_idx + 1, int(round(out_sec * FEAT_SR))))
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


def _try_fast_native_wav_read(path: Path):
    """
    Đọc trực tiếp PCM WAV 16/24/32-bit bằng NumPy tốc độ >500 MB/s không cần gọi tiến trình ngoài.
    Trả về (meta_dict, mono_8khz_float32) hoặc (None, None) nếu là định dạng nén đặc biệt.
    """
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

            dur = n_frames / float(sr)
            meta = {
                "path": path,
                "mtime": st.st_mtime,
                "duration": dur,
                "has_video": False,
                "has_audio": True,
                "width": 1920,
                "height": 1080,
                "fps": 0.0,
                "channels": n_ch,
                "sample_rate": sr,
            }

            raw_bytes = wf.readframes(n_frames)
            if sw == 2:
                pcm = np.frombuffer(raw_bytes, dtype="<i2").astype(np.float32) / 32768.0
            elif sw == 4:
                pcm = np.frombuffer(raw_bytes, dtype="<i4").astype(np.float32) / 2147483648.0
            else:
                # 24-bit PCM little-endian
                u8 = np.frombuffer(raw_bytes, dtype=np.uint8).reshape(-1, 3)
                i32 = (u8[:, 0].astype(np.int32) | (u8[:, 1].astype(np.int32) << 8) | (u8[:, 2].astype(np.int32) << 16))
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
                x_old = np.linspace(0.0, 1.0, len(mono), endpoint=False)
                x_new = np.linspace(0.0, 1.0, target_len, endpoint=False)
                samples_8k = np.interp(x_new, x_old, mono).astype(np.float32)

            return meta, samples_8k
    except Exception:
        return None, None


def probe_media(path: Path) -> dict:
    st_stat = path.stat()
    info = {
        "path": path,
        "mtime": st_stat.st_mtime,
        "duration": 0.0,
        "has_video": False,
        "has_audio": False,
        "width": 1920,
        "height": 1080,
        "fps": 0.0,
        "channels": 2,
        "sample_rate": 48000,
    }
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


def compute_spectral_fingerprint_from_pcm(samples: np.ndarray):
    """
    Vân tay phổ 3 dải tần STFT @ 500Hz chuẩn PluralEyes 4:
      - Band 0 (250 - 750 Hz):   Giọng nói trầm / âm cơ bản
      - Band 1 (750 - 2125 Hz):  Formant lời thoại / tiếng trung
      - Band 2 (2125 - 3875 Hz): Phụ âm bật / tiếng vỗ tay / clapperboard
    """
    if samples is None or len(samples) < RAW_SR:
        return None, None

    _, _, zxx = stft(
        samples, fs=RAW_SR, nperseg=NPERSEG, noverlap=NOVERLAP,
        boundary="zeros", padded=True
    )
    mag = np.abs(zxx)
    if mag.shape[1] < FEAT_SR:
        return None, None

    bands = np.vstack([
        np.mean(mag[2:6, :], axis=0),
        np.mean(mag[6:17, :], axis=0),
        np.mean(mag[17:31, :], axis=0),
    ])

    p90 = np.percentile(bands, 90, axis=1, keepdims=True)
    scale = np.maximum(p90, np.max(bands, axis=1, keepdims=True) * 0.05) + 1e-7
    log_b = np.log1p((bands / scale) * 8.0)

    win_04s = max(5, int(0.4 * FEAT_SR))
    mod_zm = log_b - uniform_filter1d(log_b, size=win_04s, axis=1)

    sm = uniform_filter1d(log_b, size=6, axis=1)
    attack = np.pad(np.maximum(0.0, sm[:, 2:] - sm[:, :-2]), ((0, 0), (1, 1)), mode="edge")
    att_zm = attack - uniform_filter1d(attack, size=win_04s, axis=1)

    mod_std = np.std(mod_zm, axis=1, keepdims=True) + 1e-7
    att_std = np.std(att_zm, axis=1, keepdims=True) + 1e-7

    fp = (0.65 * (mod_zm / mod_std) + 0.85 * (att_zm / att_std)).astype(np.float32)
    broad_rms = np.mean(log_b, axis=0).astype(np.float32)
    return fp, broad_rms


def decode_and_fingerprint_cached(path: Path, cache_root: Path):
    """
    Giải mã âm thanh + trích xuất vân tay STFT có bộ nhớ đệm .npz trên ổ cứng:
    - Lần đầu: Đọc WAV trực tiếp hoặc gọi FFmpeg (-threads 1 chống nghẽn CPU đa luồng), lưu cache nhẹ.
    - Lần chạy sau: Nạp thẳng từ cache trong < 2ms/file!
    """
    st_stat = path.stat()
    sig_str = f"v4|{path.resolve()}|{st_stat.st_size}|{st_stat.st_mtime_ns}"
    key_hash = hashlib.sha1(sig_str.encode("utf-8")).hexdigest()[:20]
    cache_file = cache_root / f"{key_hash}.npz"

    if cache_file.is_file():
        try:
            with np.load(str(cache_file), allow_pickle=False) as npz:
                meta = json.loads(str(npz["meta_json"]))
                meta["path"] = path
                has_fp = bool(npz["has_fp"])
                fp = npz["fp"].astype(np.float32) if has_fp else None
                rms = npz["rms"].astype(np.float32) if has_fp else None
                return meta, fp, rms, True
        except Exception:
            pass

    # Thử đường cao tốc đọc WAV PCM gốc trước
    wav_meta, wav_pcm = _try_fast_native_wav_read(path)
    if wav_meta is not None:
        fp, rms = compute_spectral_fingerprint_from_pcm(wav_pcm)
        meta = wav_meta
    else:
        meta = probe_media(path)
        fp, rms = None, None
        if meta["has_audio"]:
            # Dùng -threads 1 cho từng worker để 8-12 tiến trình FFmpeg chạy song song cực nhanh không tranh chấp CPU
            cmd = [
                FFMPEG_BIN, "-v", "error", "-nostdin", "-threads", "1",
                "-i", str(path),
                "-vn", "-ac", "1", "-ar", str(RAW_SR),
                "-af", "highpass=f=180,lowpass=f=3850",
                "-f", "f32le", "pipe:1"
            ]
            proc = subprocess.run(
                cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                creationflags=WIN_NO_WINDOW
            )
            if proc.returncode == 0 and proc.stdout:
                samples = np.frombuffer(proc.stdout, dtype=np.float32)
                fp, rms = compute_spectral_fingerprint_from_pcm(samples)

    try:
        cache_root.mkdir(parents=True, exist_ok=True)
        meta_serializable = {k: v for k, v in meta.items() if k != "path"}
        if fp is not None and rms is not None:
            np.savez_compressed(
                str(cache_file),
                meta_json=json.dumps(meta_serializable),
                has_fp=True,
                fp=fp.astype(np.float16),
                rms=rms.astype(np.float16),
            )
        else:
            np.savez_compressed(
                str(cache_file),
                meta_json=json.dumps(meta_serializable),
                has_fp=False,
            )
    except Exception:
        pass

    return meta, fp, rms, False


# ==============================================================================
# 3. CHỈ MỤC TẦN SỐ RFFT, CÂN BẰNG PHƯƠNG SAI BIÊN & ĐỒNG BỘ ĐỒ THỊ PLURALEYES 4
# ==============================================================================
class SpectralReferenceIndex:
    """Tiền tính toán phổ RFFT 3 băng tần, đối chiếu hàng loạt clip chỉ bằng 1 phép IRFFT duy nhất."""
    def __init__(self, ref_fp: np.ndarray, max_qry_len: int):
        self.ref_fp = ref_fp
        self.n_len = ref_fp.shape[1]
        self.fft_len = next_fast_len(self.n_len + max(1, max_qry_len) - 1)
        self.ref_rfft = rfft(ref_fp.astype(np.float64), n=self.fft_len, axis=1)
        self.ref_csum = np.concatenate(([0.0], np.cumsum(np.sum(ref_fp.astype(np.float64) ** 2, axis=0))))
        self.mean_pwr = self.ref_csum[-1] / max(1, self.n_len)

    def match(self, qry_fp: np.ndarray, z_threshold: float = 7.5):
        l_len = qry_fp.shape[1]
        n_len = self.n_len
        if n_len < FEAT_SR or l_len < FEAT_SR:
            return None, 0.0, 0.0

        full_len = n_len + l_len - 1
        if full_len <= self.fft_len:
            q_rfft = rfft(qry_fp[:, ::-1].astype(np.float64), n=self.fft_len, axis=1)
            corr_total = irfft(np.sum(self.ref_rfft * q_rfft, axis=0), n=self.fft_len)[:full_len]
        else:
            f_len = next_fast_len(full_len)
            r_f = rfft(self.ref_fp.astype(np.float64), n=f_len, axis=1)
            q_f = rfft(qry_fp[:, ::-1].astype(np.float64), n=f_len, axis=1)
            corr_total = irfft(np.sum(r_f * q_f, axis=0), n=f_len)[:full_len]

        offsets = np.arange(full_len) - (l_len - 1)
        m_s = np.maximum(0, offsets)
        m_e = np.minimum(n_len, offsets + l_len)
        c_s = np.maximum(0, -offsets)
        c_e = np.minimum(l_len, n_len - offsets)
        ov_len = m_e - m_s

        shorter = min(n_len, l_len)
        min_ov = max(int(1.2 * FEAT_SR), min(int(4.0 * FEAT_SR), shorter // 2))
        c_csum = np.concatenate(([0.0], np.cumsum(np.sum(qry_fp.astype(np.float64) ** 2, axis=0))))
        m_energy = self.ref_csum[m_e] - self.ref_csum[m_s]
        c_energy = c_csum[c_e] - c_csum[c_s]
        mean_c_pwr = c_csum[-1] / max(1, l_len)

        valid = (
            (ov_len >= min_ov)
            & (m_energy >= 0.03 * self.mean_pwr * ov_len)
            & (c_energy >= 0.03 * mean_c_pwr * ov_len)
        )
        if not np.any(valid):
            return None, 0.0, 0.0

        denom = np.sqrt(np.maximum(1e-12, m_energy * c_energy))
        raw_ncc = np.clip(corr_total / denom, -1.0, 1.0)

        # Cân bằng phương sai ở vùng chồng lấp ngắn hai đầu biên để loại bỏ đỉnh giả ở mép file
        ref_ov = float(min(shorter, int(15.0 * FEAT_SR)))
        ov_weight = np.sqrt(np.minimum(1.0, ov_len / max(1.0, ref_ov)))
        ncc = np.where(valid, raw_ncc * ov_weight, -2.0)

        best_idx = int(np.argmax(ncc))
        best_ncc = float(raw_ncc[best_idx])
        best_weighted = float(ncc[best_idx])
        v_scores = ncc[valid]
        z_score = (best_weighted - float(np.mean(v_scores))) / (float(np.std(v_scores)) + 1e-9)

        # Kiểm tra tỷ lệ độc nhất của đỉnh chính so với đỉnh phụ thứ hai (ngoài vùng ±0.5s)
        masked = ncc.copy()
        guard = int(0.5 * FEAT_SR)
        masked[max(0, best_idx - guard):min(len(masked), best_idx + guard + 1)] = -2.0
        second_best = float(np.max(masked)) if np.any(masked > -1.5) else 0.0
        peak_ratio = best_weighted / max(1e-6, second_best) if second_best > 0 else 9.9

        ref_idx = float(best_idx)
        if 0 < best_idx < len(ncc) - 1 and valid[best_idx - 1] and valid[best_idx + 1]:
            y0, y1, y2 = float(ncc[best_idx - 1]), float(ncc[best_idx]), float(ncc[best_idx + 1])
            d = y0 - 2.0 * y1 + y2
            if abs(d) > 1e-12:
                ref_idx += float(np.clip(0.5 * (y0 - y2) / d, -1.0, 1.0))

        offset_sec = (float(offsets[best_idx]) + (ref_idx - float(best_idx))) / FEAT_SR
        is_synced = (z_score >= z_threshold) and (best_ncc >= 0.11) and (peak_ratio >= 1.22)
        return (offset_sec if is_synced else None), z_score, best_ncc


def match_clip_with_drift_ransac(ref_index: SpectralReferenceIndex, qry_fp: np.ndarray,
                                 qry_rms: np.ndarray, z_threshold: float,
                                 min_drift_dur_sec: float) -> dict:
    """So khớp vị trí dưới mẫu + hồi quy RANSAC đo Clock Drift (ppm) cho các clip dài."""
    q_dur = qry_fp.shape[1] / FEAT_SR
    r_dur = ref_index.n_len / FEAT_SR

    if q_dur < min_drift_dur_sec or r_dur < min_drift_dur_sec:
        off, z_sc, ncc = ref_index.match(qry_fp, z_threshold)
        return {
            "synced": off is not None,
            "offset_sec": off if off is not None else 0.0,
            "z_score": z_sc,
            "ncc": ncc,
            "drift_slope": 0.0,
            "total_windows": 1,
        }

    anchor_len = min(qry_fp.shape[1], int(60.0 * FEAT_SR))
    best_anchor = None
    for fr in (0.12, 0.38, 0.62, 0.86):
        s_idx = int(round(fr * max(0, qry_fp.shape[1] - anchor_len)))
        sub_fp = qry_fp[:, s_idx:s_idx + anchor_len]
        m_off, z_sc, ncc = ref_index.match(sub_fp, z_threshold)
        if m_off is not None:
            t_start = s_idx / FEAT_SR
            base_off = m_off - t_start
            t_center = t_start + 30.0
            if best_anchor is None or z_sc > best_anchor[0]:
                best_anchor = (z_sc, ncc, base_off, t_center)

    if best_anchor is None:
        off, z_sc, ncc = ref_index.match(qry_fp, z_threshold)
        return {
            "synced": off is not None,
            "offset_sec": off if off is not None else 0.0,
            "z_score": z_sc,
            "ncc": ncc,
            "drift_slope": 0.0,
            "total_windows": 1,
        }

    anchor_z, anchor_ncc, base_off, anchor_center = best_anchor
    win_sec = 45.0
    win_len = int(win_sec * FEAT_SR)
    if qry_fp.shape[1] < win_len * 2:
        return {
            "synced": True, "offset_sec": base_off, "z_score": anchor_z,
            "ncc": anchor_ncc, "drift_slope": 0.0, "total_windows": 1,
        }

    step_len = max(FEAT_SR, int(round(max(20.0, min(60.0, (q_dur - win_sec) / 40.0)) * FEAT_SR)))
    rms_med = float(np.median(qry_rms)) if qry_rms is not None else 1.0
    t_pts, off_pts, z_pts = [], [], []
    ref_fp = ref_index.ref_fp

    for c_s in range(0, qry_fp.shape[1] - win_len + 1, step_len):
        if qry_rms is not None and float(np.mean(qry_rms[c_s:c_s + win_len])) < 0.15 * rms_med:
            continue
        tau = c_s / FEAT_SR
        t_center = tau + win_sec * 0.5
        exp_r_s = int(round((base_off + tau) * FEAT_SR))
        margin = int(round((2.5 + 0.002 * abs(t_center - anchor_center)) * FEAT_SR))

        reg_s = max(0, exp_r_s - margin)
        reg_e = min(ref_fp.shape[1], exp_r_s + win_len + margin)
        if reg_e - reg_s < win_len + FEAT_SR:
            continue

        r_slice = ref_fp[:, reg_s:reg_e].astype(np.float64)
        w_slice = qry_fp[:, c_s:c_s + win_len].astype(np.float64)
        c_en = float(np.sum(w_slice ** 2))
        if c_en < 1e-6:
            continue

        corr = sum(fftconvolve(r_slice[b], w_slice[b, ::-1], mode="valid") for b in range(3))
        r_csum = np.concatenate(([0.0], np.cumsum(np.sum(r_slice ** 2, axis=0))))
        r_en = r_csum[win_len:] - r_csum[:-win_len]
        ncc_loc = corr / np.sqrt(np.maximum(1e-12, r_en * c_en))

        bk = int(np.argmax(ncc_loc))
        bn = float(ncc_loc[bk])
        lz = (bn - float(np.mean(ncc_loc))) / (float(np.std(ncc_loc)) + 1e-9)
        if lz >= 5.0 and bn >= 0.10:
            rk = float(bk)
            if 0 < bk < len(ncc_loc) - 1:
                y0, y1, y2 = float(ncc_loc[bk - 1]), float(ncc_loc[bk]), float(ncc_loc[bk + 1])
                d = y0 - 2.0 * y1 + y2
                if abs(d) > 1e-12:
                    rk += float(np.clip(0.5 * (y0 - y2) / d, -1.0, 1.0))
            t_pts.append(t_center)
            off_pts.append(((reg_s + rk) / FEAT_SR) - tau)
            z_pts.append(lz)

    if len(t_pts) >= 4 and (t_pts[-1] - t_pts[0]) >= 120.0:
        t_arr = np.array(t_pts, dtype=np.float64)
        o_arr = np.array(off_pts, dtype=np.float64)
        z_arr = np.array(z_pts, dtype=np.float64)
        span = float(t_arr[-1] - t_arr[0])

        best_mask, best_cnt = None, -1
        for i in range(len(t_arr) - 1):
            for j in range(i + 1, len(t_arr)):
                dt = float(t_arr[j] - t_arr[i])
                if dt < max(90.0, 0.25 * span):
                    continue
                slp = float(o_arr[j] - o_arr[i]) / dt
                if abs(slp) > 0.0025:
                    continue
                o0 = float(o_arr[i]) - slp * float(t_arr[i])
                mask = np.abs(o_arr - (o0 + slp * t_arr)) <= 0.016
                cnt = int(np.sum(mask))
                if cnt > best_cnt:
                    best_cnt = cnt
                    best_mask = mask

        if best_mask is not None and best_cnt >= max(4, int(0.4 * len(t_arr))):
            slp_ref, off0_ref = np.polyfit(t_arr[best_mask], o_arr[best_mask], 1, w=np.maximum(1.0, z_arr[best_mask]))
            return {
                "synced": True,
                "offset_sec": float(off0_ref),
                "z_score": anchor_z,
                "ncc": anchor_ncc,
                "drift_slope": float(slp_ref),
                "total_windows": len(t_pts),
            }

    return {
        "synced": True,
        "offset_sec": base_off,
        "z_score": anchor_z,
        "ncc": anchor_ncc,
        "drift_slope": 0.0,
        "total_windows": len(t_pts),
    }


def solve_pluraleyes_graph_sync(clips: list, z_threshold: float,
                                min_drift_dur_sec: float, progress_cb=None) -> None:
    """
    Đồng bộ Đồ thị đa bối cảnh tốc độ cao (Bounded All-Pairs Maximum Spanning Tree):
    - Không cần chọn Master: Tự chọn các clip dài nhất làm Trụ cột phổ RFFT (Hubs).
    - Khóa chéo các góc máy trong cùng bối cảnh quay và tự động tách các bối cảnh (Scene 1, Scene 2...) theo giờ quay.
    - Giới hạn số lượng RFFT Hubs thông minh nên xử lý 100-300 clip chỉ trong vài giây, không bị treo ở B-Roll nhiễu.
    """
    audio_indices = [i for i, c in enumerate(clips) if c["fp"] is not None]
    if not audio_indices:
        for c in clips:
            c["synced"] = False
        return

    sorted_by_len = sorted(
        audio_indices,
        key=lambda i: (0 if not clips[i]["meta"]["has_video"] else 1, -clips[i]["fp"].shape[1])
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
    max_anchors = min(20, max(6, len(set(clips[i]["track"] for i in audio_indices)) * 4))

    for pos_u, u in enumerate(sorted_by_len):
        if anchors_used >= max_anchors:
            break
        if len({find_root(i) for i in audio_indices}) <= 1:
            break
        if deg[u] > 0 and clips[u]["meta"]["duration"] < 90.0:
            continue

        candidates_v = [
            v for v in sorted_by_len[pos_u + 1:]
            if clips[v]["track"] != clips[u]["track"] and find_root(v) != find_root(u)
        ]
        if not candidates_v:
            continue

        anchors_used += 1
        if progress_cb:
            progress_cb(anchors_used / float(max_anchors), f"Đang đối chiếu đồ thị sóng âm từ trục neo: {clips[u]['path'].name}")

        max_q = max(clips[v]["fp"].shape[1] for v in candidates_v)
        ref_idx = SpectralReferenceIndex(clips[u]["fp"], max_q)

        for v in candidates_v:
            if find_root(v) == find_root(u):
                continue
            # Nếu 2 file quay cách nhau > 3 tiếng đồng hồ trên thẻ nhớ, yêu cầu ngưỡng Z cao hơn để tránh nối nhầm 2 buổi
            mtime_gap = abs(clips[u]["meta"]["mtime"] - clips[v]["meta"]["mtime"])
            eff_z = max(z_threshold, 11.5) if mtime_gap > 10800 else z_threshold

            res = match_clip_with_drift_ransac(
                ref_idx, clips[v]["fp"], clips[v]["rms"],
                z_threshold=eff_z, min_drift_dur_sec=min_drift_dur_sec
            )
            if res["synced"]:
                edges.append((res["z_score"], u, v, res["offset_sec"], res["drift_slope"], res["total_windows"]))
                deg[u] += 1
                deg[v] += 1
                if res["z_score"] >= 10.0:
                    unite(u, v)

    # Giải Cây khung cực đại Kruskal (Maximum Spanning Tree)
    edges.sort(key=lambda e: -e[0])
    dsu_mst = {i: i for i in audio_indices}

    def mst_find(x):
        while dsu_mst[x] != x:
            dsu_mst[x] = dsu_mst[dsu_mst[x]]
            x = dsu_mst[x]
        return x

    adj = {i: [] for i in audio_indices}
    for z_sc, u, v, off_uv, slp_uv, n_win in edges:
        ru, rv = mst_find(u), mst_find(v)
        if ru != rv:
            dsu_mst[rv] = ru
            adj[u].append((v, +off_uv, +slp_uv, z_sc, n_win))
            adj[v].append((u, -off_uv, -slp_uv, z_sc, n_win))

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
        clips[start_node]["drift_slope"] = 0.0
        clips[start_node]["z_score"] = 99.9
        clips[start_node]["total_windows"] = 1
        clips[start_node]["is_master"] = True

        while q:
            curr = q.popleft()
            comp.append(curr)
            for nxt, d_off, d_slp, edge_z, n_win in adj[curr]:
                if nxt not in visited:
                    visited.add(nxt)
                    clips[nxt]["rel_offset"] = clips[curr]["rel_offset"] + d_off
                    clips[nxt]["drift_slope"] = clips[curr]["drift_slope"] + d_slp
                    clips[nxt]["z_score"] = edge_z
                    clips[nxt]["total_windows"] = n_win
                    clips[nxt]["is_master"] = False
                    q.append(nxt)
        components.append(comp)

    synced_comps = [
        comp for comp in components
        if len(comp) >= 2 or clips[comp[0]]["track"] == primary_track
    ]
    synced_comps.sort(key=lambda comp: min(clips[i]["meta"]["mtime"] for i in comp))

    scene_cursor = 0.0
    synced_set = set()
    for scene_idx, comp in enumerate(synced_comps, start=1):
        min_rel = min(clips[i]["rel_offset"] for i in comp)
        max_end = 0.0
        for i in comp:
            c = clips[i]
            c["synced"] = True
            c["scene"] = scene_idx
            c["timeline_sec"] = scene_cursor + (c["rel_offset"] - min_rel)
            max_end = max(max_end, c["timeline_sec"] + c["meta"]["duration"] * (1.0 + c["drift_slope"]))
            synced_set.add(i)
        scene_cursor = max_end + 2.5

    for idx, c in enumerate(clips):
        if idx not in synced_set:
            c["synced"] = False
            c["timeline_sec"] = 0.0
            c["drift_slope"] = 0.0


# ==============================================================================
# 4. BÙ CLOCK DRIFT, GỘP "1 MÁY = 1 TRACK" & XUẤT XML DUAL-NLE
# ==============================================================================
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

    smooth_rms = uniform_filter1d(clip_rms, size=max(3, FEAT_SR // 4)) if clip_rms is not None else None
    min_edge_f = int(round(8.0 * seq_exact_fps))
    min_gap_f = int(round(5.0 * seq_exact_fps))
    search_rad_sec = min(12.0, 0.35 / max(1e-6, abs(drift_slope) * seq_exact_fps))

    cut_frames = [0]
    for k in range(n_drifts):
        ideal_f = (k + 0.5) / abs(drift_slope)
        if ideal_f <= min_edge_f or ideal_f >= (seq_dur_frames - min_edge_f):
            continue
        chosen_f = int(round(ideal_f))
        if smooth_rms is not None and len(smooth_rms) > FEAT_SR:
            t_ideal = ideal_f / seq_exact_fps
            i_s = max(0, int(round((t_ideal - search_rad_sec) * FEAT_SR)))
            i_e = min(len(smooth_rms), int(round((t_ideal + search_rad_sec) * FEAT_SR)))
            if i_e - i_s > 5:
                quiet_idx = i_s + int(np.argmin(smooth_rms[i_s:i_e]))
                cand_f = int(round((quiet_idx / FEAT_SR) * seq_exact_fps))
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
    """Gộp gọn 1 Máy = Đúng 1 Track duy nhất bằng cách tự cắt khít mép chồng lấp."""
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
# 5. BACKEND QUẢN LÝ DỰ ÁN THẬT (100% REAL MODE — KHÔNG NẠP DEMO GIẢ LẬP)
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
            "drift_mode": "microcut",
            "min_drift_min": 5,
            "scratch_mode": "mute_and_disable",
            "z_thresh": 7.5,
        }
        self.is_running = False
        self.progress = 0.0
        self.status_text = "Sẵn sàng — Bấm 'Chọn thư mục...' hoặc 'PHÂN TÍCH & XUẤT XML NGAY'"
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
            # Giữ bật tiếng cho máy chính (hoặc máy Master nếu chọn cố định) để mở timeline lên luôn có âm thanh
            keep_name = self.master_folder if self.master_folder in self.folder_configs else None
            if not keep_name:
                v_ord, _ = self.compute_sorted_orders()
                keep_name = v_ord[0] if v_ord else next(iter(self.folder_configs.keys()))
            for fname, cfg in self.folder_configs.items():
                if cfg["role"] != "DRONE":
                    cfg["audio_state"] = "clean" if fname == keep_name else "mute"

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
                "$f.Description = 'Chon thu muc buoi quay (chua cac folder may quay / ghi am hoac file media)'; "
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

        # Nếu người dùng trỏ nhầm vào 1 thư mục máy lẻ (ví dụ Cam_A) nằm trong thư mục dự án cha có nhiều máy -> tự hỏi/nâng lên cha nếu cha có >=2 thư mục máy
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
            return {
                "ok": False,
                "error": "Không tìm thấy bất kỳ file Video (.MP4, .MOV, .MXF...) hay Audio (.WAV, .MP3...) nào trong thư mục này."
            }

        self.project_dir = str(p)
        self.tracks_files = discovered
        self.folder_configs.clear()
        for t_name, files in discovered.items():
            has_vid = any(f.suffix.lower() in VIDEO_EXTS for f in files)
            role, a_state = classify_device_folder(t_name, has_vid)
            self.folder_configs[t_name] = {
                "role": role,
                "audio_state": a_state,
                "has_video": has_vid,
                "count": len(files),
            }

        # Mặc định dùng Auto Graph Sync chuẩn PluralEyes 4 (không bắt chọn Master!)
        self.master_folder = AUTO_GRAPH_MASTER
        self.apply_no_external_audio_guard()
        self.last_result = None
        total_f = sum(c["count"] for c in self.folder_configs.values())
        self.set_progress(0.0, f"Đã nạp '{p.name}' ({len(self.folder_configs)} track, {total_f} file) — Bấm PHÂN TÍCH & XUẤT XML NGAY")
        self.add_log(f"Đã nạp dự án thật: {p} ({len(self.folder_configs)} track, {total_f} file)")
        return {"ok": True, "state": self.serialize_project_state()}

    def start_sync_job(self, blocking: bool = False) -> dict:
        if self.is_running:
            return {"ok": False, "error": "Đang chạy phân tích sóng âm, vui lòng đợi..."}
        if not self.project_dir or not Path(self.project_dir).is_dir() or not self.folder_configs:
            return {"ok": False, "need_folder": True, "error": "Chưa chọn thư mục buổi quay."}

        self._save_prefs()
        with self.lock:
            self.is_running = True
            self.progress = 0.02
            self.status_text = "Đang khởi động bộ phân tích phổ 3 băng tần STFT..."
            self.log_lines.clear()
            self.last_result = None

        if blocking:
            self._worker_sync()
            return {"ok": self.last_result is not None, "result": self.last_result}

        threading.Thread(target=self._worker_sync, daemon=True).start()
        return {"ok": True}

    def _worker_sync(self):
        try:
            proj = Path(self.project_dir)
            master_choice = self.master_folder
            nle_mode = self.settings.get("nle", "both")
            single_track_mode = (self.settings.get("track_layout", "single_track") == "single_track")
            drift_mode = self.settings.get("drift_mode", "microcut")
            scratch_mode = self.settings.get("scratch_mode", "mute_and_disable")
            min_drift_dur_sec = float(self.settings.get("min_drift_min", 5)) * 60.0
            z_th = float(self.settings.get("z_thresh", 7.5))
            fps_choice = self.settings.get("fps", "Auto")

            tracks_files = {k: v for k, v in self.tracks_files.items() if k in self.folder_configs and v}
            all_entries = [(t_name, fp) for t_name, flist in tracks_files.items() for fp in flist]
            total = len(all_entries)
            if total == 0:
                raise RuntimeError("Không có file media hợp lệ để phân tích.")

            cache_root = proj / DRIFT_CACHE_FOLDER / FP_CACHE_SUBDIR
            mode_str = "Auto Graph Sync (PluralEyes 4)" if master_choice == AUTO_GRAPH_MASTER else f"Master cố định ({master_choice})"
            self.add_log(f"=== PHÂN TÍCH SÓNG ÂM THẬT: {proj.name} ({total} file) | {mode_str} ===")

            clips_list = [None] * total
            done = 0
            cache_hits = 0

            def process_one(idx_item):
                idx, (t_name, fp) = idx_item
                m, spec_fp, rms_e, hit = decode_and_fingerprint_cached(fp, cache_root)
                return idx, t_name, fp, m, spec_fp, rms_e, hit

            workers = min(12, max(4, os.cpu_count() or 4))
            with ThreadPoolExecutor(max_workers=workers) as ex:
                futures = [ex.submit(process_one, (i, item)) for i, item in enumerate(all_entries)]
                for fut in as_completed(futures):
                    idx, t_name, fp, m, spec_fp, rms_e, hit = fut.result()
                    if hit:
                        cache_hits += 1
                    clips_list[idx] = {
                        "track": t_name,
                        "path": fp,
                        "orig_path": fp,
                        "meta": m,
                        "fp": spec_fp,
                        "rms": rms_e,
                    }
                    done += 1
                    tag_c = " [Cache]" if hit else ""
                    self.set_progress((done / total) * 0.52, f"Tách vân tay phổ STFT ({done}/{total}){tag_c}: {fp.name}")

            if cache_hits > 0:
                self.add_log(f"  [Tăng tốc Cache] Đã nạp tức thì {cache_hits}/{total} vân tay phổ từ bộ nhớ đệm.")

            # Ghi vị trí nối tiếp ban đầu trên thẻ nhớ (pre_start_sec)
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
            self.add_log(f"Chuẩn Sequence đích: {seq_w}x{seq_h} @ {fps_key} fps")

            # --- CHẠY ĐỒNG BỘ THEO CHẾ ĐỘ AUTO GRAPH SYNC HOẶC MASTER TRACK ---
            if master_choice == AUTO_GRAPH_MASTER or master_choice not in tracks_files:
                solve_pluraleyes_graph_sync(
                    clips_list,
                    z_threshold=z_th,
                    min_drift_dur_sec=min_drift_dur_sec,
                    progress_cb=lambda frac, msg: self.set_progress(0.52 + frac * 0.34, msg),
                )
            else:
                # Chế độ khóa cố định vào thư mục Master được chỉ định
                master_clips = [c for c in clips_list if c["track"] == master_choice]
                master_pieces = []
                cursor_samples = 0
                gap_samples = int(2.0 * FEAT_SR)

                for mc in master_clips:
                    m_fp = mc["fp"]
                    seg_samples = m_fp.shape[1] if m_fp is not None else max(1, int(mc["meta"]["duration"] * FEAT_SR))
                    mc["synced"] = True
                    mc["timeline_sec"] = cursor_samples / FEAT_SR
                    mc["drift_slope"] = 0.0
                    mc["z_score"] = 99.9
                    mc["total_windows"] = 1
                    mc["is_master"] = True
                    master_pieces.append(m_fp if m_fp is not None else np.zeros((3, seg_samples), dtype=np.float32))
                    master_pieces.append(np.zeros((3, gap_samples), dtype=np.float32))
                    cursor_samples += seg_samples + gap_samples

                full_master_fp = np.hstack(master_pieces)
                slave_clips = [c for c in clips_list if c["track"] != master_choice]
                max_q = max((c["fp"].shape[1] for c in slave_clips if c["fp"] is not None), default=FEAT_SR)
                ref_idx = SpectralReferenceIndex(full_master_fp, max_q)

                for s_i, sc in enumerate(slave_clips, start=1):
                    self.set_progress(0.52 + (s_i / max(1, len(slave_clips))) * 0.34, f"Đang đối chiếu STFT ({s_i}/{len(slave_clips)}): {sc['path'].name}")
                    if sc["fp"] is None:
                        sc["synced"] = False
                    else:
                        res = match_clip_with_drift_ransac(ref_idx, sc["fp"], sc["rms"], z_th, min_drift_dur_sec)
                        sc["synced"] = res["synced"]
                        sc["timeline_sec"] = res["offset_sec"] if res["synced"] else 0.0
                        sc["drift_slope"] = res["drift_slope"] if res["synced"] else 0.0
                        sc["z_score"] = res["z_score"]
                        sc["total_windows"] = res["total_windows"]
                        sc["is_master"] = False

                synced_offsets = [c["timeline_sec"] for c in clips_list if c.get("synced")]
                min_off = min(synced_offsets) if synced_offsets else 0.0
                if min_off < 0:
                    for c in clips_list:
                        if c.get("synced"):
                            c["timeline_sec"] -= min_off

            # --- BÙ CLOCK DRIFT, GỘP 1 MÁY = 1 TRACK & XUẤT BÁO CÁO + XML ---
            drift_wav_dir = proj / DRIFT_CACHE_FOLDER
            synced_by_track = {k: [] for k in tracks_files}
            unsynced_by_track = {k: [] for k in tracks_files}
            report_rows = []

            synced_clip_count = 0
            unsynced_clip_count = 0
            drift_fixed_count = 0

            for c in clips_list:
                t_name = c["track"]
                c_meta = c["meta"]
                cf = c["path"]
                if c.get("synced"):
                    synced_clip_count += 1
                    slope = c.get("drift_slope", 0.0)
                    ppm = slope * 1e6
                    drift_frames = slope * c_meta["duration"] * exact_fps
                    need_comp = (abs(drift_frames) >= 1.0) and (drift_mode != "report_only")
                    active_meta, applied_slope, drift_note = c_meta, 0.0, ""

                    if abs(slope) > 0.0:
                        dur_min = c_meta["duration"] / 60.0
                        if need_comp and not c_meta["has_video"]:
                            out_wav = drift_wav_dir / f"{cf.stem}_drift_{ppm:+.1f}ppm.wav"
                            self.set_progress(0.88, f"Đang bù Drift WAV 24-bit ({ppm:+.1f} ppm): {cf.name}")
                            if out_wav.is_file() or resample_audio_drift_wav(cf, out_wav, c_meta, slope):
                                active_meta = probe_media(out_wav)
                                drift_fixed_count += 1
                                drift_note = "WAV 24-bit"
                                self.add_log(f"  [DRIFT AUDIO] {t_name}/{cf.name} ({dur_min:.1f}p) | {ppm:+.1f} ppm -> WAV 24-bit")
                        elif need_comp and c_meta["has_video"]:
                            applied_slope = slope
                            drift_fixed_count += 1
                            drift_note = "Smart Micro-Cut" if drift_mode == "microcut" else "XML Time Remap"
                            self.add_log(f"  [DRIFT VIDEO] {t_name}/{cf.name} ({dur_min:.1f}p) | {ppm:+.1f} ppm -> {drift_note}")
                        else:
                            self.add_log(f"  [KHỚP] {t_name}/{cf.name} -> {c['timeline_sec']:+.3f}s | Drift: {ppm:+.1f} ppm")
                    else:
                        tag_z = "NEO GỐC" if c.get("is_master") else f"Z={c.get('z_score', 0.0):.1f}"
                        self.add_log(f"  [KHỚP] {t_name}/{cf.name} -> {c['timeline_sec']:+.3f}s ({tag_z})")

                    synced_by_track[t_name].append({
                        "path": cf,
                        "orig_path": cf,
                        "meta": active_meta,
                        "rms": c["rms"],
                        "offset_sec": c["timeline_sec"],
                        "pre_start_sec": c["pre_start_sec"],
                        "drift_slope": applied_slope,
                        "raw_ppm": ppm,
                        "drift_note": drift_note,
                        "z_score": c.get("z_score", 0.0),
                        "is_master": c.get("is_master", False),
                    })
                    report_rows.append({
                        "track": t_name,
                        "file": cf.name,
                        "synced": True,
                        "timeline_sec": round(float(c["timeline_sec"]), 4),
                        "z_score": round(float(c.get("z_score", 0.0)), 2),
                        "drift_ppm": round(float(ppm), 2),
                    })
                else:
                    unsynced_clip_count += 1
                    self.add_log(f"  [B-ROLL/CHƯA KHỚP] {t_name}/{cf.name} -> Xếp gọn cuối track {t_name}")
                    unsynced_by_track[t_name].append(c)
                    report_rows.append({"track": t_name, "file": cf.name, "synced": False})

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
                    st_f = max(0, int(round(c["offset_sec"] * exact_fps)))
                    seq_dur_f = max(1, int(round(c["meta"]["duration"] * exact_fps)))
                    slope = c.get("drift_slope", 0.0)
                    c_rms = c["rms"]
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
                    lanes_by_folder[t_name] = [single_lane] if single_lane else []
                else:
                    lanes_by_folder[t_name] = allocate_non_overlapping_lanes(frame_clips)

            v_order, a_order = self.compute_sorted_orders()
            unsynced_all = [u for fname in tracks_files.keys() for u in unsynced_by_track.get(fname, [])]
            unsynced_zone_start_frame = None
            tail_cursor = max_synced_frame + int(round(8.0 * exact_fps))

            if single_track_mode and unsynced_all:
                unsynced_zone_start_frame = max_synced_frame + int(round(4.0 * exact_fps))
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
                        u_rms = u["rms"]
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
                unsynced_zone_start_frame = max_synced_frame + int(round(4.0 * exact_fps))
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
                        "speed_pct": None, "is_unsynced": True,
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

            self.set_progress(0.95, "Đang ghi file Timeline XML & Báo cáo phân tích JSON...")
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

            report_json = proj / "Sync_Analysis_Report.json"
            report_json.write_text(json.dumps(report_rows, ensure_ascii=False, indent=2), encoding="utf-8")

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
# 6. GIAO DIỆN PASTEL BENTO TỐC ĐỘ CAO (KHÔNG DEMO GIẢ LẬP — HIỂN THỊ TỨC THÌ)
# ==============================================================================
PASTEL_BENTO_HTML = r"""<!DOCTYPE html>
<html lang="vi">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<title>AudioSync Pro v4.0 — PluralEyes STFT Graph Engine</title>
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
  .topbar { display: flex; align-items: center; justify-content: space-between; gap: 12px; }
  .brand { display: flex; align-items: center; gap: 10px; }
  .logo-pill {
    width: 34px; height: 34px; border-radius: 11px;
    background: linear-gradient(135deg, #4F46E5, #14B8A6);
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
    cursor: pointer; transition: all 0.14s ease; display: inline-flex; align-items: center; gap: 6px;
  }
  .btn:hover:not(:disabled) { background: #F1F5F9; border-color: var(--border-strong); color: var(--text); }
  .btn:disabled { opacity: 0.48; cursor: not-allowed; }
  .btn-mint { background: var(--mint-soft); color: var(--mint-text); border-color: #86EFAC; font-weight: 700; }
  .btn-mint:hover:not(:disabled) { background: #BBF7D0; }
  .btn-primary {
    background: linear-gradient(135deg, #4F46E5, #6366F1);
    color: #fff; border: none; font-weight: 700;
    box-shadow: 0 6px 16px rgba(79, 70, 229, 0.26);
  }
  .btn-primary:hover:not(:disabled) { background: linear-gradient(135deg, #4338CA, #4F46E5); color: #fff; }

  .bento-top { display: grid; grid-template-columns: 1.05fr 1.05fr; gap: 10px; }
  .bento-mid { display: grid; grid-template-columns: 1.48fr 0.85fr; gap: 10px; min-height: 175px; max-height: 196px; }
  .card {
    background: var(--card); border: 1px solid var(--border); border-radius: 16px;
    padding: 11px 14px; box-shadow: var(--shadow); display: flex; flex-direction: column; gap: 8px;
  }
  .card-hdr { display: flex; align-items: center; justify-content: space-between; gap: 8px; }
  .card-title { font-size: 11.5px; font-weight: 800; letter-spacing: 0.3px; color: var(--text); text-transform: uppercase; }
  .card-hint { font-size: 11px; color: var(--indigo); font-weight: 700; }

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
    border-radius: 8px; padding: 4px 8px; font-size: 11.5px; font-weight: 600; outline: none; cursor: pointer;
  }
  select:focus { border-color: var(--indigo); }

  .seg-group { display: flex; background: #F1F5F9; padding: 3px; border-radius: 10px; gap: 3px; }
  .seg-btn {
    flex: 1; border: none; background: transparent; color: var(--sub);
    padding: 5px 8px; border-radius: 8px; font-size: 11.5px; font-weight: 700;
    cursor: pointer; transition: all 0.14s ease; white-space: nowrap;
  }
  .seg-btn.active { background: var(--indigo); color: #fff; box-shadow: 0 2px 6px rgba(79, 70, 229, 0.25); }

  .device-list { flex: 1; overflow-y: auto; display: flex; flex-direction: column; gap: 5px; padding-right: 3px; }
  .device-empty { margin: auto; text-align: center; color: var(--muted); font-size: 12px; line-height: 1.55; }
  .dev-row {
    display: flex; align-items: center; gap: 8px;
    background: var(--card-soft); border: 1px solid var(--border);
    border-radius: 11px; padding: 5px 9px;
  }
  .dev-bar { width: 6px; height: 24px; border-radius: 4px; flex-shrink: 0; }
  .dev-name { font-weight: 700; font-size: 12px; color: var(--text); flex: 1; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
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
  .kpi-val { font-size: 15px; font-weight: 800; }
  .cta-wrap { margin-top: auto; display: flex; flex-direction: column; gap: 5px; }
  .status-line { font-size: 11px; color: var(--sub); white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
  .prog-track { height: 7px; background: #E2E8F0; border-radius: 99px; overflow: hidden; }
  .prog-fill { height: 100%; width: 0%; background: linear-gradient(90deg, #4F46E5, #14B8A6); transition: width 0.15s ease; }
  .btn-cta { width: 100%; justify-content: center; padding: 9px 14px; font-size: 13px; border-radius: 11px; }

  .timeline-card {
    flex: 1; min-height: 0; background: var(--card); border: 1px solid var(--border);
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

  .modal-backdrop {
    position: fixed; inset: 0; background: rgba(15, 23, 42, 0.35);
    backdrop-filter: blur(3px); display: none; align-items: center; justify-content: center; z-index: 50;
  }
  .modal-box {
    width: 780px; max-width: 92vw; height: 480px; background: #fff;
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
      <h1>AudioSync Pro v4</h1>
      <span class="tag-pill">STFT 3-BAND GRAPH ENGINE • 1 MÁY = 1 TRACK</span>
      <span id="toastPill" class="toast-pill"></span>
    </div>
    <div class="top-actions">
      <button id="btnOpenDir" class="btn btn-mint" disabled onclick="openExportDir()">📂 Mở thư mục chứa XML</button>
      <button class="btn" onclick="toggleLogModal(true)">📋 Nhật ký phân tích DSP</button>
    </div>
  </div>

  <!-- ROW 1: CARD 1 & CARD 2 -->
  <div class="bento-top">
    <div class="card">
      <div class="card-hdr">
        <span class="card-title">1. Thư mục buổi quay & Chế độ đồng bộ</span>
        <span id="folderSummary" class="card-hint">Hỗ trợ cả thư mục chia máy & thư mục phẳng</span>
      </div>
      <div class="folder-box">
        <span>📁</span>
        <input id="pathInput" class="folder-input" type="text" placeholder="Dán đường dẫn thư mục quay vào đây (Enter) hoặc bấm Chọn thư mục..." onkeydown="if(event.key==='Enter') loadFromInput()" />
        <button class="btn btn-primary" style="padding:5px 12px;" onclick="browseFolder()">Chọn thư mục...</button>
      </div>
      <div class="opt-row">
        <span class="opt-label">Chế độ mốc Sync:</span>
        <select id="masterSelect" style="min-width:235px;background:#EEF2FF;color:#4338CA;border-color:#C7D2FE;" onchange="onMasterChange()">
          <option value="__AUTO_GRAPH__">✨ Tự động Graph Sync (Chuẩn PluralEyes 4)</option>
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
        <span class="card-title">2. Phần mềm dựng đích & Tối ưu 1 Track</span>
        <span class="card-hint">Lưu Cache phổ siêu tốc (.npz)</span>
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
          <input id="zSlider" type="range" min="5" max="14" step="0.5" value="7.5" style="width:72px;accent-color:var(--indigo);" oninput="document.getElementById('zVal').innerText=parseFloat(this.value).toFixed(1);pushSettings();" />
          <span id="zVal" style="font-family:Consolas,monospace;font-weight:800;color:var(--indigo);width:28px;">7.5</span>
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

  <!-- ROW 2: CARD 3 (DEVICES) & CARD 4 (KPI + FAST RUN) -->
  <div class="bento-mid">
    <div class="card" style="min-height:0;">
      <div class="card-hdr">
        <span class="card-title">3. Danh sách Track thiết bị thật</span>
        <span style="font-size:11px;color:var(--muted);font-weight:600;">Bấm nhãn màu để đổi Vai trò • Gạt Giữ / Mute / Bỏ tiếng</span>
      </div>
      <div id="deviceList" class="device-list">
        <div class="device-empty">
          Chưa chọn thư mục quay.<br/>
          Bấm ngay nút <b>⚡ PHÂN TÍCH SÓNG ÂM & XUẤT XML NGAY</b> bên phải để chọn thư mục và chạy thẳng!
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
          <span class="kpi-lbl">TỔNG TRACK XUẤT</span>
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
        <div id="statusText" class="status-line">Sẵn sàng phân tích file thật (Không chạy Demo giả lập)</div>
        <div class="prog-track"><div id="progFill" class="prog-fill"></div></div>
        <button id="btnRunSync" class="btn btn-primary btn-cta" onclick="runRealSync()">⚡ PHÂN TÍCH SÓNG ÂM & XUẤT XML NGAY</button>
      </div>
    </div>
  </div>

  <!-- ROW 3: PASTEL TIMELINE -->
  <div class="timeline-card">
    <div class="card-hdr">
      <div style="display:flex;align-items:center;gap:10px;">
        <span class="card-title">4. Sơ đồ Timeline đã đồng bộ (Hiển thị tức thì)</span>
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
      <span id="inspectorText">💡 Chọn thư mục quay và bấm Phân Tích để xuất file _Resolve.xml & _Premiere.xml ngay trong thư mục gốc.</span>
      <span style="font-size:11px;color:var(--muted);white-space:nowrap;">Ctrl + Lăn chuột: Thu phóng • Kéo chuột: Trượt ngang</span>
    </div>
  </div>
</div>

<!-- LOG MODAL -->
<div id="logModal" class="modal-backdrop" onclick="if(event.target===this) toggleLogModal(false)">
  <div class="modal-box">
    <div class="card-hdr">
      <span class="card-title">Nhật ký kỹ thuật STFT 3-Band, Graph Sync & Clock Drift</span>
      <button class="btn" onclick="toggleLogModal(false)">Đóng ✕</button>
    </div>
    <pre id="logPre" class="log-pre">Chưa có nhật ký phân tích.</pre>
  </div>
</div>

<script>
const HEADER_W = 192;
const RULER_H = 26;
const ROW_H = 40;
const ROW_GAP = 6;

let appState = { nle: 'both', hasProject: false };
let tlMode = 'empty';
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

async function apiCall(path, body = null) {
  const opts = body ? { method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify(body) } : { method: 'GET' };
  const res = await fetch(path, opts);
  return await res.json();
}

async function initApp() {
  try {
    const st = await apiCall('/api/init');
    if (st && st.settings) applySettingsToInputs(st.settings);
    if (st && st.state && st.state.project_dir) {
      renderProjectState(st.state);
    }
  } catch (e) {}
  drawTimeline();
}

function applySettingsToInputs(s) {
  appState.nle = s.nle || 'both';
  document.querySelectorAll('#nleGroup .seg-btn').forEach(b => b.classList.toggle('active', b.dataset.val === appState.nle));
  document.getElementById('fpsSelect').value = s.fps || 'Auto';
  document.getElementById('layoutSelect').value = s.track_layout || 'single_track';
  document.getElementById('driftSelect').value = s.drift_mode || 'microcut';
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
    drift_mode: document.getElementById('driftSelect').value,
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
  document.getElementById('folderSummary').innerText = `${st.devices.length} nhóm thiết bị • ${st.total_clips} file thật`;
  document.getElementById('btnOpenDir').disabled = !st.can_open_export;

  const sel = document.getElementById('masterSelect');
  sel.innerHTML = '';
  const autoOpt = document.createElement('option');
  autoOpt.value = '__AUTO_GRAPH__';
  autoOpt.innerText = '✨ Tự động Graph Sync (Chuẩn PluralEyes 4)';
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
  document.getElementById('kpiDrift').innerText = '0 clip';
  document.getElementById('toastPill').style.display = 'none';
  document.getElementById('statusText').innerText = `Đã nạp '${st.project_name}' (${st.total_clips} file) — Bấm PHÂN TÍCH SÓNG ÂM & XUẤT XML NGAY`;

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
  tlMode = 'preview';
  totalSec = 100.0;
  unsyncedSec = null;
  vTracks = [];
  aTracks = [];
  const scratchMode = document.getElementById('scratchSelect').value;

  devices.filter(d => d.has_video).forEach((d, i) => {
    const n = Math.min(6, Math.max(1, d.count));
    const span = 88 / n;
    const clips = [];
    for (let b = 0; b < n; b++) {
      const s = 4 + b * span, e = s + span * 0.86;
      clips.push({ uid: i*10+b, name: `${d.folder} (${d.count} clip)`, folder: d.folder, track_code: `V${i+1}`, pre_s: s, pre_e: e, target_s: s, target_e: e, cur_s: s, cur_e: e, wf: [] });
    }
    vTracks.push({ code: `V${i+1}`, folder: d.folder, role_short: d.role_short, stroke: d.stroke, fill: d.fill, wave: d.wave, text: d.text, badge: d.badge, is_muted: false, clips });
  });

  devices.filter(d => d.audio_state !== 'strip' && !(d.audio_state === 'mute' && scratchMode === 'strip_scratch')).forEach((d, i) => {
    const n = d.role === 'MIXER' ? 1 : Math.min(6, Math.max(1, d.count));
    const span = 90 / n;
    const clips = [];
    for (let b = 0; b < n; b++) {
      const s = 3 + b * span, e = s + span * (n===1 ? 0.96 : 0.86);
      clips.push({ uid: 100+i*10+b, name: `${d.folder} (${d.count} file)`, folder: d.folder, track_code: `A${i+1}`, pre_s: s, pre_e: e, target_s: s, target_e: e, cur_s: s, cur_e: e, wf: [] });
    }
    aTracks.push({ code: `A${i+1}`, folder: d.folder, role_short: d.role_short, stroke: d.stroke, fill: d.fill, wave: d.wave, text: d.text, badge: d.badge, is_muted: d.audio_state === 'mute', clips });
  });

  setBadge('ĐÃ NẠP THƯ MỤC — SẴN SÀNG PHÂN TÍCH', '#EEF2FF', '#4F46E5');
  document.getElementById('btnReplay').disabled = true;
  document.getElementById('inspectorText').innerText = '✨ Cấu trúc 1 Máy = 1 Track đã sẵn sàng. Bấm nút PHÂN TÍCH SÓNG ÂM & XUẤT XML NGAY để chạy thuật toán STFT.';
  drawTimeline();
}

/* ==================== CHẠY PHÂN TÍCH THẬT TỐC ĐỘ CAO ==================== */
async function runRealSync() {
  const typedPath = document.getElementById('pathInput').value.trim();
  if (!appState.hasProject) {
    if (typedPath) {
      const ok = await loadFromInput();
      if (!ok) return;
    } else {
      const ok = await browseFolder();
      if (!ok) return;
    }
  }

  const resp = await apiCall('/api/start_sync', {});
  if (resp.need_folder) {
    const ok = await browseFolder();
    if (!ok) return;
    return runRealSync();
  }
  if (!resp.ok) { alert(resp.error); return; }

  document.getElementById('btnRunSync').disabled = true;
  document.getElementById('btnRunSync').innerText = '⏳ ĐANG PHÂN TÍCH PHỔ STFT & ĐỐI CHIẾU GRAPH SYNC...';
  setBadge('ĐANG PHÂN TÍCH SÓNG ÂM THẬT...', '#FEF3C7', '#B45309');

  if (pollTimer) clearInterval(pollTimer);
  pollTimer = setInterval(pollSyncStatus, 120);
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
      document.getElementById('btnRunSync').innerText = '⚡ PHÂN TÍCH SÓNG ÂM & XUẤT XML NGAY';

      if (st.result) {
        applySyncResultInstant(st.result);
      }
    }
  } catch (e) {}
}

function applySyncResultInstant(r) {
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

  // HIỂN THỊ TỨC THÌ 0ms (KHÔNG CHỜ HIỆU ỨNG DEMO!)
  snapAllClips();
  setBadge(`✓ ĐÃ KHỚP ${r.synced_count}/${r.total_count} CLIP (${r.resolution} @ ${r.fps_key}fps)`, '#DCFCE7', '#065F46');
  document.getElementById('inspectorText').innerText =
    `✅ Đã xuất ${r.exported_files.join(' & ')} ngay trong thư mục dự án! Bấm 'Mở thư mục chứa XML' ở góc trên để lấy file.`;
  drawTimeline();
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

/* ==================== TÙY CHỌN XEM LẠI CHUYỂN ĐỘNG NHANH (0.8 GIÂY) ==================== */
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

function startQuickSlideAnimation() {
  if (tlMode !== 'synced') return;
  stopAnim();
  [...vTracks, ...aTracks].forEach(tr => tr.clips.forEach(c => {
    if (c.is_master) {
      c.cur_s = c.target_s; c.cur_e = c.target_e; c.state = 'locked'; c.flash = 0;
    } else {
      c.cur_s = c.pre_s; c.cur_e = c.pre_e; c.state = 'sliding'; c.flash = 0;
    }
  }));
  animStartMs = performance.now();
  isAnimating = true;
  animReq = requestAnimationFrame(tickQuickAnim);
}

function tickQuickAnim(now) {
  const durMs = 780;
  const u = Math.min(1, (now - animStartMs) / durMs);
  const ease = 1 - Math.pow(1 - u, 3);

  [...vTracks, ...aTracks].forEach(tr => tr.clips.forEach(c => {
    if (c.is_master) return;
    const len = c.target_e - c.target_s;
    c.cur_s = c.pre_s + (c.target_s - c.pre_s) * ease;
    c.cur_e = c.cur_s + len;
    c.state = u < 1 ? 'sliding' : 'locked';
    c.flash = u >= 0.85 ? (1 - u) * 5 : 0;
  }));

  drawTimeline();
  if (u < 1) {
    animReq = requestAnimationFrame(tickQuickAnim);
  } else {
    isAnimating = false;
    snapAllClips();
    drawTimeline();
  }
}

/* ==================== VẼ RETINA CANVAS TIMELINE ==================== */
function setZoom(val) {
  zoom = Math.max(1.0, Math.min(10.0, val));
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
    ctx.fillStyle = '#475569';
    ctx.font = '700 13.5px "Segoe UI", sans-serif';
    ctx.textAlign = 'center';
    ctx.fillText('CHƯA CHỌN THƯ MỤC VIDEO / AUDIO CẦN ĐỒNG BỘ', W / 2, H / 2 - 8);
    ctx.fillStyle = '#94A3B8';
    ctx.font = '600 12px "Segoe UI", sans-serif';
    ctx.fillText('Bấm "Chọn thư mục..." ở Thẻ 1 hoặc bấm thẳng nút "⚡ PHÂN TÍCH SÓNG ÂM & XUẤT XML NGAY"', W / 2, H / 2 + 15);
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

  let y = topPad;
  visV.forEach(tr => {
    drawTrackLane(tr, y, W, secToX, true);
    y += ROW_H + ROW_GAP;
  });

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
  visA.forEach(tr => {
    drawTrackLane(tr, y, W, secToX, false);
    y += ROW_H + ROW_GAP;
  });

  drawLeftHeaders(visV, visA, topPad, ry1, Math.max(H, contentH));
  ctx.restore();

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

function drawTrackLane(tr, y1, W, secToX, isVideo) {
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
    const isSel = (selectedClip === clip);
    const mutedLook = tr.is_muted && st === 'locked';

    const bg = mutedLook ? '#F1F5F9' : tr.fill;
    const border = isSel ? '#1E293B' : (mutedLook ? '#94A3B8' : tr.stroke);

    ctx.save();
    roundRect(ctx, cx1, cy, cw, ch, 7);
    ctx.fillStyle = bg;
    ctx.fill();
    ctx.lineWidth = (isSel || st === 'sliding') ? 2 : 1.2;
    if (mutedLook && !isSel) ctx.setLineDash([4, 3]);
    ctx.strokeStyle = border;
    ctx.stroke();
    ctx.setLineDash([]);
    ctx.clip();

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

    const wf = clip.wf || [];
    if (wf.length && cw >= 10) {
      const nBars = Math.min(wf.length, Math.max(4, Math.floor(cw / 3.6)));
      const maxH = isVideo ? (ch - 13) : (ch - 10);
      const baseY = cy + ch - 2;
      const step = (cw - 4) / nBars;
      ctx.fillStyle = mutedLook ? '#CBD5E1' : tr.wave;
      for (let i = 0; i < nBars; i++) {
        const amp = wf[Math.min(wf.length - 1, Math.floor((i / nBars) * wf.length))];
        const bh = Math.max(2, amp * maxH);
        const bx = cx1 + 2 + i * step;
        ctx.fillRect(bx, baseY - bh, Math.max(1.4, step * 0.62), bh);
      }
    }

    if (cw >= 38) {
      const label = (clip.trimmed ? '✂ Khít • ' : '') + clip.name;
      ctx.fillStyle = mutedLook ? '#64748B' : tr.text;
      ctx.font = '700 10.5px "Segoe UI", sans-serif';
      ctx.textAlign = 'left';
      ctx.fillText(label, cx1 + 6, cy + (isVideo ? 18 : 15));
    }
    ctx.restore();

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
  const zTxt = c.is_master ? 'Trục neo gốc (Anchor)' : (c.is_unsynced ? 'B-Roll xếp cuối Track' : `Z-Score: ${c.z_score}`);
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
# 7. LOCAL HTTP SERVER, CLI HEADLESS FAST-MODE & CỬA SỔ WEBVIEW2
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
            for k in ("nle", "fps", "track_layout", "drift_mode", "scratch_mode", "z_thresh"):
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
    """Chế độ chạy thẳng bằng dòng lệnh siêu tốc không mở giao diện khi truyền đường dẫn thư mục."""
    print(f"=== AudioSync Pro {APP_VERSION} (CLI Direct Mode) ===")
    loaded = BACKEND.load_project_path(folder_arg)
    if not loaded.get("ok"):
        print("LỖI:", loaded.get("error"))
        sys.exit(1)

    res = BACKEND.start_sync_job(blocking=True)
    for ln in BACKEND.log_lines:
        print(ln)
    if not res.get("ok"):
        print("LỖI:", BACKEND.status_text)
        sys.exit(1)
    print("\n" + BACKEND.status_text)


def main():
    if len(sys.argv) > 1 and Path(sys.argv[1]).exists():
        run_cli_headless(sys.argv[1])
        return

    port = start_local_server()
    app_url = f"http://127.0.0.1:{port}/"
    win_title = f"AudioSync Pro {APP_VERSION} — PluralEyes 4 Graph Sync (DaVinci Resolve & Premiere Pro)"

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
