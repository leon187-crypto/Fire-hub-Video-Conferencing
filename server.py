import asyncio
import base64
import hashlib
import hmac
import io
import json
import mimetypes
import os
import re
import secrets
import shutil
import sqlite3
import string
import subprocess
import sys
import time
import zipfile
from datetime import datetime, timedelta, timezone
from pathlib import Path
from urllib.error import HTTPError
from urllib.parse import quote, unquote, urlencode, urlsplit
from urllib.request import Request as UrlRequest, urlopen

from fastapi import FastAPI, HTTPException, Request, Response, WebSocket, WebSocketDisconnect
from fastapi.middleware.gzip import GZipMiddleware
from fastapi.responses import FileResponse, HTMLResponse, RedirectResponse, StreamingResponse
from livekit import api as lk_api
from pydantic import BaseModel

DEBUG_MODE = os.getenv("DEBUG", "0") == "1"
app = FastAPI(
    docs_url="/docs" if DEBUG_MODE else None,
    redoc_url="/redoc" if DEBUG_MODE else None,
    openapi_url="/openapi.json" if DEBUG_MODE else None,
)
app.add_middleware(GZipMiddleware, minimum_size=1000)

BASE_DIR = Path(__file__).parent
DB_PATH = Path(os.getenv("DB_PATH", str(BASE_DIR / "meetings.db")))
RECORDINGS_DIR = Path(os.getenv("RECORDINGS_DIR", str(BASE_DIR / "recordings")))
CHAT_UPLOADS_DIR = Path(os.getenv("CHAT_UPLOADS_DIR", str(BASE_DIR / "chat_uploads")))
MARKER_EXE_PATH = BASE_DIR / "host_marker.exe"
MARKER_INSTALLER_EXE_PATH = BASE_DIR / "FireHub-Marker-Setup.exe"
DB_PATH.parent.mkdir(parents=True, exist_ok=True)
RECORDINGS_DIR.mkdir(parents=True, exist_ok=True)
CHAT_UPLOADS_DIR.mkdir(parents=True, exist_ok=True)

MAX_USERS_PER_ROOM = 5000
MAX_WAITING_PER_ROOM = 500
MAX_SUB_ROOMS = 20
MAX_WB_STROKES = 2500
MAX_QA_ITEMS = 300
MAX_CHAT_FILE_BYTES = 25 * 1024 * 1024
MAX_CHAT_FILES_PER_ROOM = 100
MAX_CHAT_ROOM_BYTES = 250 * 1024 * 1024
MAX_RECORDING_BYTES = 250 * 1024 * 1024
MAX_WS_MSG_BYTES = 220_000
MAX_AVATAR_B64_LEN = 180_000
WS_OUTBOUND_QUEUE_MAX = 160

# Zoom-style meeting link expiration & recovery rules
SCHEDULED_EXPIRY_DAYS = 30
RECURRING_PMI_EXPIRY_DAYS = 365
DELETED_RECOVERY_DAYS = 7
INSTANT_END_GRACE_SEC = 10

# Scale optimizations for 1,000-5,000 users & shared Wi-Fi networks
LARGE_MODE_MEMBER_CAP = 100
BATCH_BROADCAST_THRESHOLD = 100
BATCH_BROADCAST_INTERVAL_SEC = 1.5
OAUTH_RATE_LIMIT_PER_IP = 300
AUTH_RATE_LIMIT_PER_IP = 200
AUTH_RATE_LIMIT_PER_EMAIL = 15

VALID_SESSION_FORMATS = {"regular", "large", "webinar", "event"}
VALID_RECURRENCES = {"none", "daily", "weekly", "monthly"}

SAFE_INLINE_MIME = {"image/png", "image/jpeg", "image/gif", "image/webp", "application/pdf"}
SAFE_AVATAR_MIME = {
    "data:image/png;base64,": "image/png",
    "data:image/jpeg;base64,": "image/jpeg",
    "data:image/webp;base64,": "image/webp",
    "data:image/gif;base64,": "image/gif",
}
SAFE_ID_RE = re.compile(r"^[a-zA-Z0-9_.-]{3,64}$")
BASE64_BODY_RE = re.compile(r"^[A-Za-z0-9+/=]+$")
BLOCKED_EXTS = {".exe", ".bat", ".cmd", ".sh", ".msi", ".ps1", ".vbs", ".scr", ".com", ".hta", ".html", ".htm", ".svg"}

CSP_POLICY = (
    "default-src 'self'; "
    "script-src 'self' 'unsafe-inline' 'wasm-unsafe-eval' blob: https://cdn.jsdelivr.net; "
    "style-src 'self' 'unsafe-inline'; "
    "img-src 'self' data: blob:; "
    "media-src 'self' blob: data:; "
    "worker-src 'self' blob:; "
    "connect-src 'self' ws: wss: https://*.livekit.cloud https://cdn.jsdelivr.net https://huggingface.co https://*.huggingface.co https://*.hf.co; "
    "object-src 'none'; "
    "base-uri 'self'; "
    "frame-ancestors 'none'"
)

LIVEKIT_URL = os.getenv("LIVEKIT_URL", "ws://localhost:7880")
LIVEKIT_API_KEY = os.getenv("LIVEKIT_API_KEY", "devkey")
LIVEKIT_API_SECRET = os.getenv("LIVEKIT_API_SECRET", "secret")

EMAIL_RE = re.compile(r"^[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}$")
SESSION_COOKIE_NAME = "fh_session"
SESSION_MAX_AGE = 60 * 60 * 24 * 14  # 14 days


def _load_session_secret() -> bytes:
    env_sec = os.getenv("SESSION_SECRET", "").strip()
    if env_sec:
        return env_sec.encode("utf-8")
    sec_file = DB_PATH.parent / ".session_secret"
    try:
        if sec_file.exists():
            data = sec_file.read_text(encoding="utf-8").strip()
            if len(data) >= 32:
                return data.encode("utf-8")
        gen = secrets.token_urlsafe(48)
        sec_file.write_text(gen, encoding="utf-8")
        return gen.encode("utf-8")
    except Exception:
        return secrets.token_bytes(32)


SESSION_SECRET = _load_session_secret()


def _hash_password(password: str) -> str:
    salt = os.urandom(16)
    dk = hashlib.scrypt(password.encode("utf-8"), salt=salt, n=16384, r=8, p=1, dklen=32)
    return f"{salt.hex()}${dk.hex()}"


def _verify_password(password: str, stored: str) -> bool:
    try:
        salt_hex, hash_hex = stored.split("$", 1)
        salt = bytes.fromhex(salt_hex)
        expected = bytes.fromhex(hash_hex)
        actual = hashlib.scrypt(password.encode("utf-8"), salt=salt, n=16384, r=8, p=1, dklen=32)
        return secrets.compare_digest(actual, expected)
    except Exception:
        return False


def create_session_token(user_id: str, email: str, name: str) -> str:
    payload = {
        "uid": user_id,
        "email": email,
        "name": name,
        "exp": int(time.time()) + SESSION_MAX_AGE,
    }
    b64 = base64.urlsafe_b64encode(json.dumps(payload, separators=(",", ":")).encode("utf-8")).decode("ascii").rstrip("=")
    sig = hmac.new(SESSION_SECRET, b64.encode("ascii"), hashlib.sha256).hexdigest()
    return f"{b64}.{sig}"


def verify_session_token(token: str) -> dict | None:
    if not token or "." not in token:
        return None
    try:
        b64, sig = token.rsplit(".", 1)
        expected_sig = hmac.new(SESSION_SECRET, b64.encode("ascii"), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(sig, expected_sig):
            return None
        padded = b64 + "=" * (-len(b64) % 4)
        payload = json.loads(base64.urlsafe_b64decode(padded.encode("ascii")).decode("utf-8"))
        if int(payload.get("exp", 0)) < int(time.time()):
            return None
        if not payload.get("uid") or not payload.get("email"):
            return None
        return payload
    except Exception:
        return None


def get_request_user(request: Request) -> dict | None:
    return verify_session_token(request.cookies.get(SESSION_COOKIE_NAME, ""))


def require_request_user(request: Request) -> dict:
    user = get_request_user(request)
    if not user:
        raise HTTPException(status_code=401, detail="Please sign in with your email first.")
    return user


def _is_https_request(request: Request) -> bool:
    xfp = (request.headers.get("x-forwarded-proto") or "").split(",")[0].strip().lower()
    return xfp == "https" or request.url.scheme == "https"


rooms: dict[str, dict[str, dict]] = {}
waiting_rooms: dict[str, dict[str, dict]] = {}
room_meta: dict[str, dict] = {}
rate_buckets: dict[str, list[float]] = {}
instant_expire_tasks: dict[str, asyncio.Task] = {}


def get_client_ip(request: Request) -> str:
    fwd = (request.headers.get("x-forwarded-for") or "").split(",")[0].strip()
    if fwd:
        return fwd[:64]
    return (request.client.host if request.client else "unknown")[:64]


def check_rate_limit(key: str, max_hits: int, window_sec: float):
    now = time.monotonic()
    hits = [t for t in rate_buckets.get(key, []) if now - t < window_sec]
    if len(hits) >= max_hits:
        rate_buckets[key] = hits
        raise HTTPException(status_code=429, detail="Too many requests. Please slow down.")
    hits.append(now)
    rate_buckets[key] = hits
    if len(rate_buckets) > 5000:
        for k in list(rate_buckets.keys())[:1000]:
            if not rate_buckets[k] or now - rate_buckets[k][-1] > window_sec:
                rate_buckets.pop(k, None)


def validate_safe_id(val: str, label: str = "ID") -> str:
    if not val or ".." in val or not SAFE_ID_RE.match(val):
        raise HTTPException(status_code=400, detail=f"Invalid {label}.")
    return val


@app.middleware("http")
async def add_security_headers(request: Request, call_next):
    response = await call_next(request)
    response.headers.setdefault("X-Content-Type-Options", "nosniff")
    response.headers.setdefault("X-Frame-Options", "DENY")
    response.headers.setdefault("Referrer-Policy", "strict-origin-when-cross-origin")
    response.headers.setdefault("Permissions-Policy", "camera=(self), microphone=(self), display-capture=(self), fullscreen=(self)")
    response.headers.setdefault("Content-Security-Policy", CSP_POLICY)
    if _is_https_request(request):
        response.headers.setdefault("Strict-Transport-Security", "max-age=31536000; includeSubDomains")
    return response


HTML_CONTENT = r"""<!DOCTYPE html>
<html lang="en" data-theme="dark">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0, viewport-fit=cover" />
  <meta http-equiv="Cache-Control" content="no-store, no-cache, must-revalidate" />
  <title>Fire-Hub Video Conference</title>
  <link rel="icon" type="image/png" sizes="64x64" href="/favicon.png?v=3" />
  <link rel="icon" type="image/png" sizes="192x192" href="/favicon.png?v=3" />
  <link rel="apple-touch-icon" href="/favicon.png?v=3" />
  <script src="https://cdn.jsdelivr.net/npm/livekit-client/dist/livekit-client.umd.min.js"></script>
  <script src="https://cdn.jsdelivr.net/gh/yusitnikov/fix-webm-duration/fix-webm-duration.js"></script>
  <script src="https://cdn.jsdelivr.net/npm/@mediapipe/selfie_segmentation/selfie_segmentation.js" crossorigin="anonymous"></script>
  <style>
    :root {
      color-scheme: dark;
      --bg-page: #202124; --bg-surface: #3c4043; --bg-surface-2: #202124; --bg-input: #2d2e30;
      --bg-stage: #202124; --bg-drawer: #292a2d; --bg-banner: #303134; --bg-pill: #3c4043;
      --bg-react: #303134; --bg-react-hover: #43464b; --bg-mobile-bar: #202124;
      --border: #3c4043; --border-strong: #5f6368; --text-main: #e8eaed; --text-heading: #e8eaed;
      --text-muted: #9aa0a6; --text-dim: #80868b; --btn-sec-bg: #3c4043; --btn-sec-text: #e8eaed;
      --link-color: #8ab4f8; --overlay-bg: rgba(32, 33, 36, 0.92); --msg-bg: #3c4043; --msg-text: #e8eaed;
      --dm-bg: #3f2d56; --tab-active-bg: #35373b; --timer-bg: #2d2e30; --timer-text: #8ab4f8;
      --wait-box-bg: #382c17; --wait-box-text: #fde68a;
    }
    :root[data-theme="light"] {
      color-scheme: light;
      --bg-page: #f8f9fa; --bg-surface: #ffffff; --bg-surface-2: #f1f3f4; --bg-input: #ffffff;
      --bg-stage: #f1f3f4; --bg-drawer: #ffffff; --bg-banner: #ffffff; --bg-pill: #e8eaed;
      --bg-react: #ffffff; --bg-react-hover: #e8eaed; --bg-mobile-bar: #f8f9fa;
      --border: #dadce0; --border-strong: #bdc1c6; --text-main: #202124; --text-heading: #202124;
      --text-muted: #5f6368; --text-dim: #80868b; --btn-sec-bg: #e8eaed; --btn-sec-text: #202124;
      --link-color: #1a73e8; --overlay-bg: rgba(248, 249, 250, 0.94); --msg-bg: #e8eaed; --msg-text: #202124;
      --dm-bg: #f3e8ff; --tab-active-bg: #e8eaed; --timer-bg: #e8f0fe; --timer-text: #1a73e8;
      --wait-box-bg: #fef3c7; --wait-box-text: #92400e;
    }
    * { box-sizing: border-box; font-family: "Google Sans", Roboto, system-ui, -apple-system, sans-serif; }
    html { scroll-behavior: smooth; }
    html, body, #call-view { overscroll-behavior-y: contain; }
    body { margin: 0; background: var(--bg-page); color: var(--text-main); min-height: 100vh; min-height: 100dvh; display: flex; flex-direction: column; overflow-x: clip; }
    .hidden, .page-hidden { display: none !important; }
    .mobile-only { display: none !important; }
    #lobby-view { width: 100%; margin: 0; padding: 66px 0 3.5rem; display: flex; flex-direction: column; gap: 1.5rem; }
    #lobby-view > *:not(#lobby-bg):not(#site-nav) { position: relative; z-index: 1; }
    #hero-home, #lobby-home-sections, #direct-room-card, #event-hub-card { max-width: 960px; width: 100%; margin: 0 auto; padding: 0 1.25rem; scroll-margin-top: 78px; }
    #direct-room-card, #event-hub-card { width: calc(100% - 2.5rem); max-width: 920px; padding: 1.25rem; }
    #lobby-header:not(.auth-centered) .hero-only { display: none !important; }

    /* Smooth scroll-reveal animations */
    .reveal-section {
      opacity: 0;
      transform: translateY(20px);
      transition: opacity 0.6s cubic-bezier(0.22, 1, 0.36, 1), transform 0.6s cubic-bezier(0.22, 1, 0.36, 1);
      will-change: opacity, transform;
    }
    .reveal-section.is-visible {
      opacity: 1;
      transform: translateY(0);
    }
    @media (prefers-reduced-motion: reduce) {
      html { scroll-behavior: auto; }
      .reveal-section { opacity: 1; transform: none; transition: none; }
    }

    #lobby-bg {
      position: fixed; inset: 0; z-index: 0; pointer-events: none; overflow: hidden;
      transform: translateZ(0);
      will-change: transform;
      contain: strict;
      background:
        radial-gradient(circle at 38% 52%, rgba(0, 240, 255, 0.22) 0%, rgba(0, 180, 216, 0.08) 28%, transparent 56%),
        radial-gradient(circle at 82% 20%, rgba(6, 182, 212, 0.08) 0%, transparent 45%),
        linear-gradient(125deg, #060a0e 0%, #0a1117 52%, #070b0f 100%);
    }
    #lobby-bg svg { width: 100%; height: 100%; display: block; }
    #lobby-bg::after { content: ""; position: absolute; inset: 0; background: radial-gradient(ellipse at center, transparent 48%, rgba(3, 6, 9, 0.65) 100%); }
    #lobby-view .lobby-header h1 { color: #f1f5f9; text-shadow: 0 2px 18px rgba(0, 229, 255, 0.25); }
    :root:not([data-theme="light"]) #lobby-view .card,
    :root:not([data-theme="light"]) #lobby-view .profile-setup {
      background: rgba(12, 18, 24, 0.78);
      backdrop-filter: blur(16px);
      -webkit-backdrop-filter: blur(16px);
      border: 1px solid rgba(0, 238, 255, 0.16);
      box-shadow: 0 18px 48px rgba(0, 0, 0, 0.55), inset 0 1px 0 rgba(255, 255, 255, 0.05);
    }
    :root[data-theme="light"] #lobby-view .card,
    :root[data-theme="light"] #lobby-view .profile-setup {
      background: rgba(255, 255, 255, 0.9);
      backdrop-filter: blur(16px);
      -webkit-backdrop-filter: blur(16px);
      border-color: rgba(6, 182, 212, 0.35);
    }
    :root:not([data-theme="light"]) #lobby-view input[type="text"],
    :root:not([data-theme="light"]) #lobby-view input[type="email"],
    :root:not([data-theme="light"]) #lobby-view input[type="password"],
    :root:not([data-theme="light"]) #lobby-view input[type="datetime-local"],
    :root:not([data-theme="light"]) #lobby-view input[type="color"],
    :root:not([data-theme="light"]) #lobby-view select,
    :root:not([data-theme="light"]) #lobby-view textarea,
    :root:not([data-theme="light"]) #lobby-view .meeting-item,
    :root:not([data-theme="light"]) #lobby-view .oauth-pill-btn {
      background: rgba(16, 24, 33, 0.8);
      border-color: rgba(148, 163, 184, 0.22);
    }
    :root:not([data-theme="light"]) #lobby-view .oauth-pill-btn:hover:not(:disabled) {
      background: rgba(0, 229, 255, 0.1);
      border-color: rgba(0, 229, 255, 0.48);
    }
    #lobby-view input:focus, #lobby-view select:focus, #lobby-view textarea:focus {
      outline: none;
      border-color: #00e5ff;
      box-shadow: 0 0 0 2px rgba(0, 229, 255, 0.22);
    }
    #lobby-view button:not(.secondary):not(.danger):not(.active):not(.oauth-pill-btn):not(.nav-hamburger) {
      background: linear-gradient(135deg, #00f0ff 0%, #06b6d4 100%);
      color: #04131a;
      box-shadow: 0 6px 20px rgba(0, 229, 255, 0.28);
    }
    #lobby-view .link-box { border-color: #00e5ff; color: #67e8f9; }
    :root[data-theme="light"] #lobby-view .link-box { color: #0e7490; }
    #lobby-home-sections { display: grid; gap: 1.5rem; }
    #lobby-home-sections > * { min-width: 0; }
    .lobby-header { display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 1rem; }
    .lobby-header.auth-centered { justify-content: center; text-align: center; }
    .lobby-header h1 { margin: 0; font-size: 1.6rem; }
    .profile-setup { display: flex; align-items: center; gap: 0.85rem; background: var(--bg-drawer); border: 1px solid var(--border); padding: 0.65rem 0.9rem; border-radius: 14px; flex-wrap: wrap; }
    .avatar-circle { width: 52px; height: 52px; border-radius: 50%; background: #1a73e8; color: #fff; font-weight: 700; font-size: 1.15rem; display: flex; align-items: center; justify-content: center; overflow: hidden; flex-shrink: 0; border: 2px solid #8ab4f8; transition: box-shadow 0.15s ease, border-color 0.15s ease, transform 0.15s ease; }
    .avatar-circle img { width: 100%; height: 100%; object-fit: cover; display: block; }
    .avatar-circle.large { width: 82px; height: 82px; font-size: 1.7rem; }
    .video-tile .avatar-circle.large { width: clamp(56px, 30%, 140px); height: auto; aspect-ratio: 1 / 1; font-size: clamp(1rem, 2.5vw, 2.2rem); border-width: 2px; border-color: rgba(255,255,255,0.22); }
    .video-tile .avatar-circle.large.has-img,
    .video-tile .avatar-circle.large:has(img) { width: min(88cqh, 92cqw); height: min(88cqh, 92cqw); border-radius: 0; border: none; background: transparent; }
    .avatar-circle.small { width: 34px; height: 34px; font-size: 0.85rem; border-width: 1.5px; }
    .cards { display: grid; grid-template-columns: repeat(auto-fit, minmax(280px, 1fr)); gap: 1.25rem; }
    .card { background: var(--bg-drawer); border: 1px solid var(--border); border-radius: 14px; padding: 1.25rem; display: flex; flex-direction: column; gap: 0.85rem; min-width: 0; max-width: 100%; }
    .card h2 { margin: 0; font-size: 1.1rem; color: var(--text-heading); }
    label { font-size: 0.85rem; color: var(--text-muted); display: block; margin-bottom: 0.3rem; }
    input[type="text"], input[type="email"], input[type="password"], input[type="datetime-local"], select, textarea { width: 100%; padding: 0.6rem 0.75rem; border-radius: 8px; border: 1px solid var(--border-strong); background: var(--bg-input); color: var(--text-main); font-size: 0.95rem; }
    textarea { resize: vertical; font-family: inherit; line-height: 1.4; }
    input[type="datetime-local"] { cursor: pointer; }
    input[type="datetime-local"]::-webkit-calendar-picker-indicator { cursor: pointer; padding: 6px 10px; border-radius: 6px; background-color: #1a73e8; opacity: 1; transition: opacity 0.15s, transform 0.1s; }
    input[type="datetime-local"]::-webkit-calendar-picker-indicator:hover { opacity: 0.9; transform: scale(1.06); }
    :root[data-theme="light"] input[type="datetime-local"]::-webkit-calendar-picker-indicator { background-color: #e8f0fe; border: 1px solid #1a73e8; }
    .checkbox-row { display: flex; align-items: center; gap: 0.55rem; font-size: 0.88rem; color: var(--text-heading); cursor: pointer; margin: 0; }
    .checkbox-row input { width: auto; accent-color: #1a73e8; cursor: pointer; }
    button, .btn-link { padding: 0.55rem 0.9rem; border: none; border-radius: 8px; cursor: pointer; font-weight: 600; font-size: 0.88rem; background: #1a73e8; color: #fff; text-decoration: none; display: inline-flex; align-items: center; justify-content: center; gap: 5px; touch-action: manipulation; transition: opacity 0.15s, background 0.15s, transform 0.1s; }
    button:hover:not(:disabled), .btn-link:hover { opacity: 0.92; }
    button:disabled { opacity: 0.45; cursor: not-allowed; }
    button.danger { background: #ea4335; color: #fff; }
    button.secondary, .btn-link.secondary { background: var(--btn-sec-bg); color: var(--btn-sec-text); }
    button.active { background: #1e8e3e; color: #fff; }
    button.warning { background: #e37400; color: #fff; }
    .row { display: flex; gap: 0.5rem; flex-wrap: wrap; align-items: center; }
    .meeting-list { display: flex; flex-direction: column; gap: 0.75rem; min-width: 0; }
    .meeting-item { background: var(--bg-input); border: 1px solid var(--border); border-radius: 10px; padding: 0.9rem 1rem; display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 0.75rem; min-width: 0; max-width: 100%; }
    .meeting-item > .row { flex: 0 1 auto; max-width: 100%; }
    .meeting-item.is-expired { opacity: 0.82; border-color: rgba(234, 67, 53, 0.45); }
    .meeting-item.is-deleted { opacity: 0.88; border-color: rgba(245, 158, 11, 0.5); background: rgba(120, 53, 15, 0.12); }
    .exp-badge { display: inline-flex; align-items: center; gap: 4px; font-size: 0.71rem; font-weight: 700; padding: 2px 8px; border-radius: 999px; white-space: nowrap; flex-shrink: 0; }
    .exp-badge.valid { background: rgba(30, 142, 62, 0.2); color: #86efac; border: 1px solid rgba(34, 197, 94, 0.4); }
    .exp-badge.warn { background: rgba(217, 119, 6, 0.22); color: #fde68a; border: 1px solid rgba(251, 191, 36, 0.45); }
    .exp-badge.expired { background: rgba(234, 67, 53, 0.2); color: #fca5a5; border: 1px solid rgba(239, 68, 68, 0.45); }
    :root[data-theme="light"] .exp-badge.valid { background: #dcfce7; color: #166534; }
    :root[data-theme="light"] .exp-badge.warn { background: #fef3c7; color: #92400e; }
    :root[data-theme="light"] .exp-badge.expired { background: #fee2e2; color: #991b1b; }
    .exp-notice-box { background: rgba(234, 67, 53, 0.14); border: 1px solid #ea4335; color: #fecaca; border-radius: 10px; padding: 0.85rem 1rem; display: flex; flex-direction: column; gap: 0.5rem; font-size: 0.9rem; }
    :root[data-theme="light"] .exp-notice-box { color: #991b1b; }
    .exp-notice-box.recoverable { background: rgba(217, 119, 6, 0.16); border-color: #f59e0b; color: #fde68a; }
    :root[data-theme="light"] .exp-notice-box.recoverable { color: #92400e; }
    .meeting-meta { display: flex; flex-direction: column; gap: 0.3rem; min-width: 0; flex: 1 1 260px; max-width: 100%; }
    .meeting-title { font-weight: 600; font-size: 1rem; overflow-wrap: break-word; word-break: normal; display: flex; flex-wrap: wrap; align-items: center; gap: 0.35rem; line-height: 1.35; }
    .meeting-sub { font-size: 0.82rem; color: var(--text-muted); overflow-wrap: break-word; word-break: normal; line-height: 1.42; }
    .link-box { background: var(--bg-input); border: 1px dashed #8ab4f8; padding: 0.6rem 0.75rem; border-radius: 8px; font-size: 0.85rem; word-break: break-all; color: var(--link-color); }
    .auth-card { max-width: 400px; width: 100%; margin: 1.5rem auto; padding: 1.75rem 1.5rem; border-radius: 18px; gap: 0.75rem; }
    .auth-error { font-size: 0.84rem; color: #fca5a5; background: rgba(234, 67, 53, 0.16); border: 1px solid #ea4335; border-radius: 8px; padding: 0.5rem 0.7rem; text-align: center; }
    :root[data-theme="light"] .auth-error { color: #991b1b; }
    .auth-info { font-size: 0.84rem; color: #93c5fd; background: rgba(26, 115, 232, 0.16); border: 1px solid #1a73e8; border-radius: 8px; padding: 0.5rem 0.7rem; text-align: center; }
    :root[data-theme="light"] .auth-info { color: #1e40af; }
    .auth-divider { display: flex; align-items: center; gap: 0.75rem; color: var(--text-muted); font-size: 0.8rem; margin: 0.2rem 0; }
    .auth-divider::before, .auth-divider::after { content: ""; flex: 1; height: 1px; background: var(--border); }
    .oauth-stack { display: flex; flex-direction: column; gap: 0.6rem; }
    .oauth-pill-btn { width: 100%; padding: 0.78rem 1rem; background: var(--bg-input); color: var(--text-main); border: 1px solid var(--border); border-radius: 10px; font-size: 0.92rem; font-weight: 600; display: flex; align-items: center; justify-content: center; gap: 10px; }
    .oauth-pill-btn:hover:not(:disabled) { background: var(--bg-react-hover); border-color: var(--border-strong); opacity: 1; }
    .oauth-pill-btn svg { width: 18px; height: 18px; display: block; flex-shrink: 0; }
    .oauth-row-3 { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 0.5rem; }
    .oauth-mini-btn { padding: 0.65rem 0.45rem; background: var(--bg-input); color: var(--text-main); border: 1px solid var(--border); border-radius: 10px; font-size: 0.8rem; font-weight: 600; display: inline-flex; align-items: center; justify-content: center; gap: 6px; white-space: nowrap; }
    .oauth-mini-btn:hover:not(:disabled) { background: var(--bg-react-hover); border-color: var(--border-strong); opacity: 1; }
    .oauth-mini-btn svg { width: 17px; height: 17px; display: block; flex-shrink: 0; }
    .user-badge-pill { font-size: 0.78rem; background: var(--bg-input); border: 1px solid var(--border-strong); color: var(--link-color); padding: 0.35rem 0.65rem; border-radius: 999px; font-weight: 600; max-width: 240px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
    #player-modal, #img-lightbox, #cam-fx-modal, #voice-fx-modal, #leave-confirm-modal, #kick-confirm-modal, #kicked-modal, #unmute-request-modal { position: fixed; inset: 0; background: rgba(0, 0, 0, 0.82); z-index: 80; display: flex; align-items: center; justify-content: center; padding: 1rem; }
    .voice-meter-wrap { width: 100%; height: 10px; background: var(--bg-input); border-radius: 999px; overflow: hidden; border: 1px solid var(--border-strong); }
    .voice-meter-fill { height: 100%; width: 0%; background: linear-gradient(90deg, #1e8e3e, #8ab4f8, #f59e0b); transition: width 0.06s linear; }
    .player-box { background: var(--bg-drawer); border: 1px solid var(--border-strong); border-radius: 14px; padding: 0.85rem; width: min(95vw, 960px); max-width: 95vw; max-height: 92dvh; overflow: hidden; display: flex; flex-direction: column; gap: 0.75rem; }
    .fx-box { background: var(--bg-drawer); border: 1px solid var(--border-strong); border-radius: 16px; padding: 1rem; width: min(96vw, 560px); max-height: 90dvh; overflow-y: auto; display: flex; flex-direction: column; gap: 0.85rem; box-shadow: 0 20px 50px rgba(0, 0, 0, 0.5); }
    .fx-preview-wrap { position: relative; width: 100%; aspect-ratio: 16 / 9; background: #141517; border-radius: 12px; overflow: hidden; border: 1px solid var(--border-strong); display: flex; align-items: center; justify-content: center; }
    #fx-preview-video { width: 100%; height: 100%; object-fit: cover; }
    .fx-preview-off { position: absolute; inset: 0; display: flex; flex-direction: column; gap: 0.45rem; align-items: center; justify-content: center; color: var(--text-muted); font-size: 0.85rem; background: rgba(20, 21, 23, 0.85); }
    .fx-status-pill { position: absolute; top: 8px; right: 8px; background: rgba(0, 0, 0, 0.74); color: #e8eaed; padding: 3px 8px; border-radius: 999px; font-size: 0.72rem; font-weight: 600; }
    .fx-section-title { font-size: 0.78rem; font-weight: 700; text-transform: uppercase; letter-spacing: 0.04em; color: var(--text-muted); margin-bottom: 0.35rem; }
    .fx-grid { display: flex; flex-wrap: wrap; gap: 0.4rem; }
    .fx-chip { padding: 0.38rem 0.65rem; font-size: 0.8rem; border-radius: 8px; background: var(--btn-sec-bg); color: var(--btn-sec-text); border: 1px solid transparent; }
    .fx-chip.active-fx { background: #1a73e8; color: #fff; border-color: #8ab4f8; }
    .player-header { display: flex; justify-content: space-between; align-items: center; gap: 0.5rem; min-width: 0; width: 100%; }
    .player-header > strong { min-width: 0; flex: 1; overflow-wrap: anywhere; word-break: break-word; }
    .player-header > .row, .player-header > button { flex-shrink: 0; flex-wrap: nowrap; }
    #img-lightbox-title, #player-title { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; font-size: 0.92rem; }
    #player-video { width: 100%; max-height: 72dvh; background: #000; border-radius: 10px; }
    #img-lightbox-img { max-width: 100%; max-height: 72dvh; object-fit: contain; border-radius: 10px; background: #000; margin: 0 auto; display: block; }
    #call-view { display: flex; flex-direction: column; height: 100vh; height: 100dvh; overflow: hidden; position: relative; background: var(--bg-page); }
    #call-body { order: 1; flex: 1; display: flex; min-height: 0; position: relative; }
    #stage { flex: 1; display: flex; flex-direction: column; position: relative; min-width: 0; overflow: hidden; }
    #controls-dock { order: 2; background: var(--bg-page); padding: 0.65rem 1.25rem calc(0.75rem + env(safe-area-inset-bottom)); display: grid; grid-template-columns: 1fr auto 1fr; align-items: center; gap: 0.75rem; flex-shrink: 0; position: relative; z-index: 32; }
    .meet-bar-left { display: flex; align-items: center; gap: 0.55rem; min-width: 0; overflow: hidden; }
    .meet-brand { display: inline-flex; align-items: center; gap: 0.45rem; font-weight: 600; font-size: 0.95rem; color: var(--text-heading); white-space: nowrap; }
    .meet-sep { color: var(--text-dim); font-weight: 400; }
    .call-title-inline { font-weight: 500; font-size: 0.95rem; color: var(--text-main); white-space: nowrap; overflow: hidden; text-overflow: ellipsis; max-width: 210px; }
    .host-pill { font-size: 0.68rem; background: #8ab4f8; color: #202124; padding: 2px 7px; border-radius: 999px; font-weight: 700; flex-shrink: 0; }
    .role-pill { font-size: 0.68rem; padding: 2px 7px; border-radius: 999px; font-weight: 700; flex-shrink: 0; white-space: nowrap; }
    .role-pill.panelist { background: #7c3aed; color: #f5f3ff; }
    .role-pill.attendee { background: #475569; color: #f1f5f9; }
    .role-pill.webinar { background: #0e7490; color: #ecfeff; border: 1px solid rgba(34, 211, 238, 0.45); }
    .role-pill.large { background: #b45309; color: #fef3c7; }
    .room-badge-pill { font-size: 0.72rem; background: #0e7490; color: #ecfeff; border: 1px solid rgba(34, 211, 238, 0.5); padding: 2px 8px; border-radius: 999px; font-weight: 700; flex-shrink: 0; cursor: pointer; white-space: nowrap; }
    .room-badge-pill:hover { opacity: 0.92; }
    .count-pill { font-size: 0.74rem; background: var(--bg-pill); color: var(--text-heading); padding: 2px 8px; border-radius: 999px; flex-shrink: 0; }
    .timer-pill { font-size: 0.74rem; background: var(--timer-bg); color: var(--timer-text); border: 1px solid rgba(138,180,248,0.45); padding: 2px 8px; border-radius: 999px; font-weight: 600; font-variant-numeric: tabular-nums; flex-shrink: 0; }
    .timer-pill.warning { background: #451a03; color: #fde68a; border-color: #f59e0b; }
    .timer-pill.danger { background: #450a0a; color: #fecaca; border-color: #ef4444; animation: pulseRec 1.2s infinite; }
    .joining-pill { font-size: 0.72rem; background: #b45309; color: #fff; padding: 2px 8px; border-radius: 999px; font-weight: 600; flex-shrink: 0; }
    .rec-pill { font-size: 0.7rem; background: #ea4335; color: #fff; padding: 2px 8px; border-radius: 999px; font-weight: 700; display: inline-flex; align-items: center; gap: 4px; animation: pulseRec 1.4s infinite; flex-shrink: 0; }
    @keyframes pulseRec { 0%, 100% { opacity: 1; } 50% { opacity: 0.55; } }
    .call-sub { display: none; }

    /* PMI, Format Badges, Registration & Event Hub UI */
    .pmi-box { background: rgba(0, 229, 255, 0.08); border: 1px solid rgba(0, 229, 255, 0.28); border-radius: 10px; padding: 0.65rem 0.75rem; display: flex; flex-direction: column; gap: 0.45rem; }
    :root[data-theme="light"] .pmi-box { background: #ecfeff; border-color: #06b6d4; }
    .pmi-row { display: flex; align-items: center; justify-content: space-between; gap: 0.4rem; flex-wrap: wrap; }
    .pmi-code-pill { font-family: monospace; font-size: 0.9rem; font-weight: 700; color: #22d3ee; background: rgba(0, 0, 0, 0.28); padding: 0.22rem 0.55rem; border-radius: 6px; }
    :root[data-theme="light"] .pmi-code-pill { color: #0e7490; background: #cffafe; }
    .format-badge { display: inline-flex; align-items: center; gap: 4px; font-size: 0.72rem; font-weight: 700; padding: 2px 8px; border-radius: 999px; background: rgba(6, 182, 212, 0.18); color: #67e8f9; border: 1px solid rgba(34, 211, 238, 0.35); white-space: nowrap; flex-shrink: 0; }
    :root[data-theme="light"] .format-badge { background: #e0f2fe; color: #0369a1; border-color: #38bdf8; }
    .format-badge.webinar { background: rgba(124, 58, 237, 0.2); color: #ddd6fe; border-color: rgba(167, 139, 250, 0.4); }
    .format-badge.large { background: rgba(217, 119, 6, 0.2); color: #fde68a; border-color: rgba(251, 191, 36, 0.4); }
    .format-badge.event { background: rgba(16, 185, 129, 0.2); color: #a7f3d0; border-color: rgba(52, 211, 153, 0.4); }
    :root[data-theme="light"] .format-badge.webinar { background: #ede9fe; color: #5b21b6; }
    :root[data-theme="light"] .format-badge.large { background: #fef3c7; color: #92400e; }
    :root[data-theme="light"] .format-badge.event { background: #d1fae5; color: #065f46; }
    .reg-box { background: rgba(26, 115, 232, 0.12); border: 1px solid rgba(138, 180, 248, 0.45); border-radius: 12px; padding: 0.9rem; display: flex; flex-direction: column; gap: 0.65rem; }
    .event-banner { border-radius: 14px; padding: 1.25rem; background: linear-gradient(135deg, rgba(6, 182, 212, 0.25), rgba(124, 58, 237, 0.22)); border: 1px solid rgba(0, 229, 255, 0.38); display: flex; flex-direction: column; gap: 0.45rem; }
    .event-session-row { display: grid; grid-template-columns: 1.4fr 1fr 0.9fr auto; gap: 0.45rem; align-items: center; background: var(--bg-input); border: 1px solid var(--border); padding: 0.55rem; border-radius: 10px; }
    @media (max-width: 720px) { .event-session-row { grid-template-columns: 1fr; } }

    /* Webinar Q&A Drawer Styles */
    .qa-card { background: var(--bg-input); border: 1px solid var(--border); border-radius: 10px; padding: 0.65rem 0.75rem; display: flex; flex-direction: column; gap: 0.45rem; }
    .qa-card.answered { border-color: #1e8e3e; }
    .qa-meta { display: flex; justify-content: space-between; align-items: center; font-size: 0.74rem; color: var(--text-muted); gap: 0.4rem; }
    .qa-text { font-size: 0.88rem; line-height: 1.4; word-break: break-word; }
    .qa-answer-box { background: rgba(30, 142, 62, 0.14); border-left: 3px solid #1e8e3e; padding: 0.45rem 0.6rem; border-radius: 6px; font-size: 0.83rem; line-height: 1.38; }
    .qa-actions { display: flex; align-items: center; justify-content: space-between; gap: 0.4rem; flex-wrap: wrap; }
    .qa-upvote-btn { padding: 0.22rem 0.55rem; font-size: 0.75rem; border-radius: 999px; background: var(--btn-sec-bg); color: var(--btn-sec-text); }
    .qa-upvote-btn.upvoted { background: #1a73e8; color: #fff; }
    .qa-compose { padding: 0.65rem; border-top: 1px solid var(--border); background: var(--bg-input); display: flex; flex-direction: column; gap: 0.45rem; }

    /* Breakout / Multi-Room Panel UI */
    .rooms-hub-box { background: var(--bg-input); border: 1px solid var(--border-strong); border-radius: 12px; padding: 0.65rem 0.75rem; display: flex; flex-direction: column; gap: 0.5rem; margin-bottom: 0.25rem; }
    .rooms-hub-grid { display: flex; flex-wrap: wrap; gap: 0.35rem; }
    .room-chip-btn { padding: 0.34rem 0.62rem; font-size: 0.76rem; border-radius: 8px; background: var(--btn-sec-bg); color: var(--btn-sec-text); border: 1px solid var(--border-strong); }
    .room-chip-btn.current-room { background: #0e7490; color: #ffffff; border-color: #22d3ee; }
    .transfer-select { width: auto !important; padding: 0.22rem 0.4rem !important; font-size: 0.74rem !important; border-radius: 6px !important; max-width: 112px; }
    .anti-fb-badge { font-size: 0.68rem; padding: 2px 7px; border-radius: 999px; background: #14532d; color: #bbf7d0; border: 1px solid #22c55e; font-weight: 700; }

    .primary-controls { display: flex; gap: 0.55rem; align-items: center; justify-content: center; flex-wrap: nowrap; }
    .meet-btn { height: 44px; min-width: 44px; padding: 0 0.85rem; border-radius: 999px; background: var(--btn-sec-bg); color: var(--btn-sec-text); font-size: 0.84rem; font-weight: 600; border: none; display: inline-flex; align-items: center; justify-content: center; gap: 5px; white-space: nowrap; }
    .meet-btn.icon-only { width: 44px; padding: 0; font-size: 1.08rem; }
    .meet-btn.active { background: #1e8e3e; color: #fff; }
    .meet-btn.meet-blue { background: #8ab4f8; color: #202124; }
    .meet-btn.danger { background: #ea4335; color: #fff; }
    .meet-btn.warning { background: #e37400; color: #fff; }
    #leave-btn.meet-hangup { background: #ea4335; color: #fff; width: 58px; height: 44px; border-radius: 999px; padding: 0; }
    #leave-btn.meet-hangup:hover { background: #d93025; }

    .mic-menu-wrap { position: relative; display: inline-flex; align-items: center; }
    .mic-popover { position: absolute; bottom: 54px; left: 50%; transform: translateX(-50%); background: var(--bg-drawer); border: 1px solid var(--border-strong); border-radius: 12px; padding: 6px; display: flex; flex-direction: column; gap: 4px; min-width: 245px; z-index: 60; box-shadow: 0 12px 30px rgba(0, 0, 0, 0.5); animation: popIn 0.14s ease-out; }
    .mic-popover button { width: 100%; justify-content: flex-start; padding: 0.55rem 0.75rem; border-radius: 8px; background: transparent; color: var(--text-main); font-size: 0.84rem; }
    .mic-popover button:hover { background: rgba(255, 255, 255, 0.08); }
    :root[data-theme="light"] .mic-popover button:hover { background: rgba(0, 0, 0, 0.06); }
    .mic-popover button.selected-mic { background: #1e8e3e; color: #fff; }
    .mic-popover button.selected-speaker { background: #8ab4f8; color: #202124; }

    .meet-bar-right { display: flex; align-items: center; justify-content: flex-end; gap: 0.45rem; }
    .meet-right-btn { position: relative; width: 42px; height: 42px; padding: 0; border-radius: 999px; background: transparent; color: var(--text-main); font-size: 1.12rem; }
    .meet-right-btn:hover { background: rgba(255, 255, 255, 0.08); }
    :root[data-theme="light"] .meet-right-btn:hover { background: rgba(0, 0, 0, 0.06); }
    .meet-right-btn .badge, .meet-right-btn .count-sup { position: absolute; top: 1px; right: 1px; background: #5f6368; color: #fff; font-size: 0.65rem; min-width: 17px; height: 17px; padding: 0 4px; border-radius: 999px; display: inline-flex; align-items: center; justify-content: center; margin: 0; font-weight: 700; }
    .meet-right-btn .badge { background: #ea4335; }
    .meet-right-btn .badge.amber { background: #e37400; }

    .secondary-controls { display: none; position: fixed; bottom: 78px; left: 50%; transform: translateX(-50%); z-index: 48; width: min(94vw, 460px); max-height: 68dvh; overflow-y: auto; background: var(--bg-drawer); border: 1px solid var(--border-strong); border-radius: 16px; padding: 0.85rem; gap: 0.5rem; flex-wrap: wrap; justify-content: center; box-shadow: 0 12px 36px rgba(0, 0, 0, 0.55); }
    #controls-dock.more-open .secondary-controls { display: flex; animation: popIn 0.14s ease-out; }
    #controls-dock.more-open #mobile-more-btn { background: #8ab4f8; color: #202124; }
    .secondary-controls button, .secondary-controls select { flex: 1 1 45%; font-size: 0.83rem; padding: 0.55rem 0.7rem; border-radius: 10px; }
    #view-mode-select, #quality-mode-select, #call-theme-select, #lobby-theme-select, #bell-ringtone-select, #chat-sound-tone-menu { width: auto; padding: 0.48rem 0.65rem; font-size: 0.83rem; font-weight: 600; background: var(--btn-sec-bg); color: var(--btn-sec-text); border: 1px solid var(--border-strong); cursor: pointer; }
    .badge { background: #ea4335; color: #fff; font-size: 0.7rem; padding: 1px 6px; border-radius: 999px; margin-left: 3px; }
    .badge.amber { background: #e37400; }
    #mobile-view-bar { display: none; align-items: center; justify-content: center; gap: 0.35rem; padding: 0.35rem 0.5rem; background: var(--bg-mobile-bar); flex-shrink: 0; overflow-x: auto; }
    .m-view-pill { padding: 0.24rem 0.55rem; font-size: 0.72rem; border-radius: 999px; background: var(--bg-react); color: var(--text-muted); white-space: nowrap; }
    .m-view-pill.active-pill { background: #1a73e8; color: #fff; }
    .swipe-hint { font-size: 0.68rem; color: var(--text-dim); margin-left: 4px; white-space: nowrap; }
    #view-swipe-toast { position: absolute; top: 18px; left: 50%; transform: translateX(-50%); background: rgba(32, 33, 36, 0.94); border: 1px solid #8ab4f8; color: #fff; padding: 0.42rem 0.9rem; border-radius: 999px; font-size: 0.84rem; font-weight: 600; z-index: 40; pointer-events: none; box-shadow: 0 8px 20px rgba(0, 0, 0, 0.45); animation: popIn 0.16s ease-out; }
    @keyframes swipeInNext { from { opacity: 0.55; transform: translateX(30px); } to { opacity: 1; transform: translateX(0); } }
    @keyframes swipeInPrev { from { opacity: 0.55; transform: translateX(-30px); } to { opacity: 1; transform: translateX(0); } }
    #video-grid.swipe-next { animation: swipeInNext 0.22s ease-out; }
    #video-grid.swipe-prev { animation: swipeInPrev 0.22s ease-out; }
    .stage-overlay { position: absolute; inset: 0; background: var(--overlay-bg); z-index: 30; display: flex; align-items: center; justify-content: center; padding: 1rem; }
    .join-modal { background: var(--bg-drawer); border: 1px solid var(--border-strong); border-radius: 16px; padding: 1.5rem; width: min(94%, 440px); max-height: 88dvh; overflow-y: auto; display: flex; flex-direction: column; align-items: center; gap: 1rem; text-align: center; box-shadow: 0 20px 50px rgba(0, 0, 0, 0.45); }
    .join-modal h2 { margin: 0; font-size: 1.25rem; }
    .join-modal p { margin: 0; font-size: 0.88rem; color: var(--text-muted); }
    .join-choice-grid { display: grid; gap: 0.65rem; width: 100%; }
    .join-choice-btn { padding: 0.85rem 1rem; font-size: 0.95rem; border-radius: 999px; display: flex; align-items: center; justify-content: center; gap: 0.5rem; }
    .spinner { width: 28px; height: 28px; border: 3px solid var(--border-strong); border-top-color: #8ab4f8; border-radius: 50%; animation: spin 0.9s linear infinite; }
    @keyframes spin { to { transform: rotate(360deg); } }
    #banner-container { position: fixed; top: calc(18px + env(safe-area-inset-top)); left: 50%; transform: translateX(-50%); z-index: 75; display: flex; flex-direction: column; gap: 0.5rem; width: min(92%, 520px); pointer-events: none; }
    .banner-card { pointer-events: auto; background: var(--bg-banner); color: var(--text-main); border: 1px solid #8ab4f8; border-radius: 12px; padding: 0.75rem 1rem; display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 0.65rem; box-shadow: 0 10px 25px rgba(0, 0, 0, 0.45); animation: popIn 0.2s ease-out; }
    .banner-card.approved { border-color: #1e8e3e; background: #132a1c; color: #f4f4f5; }
    .banner-card.denied { border-color: #ea4335; background: #3b1212; color: #f4f4f5; }
    .banner-card.waiting-req { border-color: #fbbc04; background: #2d2612; color: #f4f4f5; }
    .banner-text { font-size: 0.88rem; line-height: 1.4; display: flex; align-items: center; gap: 0.55rem; }

    #stage.has-screen-share #screen-stage { flex: 1 1 0%; min-height: 260px; max-height: none; }
    #stage.has-screen-share #video-grid { flex: 0 0 auto; max-height: 23dvh; padding: 8px 18px 54px; }
    #stage:not(.has-screen-share) #screen-video-wrap { display: none; }
    #stage:not(.has-screen-share) .screen-stage-header { margin-bottom: 0; }
    #screen-stage { background: #17181b; margin: 10px 14px 0; border-radius: 14px; border: 1px solid var(--border); padding: 0.5rem 0.85rem; display: flex; flex-direction: column; align-items: center; justify-content: center; flex: 0 0 auto; min-height: 0; position: relative; overflow: hidden; }
    .screen-stage-header { width: 100%; display: flex; justify-content: space-between; align-items: center; gap: 0.5rem; margin-bottom: 0.4rem; flex-shrink: 0; z-index: 2; flex-wrap: wrap; }
    #screen-stage-label { font-size: 0.84rem; color: var(--link-color); font-weight: 600; min-width: 0; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; flex: 1; }
    .screen-hdr-btn { padding: 0.28rem 0.6rem; font-size: 0.78rem; border-radius: 999px; flex-shrink: 0; }
    #screen-video-wrap { width: 100%; flex: 1; min-height: 0; display: flex; align-items: center; justify-content: center; overflow: hidden; border-radius: 10px; background: #000; touch-action: none; -webkit-user-select: none; user-select: none; -webkit-touch-callout: none; position: relative; }
    #screen-zoom-stage { position: relative; display: flex; align-items: center; justify-content: center; transform-origin: center center; -webkit-transform-origin: center center; will-change: transform; touch-action: none; max-width: 100%; max-height: 100%; }
    #screen-stage video { width: 100%; height: 100%; max-height: none; max-width: 100%; object-fit: contain; display: block; border-radius: 10px; background: #000; pointer-events: none; user-select: none; -webkit-user-select: none; -webkit-touch-callout: none; touch-action: none; }
    .screen-warning-popup { position: absolute; top: 52px; left: 50%; transform: translateX(-50%); z-index: 25; background: #2d2612; color: #fde68a; border: 1px solid #f59e0b; border-radius: 12px; padding: 0.6rem 0.95rem; display: flex; align-items: center; justify-content: space-between; gap: 0.75rem; flex-wrap: wrap; max-width: min(94%, 460px); box-shadow: 0 10px 28px rgba(0,0,0,0.65); animation: popIn 0.2s ease-out; font-size: 0.86rem; }
    #screen-stage:fullscreen, #screen-stage:-webkit-full-screen, #screen-stage.ios-fullscreen { max-height: 100vh; max-height: 100dvh; width: 100vw; height: 100vh; height: 100dvh; margin: 0; border-radius: 0; padding: calc(0.45rem + env(safe-area-inset-top)) 0.75rem calc(0.45rem + env(safe-area-inset-bottom)); background: #000; justify-content: flex-start; }
    #screen-stage.ios-fullscreen { position: fixed !important; inset: 0 !important; z-index: 60 !important; }
    #screen-stage:fullscreen .screen-stage-header, #screen-stage:-webkit-full-screen .screen-stage-header, #screen-stage.ios-fullscreen .screen-stage-header { margin-bottom: 0.35rem; }
    #screen-stage:fullscreen #screen-video-wrap, #screen-stage:-webkit-full-screen #screen-video-wrap, #screen-stage.ios-fullscreen #screen-video-wrap { flex: 1; min-height: 0; width: 100%; height: 100%; border-radius: 0; }
    #screen-stage:fullscreen video, #screen-stage:-webkit-full-screen video, #screen-stage.ios-fullscreen video { max-height: none; border-radius: 0; }

    #whiteboard-stage { background: var(--bg-drawer); margin: 10px 16px 0; border-radius: 14px; border: 1px solid var(--border); padding: 0.55rem 0.85rem; display: flex; flex-direction: column; align-items: center; gap: 0.45rem; max-height: 64dvh; flex-shrink: 0; position: relative; }
    .wb-toolbar { width: 100%; display: flex; align-items: center; gap: 0.4rem; overflow-x: auto; -webkit-overflow-scrolling: touch; padding-bottom: 2px; flex-shrink: 0; }
    .wb-toolbar button { padding: 0.34rem 0.6rem; font-size: 0.78rem; white-space: nowrap; flex-shrink: 0; }
    .wb-toolbar button.wb-tool-active { background: #1a73e8; color: #fff; outline: 2px solid #8ab4f8; }
    .wb-colors { display: inline-flex; align-items: center; gap: 4px; background: var(--bg-input); padding: 3px 6px; border-radius: 8px; border: 1px solid var(--border-strong); flex-shrink: 0; }
    .wb-swatch { width: 20px; height: 20px; min-width: 20px; padding: 0; border-radius: 50%; border: 2px solid transparent; }
    .wb-swatch.active-swatch { border-color: #8ab4f8; transform: scale(1.15); }
    .wb-canvas-wrap { position: relative; width: 100%; max-width: 960px; aspect-ratio: 16 / 9; max-height: 48dvh; background: #ffffff; border-radius: 10px; overflow: hidden; border: 1px solid var(--border-strong); display: flex; align-items: center; justify-content: center; }
    .wb-canvas-wrap canvas { position: absolute; inset: 0; width: 100%; height: 100%; touch-action: none; cursor: crosshair; }
    #wb-preview-canvas { pointer-events: none; }
    .wb-lock-pill { font-size: 0.76rem; color: #fde68a; background: #78350f; padding: 3px 8px; border-radius: 6px; white-space: nowrap; flex-shrink: 0; }
    #whiteboard-stage:fullscreen, #whiteboard-stage:-webkit-full-screen { max-height: 100vh; width: 100vw; height: 100vh; margin: 0; border-radius: 0; padding: 0.65rem; background: var(--bg-page); }
    #whiteboard-stage:fullscreen .wb-canvas-wrap, #whiteboard-stage:-webkit-full-screen .wb-canvas-wrap { max-width: none; max-height: calc(100vh - 70px); height: calc(100vh - 70px); width: auto; }

    #video-grid { flex: 1; min-height: 0; padding: 14px 18px 64px; overflow-y: auto; -webkit-overflow-scrolling: touch; touch-action: pan-y; contain: layout style; }
    #video-grid.mode-grid { display: grid; grid-template-columns: repeat(var(--grid-cols, 2), minmax(0, var(--tile-w, 320px))); grid-auto-rows: var(--tile-h, auto); gap: 14px; align-content: safe center; justify-content: center; }
    #video-grid.mode-grid .video-tile { width: 100%; height: 100%; aspect-ratio: auto; }
    #video-grid.mode-compact { display: grid; grid-template-columns: repeat(auto-fill, minmax(165px, 1fr)); gap: 10px; align-content: start; justify-items: center; }
    #video-grid.mode-compact .avatar-circle.large:not(.has-img) { width: 48px; height: 48px; font-size: 1rem; }
    #video-grid.mode-compact .placeholder.has-avatar-img .ph-text { display: none; }
    #video-grid.mode-compact .ph-text { font-size: 0.72rem; }
    #video-grid.mode-compact .label { font-size: 0.72rem; padding: 2px 6px; bottom: 6px; left: 6px; }
    #video-grid.mode-speaker { display: grid; grid-template-columns: repeat(auto-fill, minmax(185px, 1fr)); grid-auto-rows: max-content; gap: 10px; align-content: start; }
    #video-grid.mode-speaker .video-tile { max-width: none; }
    #video-grid.mode-speaker .video-tile.featured-tile { order: -1; grid-column: 1 / -1; max-height: 58dvh; width: 100%; max-width: 1060px; justify-self: center; }
    #video-grid.mode-sidebar { display: grid; grid-template-columns: minmax(0, 1fr) 235px; grid-auto-rows: min-content; gap: 12px; align-content: start; }
    #video-grid.mode-sidebar.single-tile { grid-template-columns: 1fr; }
    #video-grid.mode-sidebar .video-tile { grid-column: 2; max-width: none; }
    #video-grid.mode-sidebar .video-tile.featured-tile { grid-column: 1; grid-row: 1 / span 24; position: sticky; top: 0; max-width: none; max-height: calc(100dvh - 130px); height: 100%; align-self: stretch; }

    .video-tile { position: relative; width: 100%; aspect-ratio: 16 / 9; background: var(--bg-surface); border-radius: 12px; overflow: hidden; border: 3px solid transparent; display: flex; align-items: center; justify-content: center; transition: border-color 0.15s ease, box-shadow 0.15s ease; contain: layout style paint; }
    .video-tile.speaking { border-color: #8ab4f8; box-shadow: 0 0 0 1px rgba(138, 180, 248, 0.4); }
    .video-tile.speaking::after { content: ""; position: absolute; top: 10px; right: 10px; width: 28px; height: 28px; border-radius: 50%; z-index: 3; background-color: #1a73e8; box-shadow: 0 2px 6px rgba(0,0,0,0.45); background-repeat: no-repeat; background-position: center; background-size: 16px 16px; background-image: url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24' fill='white'%3E%3Crect x='4' y='9' width='3' height='6' rx='1.5'/%3E%3Crect x='10.5' y='5' width='3' height='14' rx='1.5'/%3E%3Crect x='17' y='8' width='3' height='8' rx='1.5'/%3E%3C/svg%3E"); }
    .video-tile.speaking .avatar-circle { transform: scale(1.04); border-color: #8ab4f8; }
    .video-tile.speaking .avatar-circle.has-img,
    .video-tile.speaking .avatar-circle:has(img) { transform: none; }
    .video-tile video { position: relative; z-index: 0; width: 100%; height: 100%; object-fit: cover; background: #141517; }
    .placeholder { position: absolute; inset: 0; z-index: 1; display: flex; flex-direction: column; gap: 0.7rem; align-items: center; justify-content: center; color: var(--text-muted); font-size: 0.84rem; background: var(--bg-surface); text-align: center; padding: 0.75rem; container-type: size; }
    .placeholder.has-avatar-img { padding: 0; gap: 0; }
    .placeholder.has-avatar-img .ph-text { position: absolute; bottom: 8px; right: 10px; background: rgba(0, 0, 0, 0.42); backdrop-filter: blur(4px); color: rgba(255, 255, 255, 0.86); padding: 3px 8px; border-radius: 6px; font-size: 0.74rem; font-weight: 500; z-index: 2; }
    .label { position: absolute; bottom: 8px; left: 10px; background: rgba(0, 0, 0, 0.42); backdrop-filter: blur(4px); color: #fff; padding: 3px 9px; border-radius: 6px; font-size: 0.8rem; font-weight: 500; z-index: 2; max-width: calc(100% - 20px); white-space: nowrap; overflow: hidden; text-overflow: ellipsis; text-shadow: 0 1px 2px rgba(0,0,0,0.65); }
    .tile-actions { position: absolute; top: 8px; left: 8px; z-index: 3; display: flex; gap: 4px; align-items: center; }
    .pin-btn, .snap-btn, .tile-mute-btn, .tile-kick-btn { background: rgba(32, 33, 36, 0.72); color: #e8eaed; padding: 3px 8px; border-radius: 999px; font-size: 0.74rem; opacity: 0; transition: opacity 0.15s, background 0.15s; }
    .video-tile:hover .pin-btn, .video-tile:hover .snap-btn, .video-tile:hover .tile-mute-btn, .video-tile:hover .tile-kick-btn, .pin-btn.pinned { opacity: 1; }
    .pin-btn.pinned { background: #1a73e8; color: #fff; }
    .snap-btn:hover { background: #1e8e3e; color: #fff; }
    .tile-mute-btn:hover, .tile-kick-btn:hover { background: #ea4335; color: #fff; }
    .tile-mute-btn.ask-unmute { background: rgba(180, 83, 9, 0.82); color: #fff; }
    .tile-mute-btn.ask-unmute:hover { background: #e37400; color: #fff; }
    .p-mic-icon-btn { background: transparent; border: none; padding: 2px 5px; font-size: 0.92rem; border-radius: 6px; line-height: 1; }
    .p-mic-icon-btn:hover { background: rgba(255, 255, 255, 0.12); }
    :root[data-theme="light"] .p-mic-icon-btn:hover { background: rgba(0, 0, 0, 0.08); }
    .tile-reaction { position: absolute; top: 10px; left: 10px; background: rgba(32, 33, 36, 0.86); color: #fff; border: 1px solid rgba(255, 255, 255, 0.14); padding: 4px 8px; border-radius: 999px; font-size: 1.25rem; z-index: 4; animation: popIn 0.2s ease-out; }
    #caption-bar { position: absolute; bottom: 72px; left: 50%; transform: translateX(-50%); max-width: min(92%, 760px); background: rgba(32, 33, 36, 0.9); border: 1px solid rgba(255, 255, 255, 0.15); color: #fff; padding: 0.5rem 0.9rem; border-radius: 10px; font-size: 0.95rem; line-height: 1.4; text-align: center; z-index: 20; pointer-events: none; box-shadow: 0 6px 20px rgba(0, 0, 0, 0.5); }
    #caption-speaker { color: #8ab4f8; font-weight: 700; margin-right: 6px; }

    #stage-footer { position: relative; display: flex; justify-content: center; align-items: center; gap: 0.5rem; padding: 0; flex-shrink: 0; pointer-events: none; z-index: 22; }
    #stage-footer > * { pointer-events: auto; }
    #pagination-bar { position: absolute; left: 16px; bottom: 10px; display: flex; align-items: center; gap: 0.45rem; font-size: 0.8rem; color: var(--text-heading); background: var(--bg-react); border: 1px solid var(--border); padding: 4px 10px; border-radius: 999px; box-shadow: 0 4px 14px rgba(0,0,0,0.35); }
    #pagination-bar button { padding: 0.28rem 0.6rem; font-size: 0.76rem; border-radius: 999px; }
    #reaction-bar { position: absolute; bottom: 8px; left: 50%; transform: translateX(-50%); display: flex; justify-content: center; align-items: center; gap: 4px; background: var(--bg-react); border: 1px solid rgba(255,255,255,0.08); border-radius: 999px; padding: 5px 10px; box-shadow: 0 8px 24px rgba(0, 0, 0, 0.45); animation: popIn 0.15s ease-out; }
    .react-btn { background: transparent; border: none; border-radius: 50%; width: 38px; height: 38px; padding: 0; font-size: 1.32rem; line-height: 1; transition: transform 0.12s, background 0.12s; }
    .react-btn:hover { transform: scale(1.22); background: var(--bg-react-hover); }
    #reaction-layer { position: absolute; inset: 0; pointer-events: none; overflow: hidden; z-index: 18; }
    .floating-reaction { position: absolute; bottom: 56px; display: flex; flex-direction: column; align-items: center; gap: 3px; animation: floatUp 2.6s ease-out forwards; }
    .floating-reaction .emoji { font-size: 2.25rem; filter: drop-shadow(0 2px 6px rgba(0,0,0,0.4)); }
    .floating-reaction .who { font-size: 0.72rem; font-weight: 600; background: #202124; border: 1px solid rgba(255,255,255,0.12); padding: 2px 9px; border-radius: 999px; color: #e8eaed; box-shadow: 0 2px 8px rgba(0,0,0,0.4); }
    @keyframes floatUp { 0% { transform: translateY(0) scale(0.7); opacity: 0; } 15% { transform: translateY(-20px) scale(1.1); opacity: 1; } 100% { transform: translateY(-260px) scale(1); opacity: 0; } }
    @keyframes popIn { 0% { transform: scale(0.9); opacity: 0; } 100% { transform: scale(1); opacity: 1; } }

    .side-panel { width: 348px; background: var(--bg-drawer); border: 1px solid var(--border); border-radius: 16px; margin: 12px 14px 0 0; height: calc(100% - 12px); display: flex; flex-direction: column; flex-shrink: 0; position: relative; overflow: hidden; box-shadow: 0 12px 32px rgba(0, 0, 0, 0.35); }
    #chat-panel.drag-over { outline: 2px dashed #8ab4f8; outline-offset: -4px; }
    .panel-header { padding: 0.85rem 1rem; border-bottom: 1px solid var(--border); display: flex; justify-content: space-between; align-items: center; font-weight: 600; font-size: 0.96rem; }
    .panel-scroll { flex: 1; overflow-y: auto; padding: 0.75rem; display: flex; flex-direction: column; gap: 0.6rem; }
    .p-section-title { font-size: 0.75rem; text-transform: uppercase; letter-spacing: 0.04em; color: var(--text-muted); display: flex; justify-content: space-between; align-items: center; margin-top: 0.25rem; }
    .participant-row { background: var(--bg-input); border: 1px solid var(--border); border-radius: 10px; padding: 0.5rem 0.65rem; display: flex; align-items: center; justify-content: space-between; gap: 0.55rem; contain: layout style paint; content-visibility: auto; contain-intrinsic-size: 54px; }
    .participant-row.speaking { border-color: #8ab4f8; box-shadow: inset 0 0 0 999px rgba(138, 180, 248, 0.1); }
    .participant-row.speaking .avatar-circle { border-color: #8ab4f8; }
    .participant-left { display: flex; align-items: center; gap: 0.55rem; min-width: 0; flex: 1; }
    .participant-name-wrap { display: flex; flex-direction: column; min-width: 0; }
    .participant-name { font-size: 0.88rem; font-weight: 600; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .participant-tags { display: flex; gap: 4px; flex-wrap: wrap; margin-top: 2px; }
    .mini-tag { font-size: 0.65rem; padding: 1px 5px; border-radius: 4px; background: var(--bg-pill); color: var(--text-heading); }
    .mini-tag.host { background: #8ab4f8; color: #202124; font-weight: 700; }
    .mini-tag.panelist { background: #7c3aed; color: #f5f3ff; font-weight: 700; }
    .mini-tag.attendee { background: #475569; color: #e2e8f0; }
    .mini-tag.screen { background: #1e8e3e; color: #fff; }
    .mini-tag.room-tag { background: #0e7490; color: #ecfeff; }
    .participant-right { display: flex; align-items: center; gap: 0.35rem; flex-shrink: 0; font-size: 0.88rem; flex-wrap: wrap; justify-content: flex-end; }
    .waiting-banner-box { background: var(--wait-box-bg); border: 1px solid #fbbc04; border-radius: 10px; padding: 0.65rem; font-size: 0.84rem; color: var(--wait-box-text); }
    .chat-tabs-bar { display: flex; align-items: center; border-bottom: 1px solid var(--border); }
    .chat-tabs { display: flex; flex: 1; }
    .chat-tab { flex: 1; background: transparent; border-radius: 0; padding: 0.78rem 0.5rem; color: var(--text-muted); border-bottom: 2px solid transparent; font-size: 0.88rem; }
    .chat-tab.active-tab { color: var(--text-main); border-bottom-color: #8ab4f8; background: var(--tab-active-bg); }
    /* Chat Sound Controls Bar */
    .chat-sound-bar { display: flex; align-items: center; gap: 0.4rem; padding: 0.4rem 0.7rem; border-bottom: 1px solid var(--border); background: var(--bg-input); flex-shrink: 0; }
    .chat-sound-toggle { padding: 0.28rem 0.6rem; font-size: 0.76rem; border-radius: 999px; white-space: nowrap; flex-shrink: 0; }
    .chat-sound-select { flex: 1; min-width: 0; padding: 0.28rem 0.5rem !important; font-size: 0.78rem !important; border-radius: 8px !important; }
    .chat-sound-preview { padding: 0.28rem 0.5rem; font-size: 0.76rem; border-radius: 8px; flex-shrink: 0; }
    #chat-panel.discord-mode .chat-sound-bar { background: #2b2d31; border-bottom-color: #1f2023; }
    #chat-panel.discord-mode .chat-sound-select { background: #1e1f22; border-color: #3f4147; color: #dbdee1; }
    :root[data-theme="light"] #chat-panel.discord-mode .chat-sound-bar { background: #f2f3f5; border-bottom-color: #e3e5e8; }
    :root[data-theme="light"] #chat-panel.discord-mode .chat-sound-select { background: #ffffff; border-color: #d4d7dc; color: #060607; }
    .dm-bar { padding: 0.65rem 0.75rem; border-bottom: 1px solid var(--border); background: var(--bg-input); display: flex; flex-direction: column; gap: 0.4rem; }
    .chat-messages { flex: 1; overflow-y: auto; padding: 0.85rem; display: flex; flex-direction: column; gap: 0.65rem; }
    .msg-item { display: flex; flex-direction: column; max-width: 88%; align-self: flex-start; contain: layout style; content-visibility: auto; contain-intrinsic-size: 48px; }
    .msg-item.self { align-self: flex-end; }
    .msg-meta { font-size: 0.72rem; color: var(--text-muted); margin-bottom: 3px; }
    .msg-item.self .msg-meta { text-align: right; }
    .msg-bubble { background: var(--msg-bg); color: var(--msg-text); padding: 0.55rem 0.8rem; border-radius: 12px; font-size: 0.88rem; line-height: 1.35; word-break: break-word; }
    .msg-item.self .msg-bubble { background: #1a73e8; color: #fff; }
    .msg-item.dm .msg-bubble { border: 1px solid #a855f7; }
    .msg-item.dm:not(.self) .msg-bubble { background: var(--dm-bg); cursor: pointer; }
    .dm-tag { display: inline-block; font-size: 0.68rem; background: #7e22ce; color: #fff; padding: 1px 5px; border-radius: 4px; margin-right: 4px; }
    .msg-attachments { display: flex; flex-direction: column; gap: 0.45rem; margin-top: 0.35rem; }
    .msg-attachments.no-text { margin-top: 0; }
    .msg-img-wrap { display: flex; flex-direction: column; gap: 4px; }
    .msg-img-thumb { max-width: 220px; max-height: 190px; border-radius: 8px; object-fit: cover; cursor: pointer; border: 1px solid rgba(255, 255, 255, 0.16); background: #000; }
    .msg-file-card { display: flex; align-items: center; justify-content: space-between; gap: 0.5rem; background: rgba(0, 0, 0, 0.22); border: 1px solid rgba(255, 255, 255, 0.14); padding: 0.45rem 0.55rem; border-radius: 8px; min-width: 190px; }
    :root[data-theme="light"] .msg-item:not(.self) .msg-file-card { background: rgba(15, 23, 42, 0.06); border-color: rgba(15, 23, 42, 0.14); }
    .msg-file-info { display: flex; flex-direction: column; min-width: 0; flex: 1; }
    .msg-file-name { font-size: 0.8rem; font-weight: 600; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .msg-file-size { font-size: 0.7rem; opacity: 0.78; }
    .msg-file-actions { display: flex; gap: 4px; flex-shrink: 0; }
    .msg-file-actions a { padding: 0.25rem 0.45rem; font-size: 0.72rem; border-radius: 6px; }
    .chat-attach-preview { padding: 0.45rem 0.7rem; border-top: 1px solid var(--border); background: var(--bg-input); display: flex; gap: 0.45rem; flex-wrap: wrap; max-height: 115px; overflow-y: auto; }
    .attach-chip { display: flex; align-items: center; gap: 0.4rem; background: var(--bg-surface); border: 1px solid var(--border-strong); border-radius: 8px; padding: 0.28rem 0.45rem; max-width: 195px; }
    .attach-chip img { width: 28px; height: 28px; border-radius: 4px; object-fit: cover; flex-shrink: 0; }
    .attach-chip-meta { display: flex; flex-direction: column; min-width: 0; flex: 1; }
    .attach-chip-name { font-size: 0.75rem; font-weight: 600; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .attach-chip-size { font-size: 0.67rem; color: var(--text-muted); }
    .attach-chip-rm { background: transparent; color: var(--text-muted); padding: 0 4px; font-size: 0.85rem; }
    .emoji-picker { position: absolute; bottom: 58px; left: 0.65rem; right: 0.65rem; background: var(--bg-drawer); border: 1px solid var(--border-strong); border-radius: 12px; padding: 0.55rem; z-index: 20; box-shadow: 0 12px 28px rgba(0, 0, 0, 0.45); max-height: 220px; overflow-y: auto; }
    .emoji-grid { display: grid; grid-template-columns: repeat(8, 1fr); gap: 4px; }
    .emoji-opt { background: transparent; padding: 0.3rem; font-size: 1.2rem; border-radius: 6px; line-height: 1.1; }
    .emoji-opt:hover { background: var(--bg-react-hover); }
    .chat-input-row { padding: 0.65rem; border-top: 1px solid var(--border); display: flex; gap: 0.35rem; align-items: center; background: var(--bg-input); }
    .chat-icon-btn { padding: 0.48rem 0.55rem; font-size: 1rem; line-height: 1; flex-shrink: 0; border-radius: 999px; }
    .chat-input-row input[type="text"] { flex: 1; min-width: 0; padding: 0.5rem 0.8rem; font-size: 0.9rem; border-radius: 999px; }
    /* Discord-Style Chat View */
    .discord-workspace { flex: 1; display: flex; flex-direction: column; min-height: 0; position: relative; }
    .discord-main-col { flex: 1; display: flex; flex-direction: column; min-width: 0; min-height: 0; position: relative; }
    #chat-panel.discord-mode { width: clamp(430px, 38vw, 580px); background: #313338; border-color: #1e1f22; }
    #chat-panel.discord-mode.discord-expanded { width: min(72vw, 920px); }
    #chat-panel.discord-mode .discord-workspace { flex-direction: row; }
    .discord-top-bar { height: 46px; padding: 0 0.75rem; background: #313338; border-bottom: 1px solid #1f2023; display: flex; align-items: center; justify-content: space-between; gap: 0.5rem; flex-shrink: 0; }
    .discord-top-left { display: flex; align-items: center; gap: 0.4rem; min-width: 0; overflow: hidden; }
    .discord-hash { font-size: 1.15rem; font-weight: 700; color: #80848e; }
    .discord-channel-title { font-weight: 700; font-size: 0.94rem; color: #f2f3f5; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .discord-channel-topic { font-size: 0.76rem; color: #949ba4; border-left: 1px solid #3f4147; padding-left: 0.5rem; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .discord-sidebar { width: 178px; background: #2b2d31; border-right: 1px solid #1f2023; display: flex; flex-direction: column; flex-shrink: 0; min-height: 0; }
    .discord-server-hdr { padding: 0.65rem 0.75rem; font-weight: 700; font-size: 0.86rem; color: #f2f3f5; border-bottom: 1px solid #1f2023; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .discord-sidebar-scroll { flex: 1; overflow-y: auto; padding: 0.5rem 0.4rem; display: flex; flex-direction: column; gap: 2px; }
    .discord-cat { font-size: 0.68rem; font-weight: 700; color: #949ba4; letter-spacing: 0.04em; padding: 0.3rem 0.4rem; display: flex; justify-content: space-between; align-items: center; }
    .discord-channel-btn, .discord-dm-btn { width: 100%; justify-content: space-between; background: transparent; color: #949ba4; padding: 0.4rem 0.5rem; border-radius: 6px; font-size: 0.83rem; font-weight: 500; text-align: left; }
    .discord-channel-btn:hover, .discord-dm-btn:hover { background: #35373c; color: #dbdee1; }
    .discord-channel-btn.active-ch, .discord-dm-btn.active-ch { background: #404249; color: #ffffff; font-weight: 600; }
    .discord-ch-sym { color: #80848e; font-weight: 700; margin-right: 3px; }
    .discord-dm-search { padding: 0.3rem 0.45rem !important; font-size: 0.76rem !important; margin-bottom: 4px; background: #1e1f22 !important; border-color: #1e1f22 !important; color: #dbdee1 !important; border-radius: 5px !important; }
    .discord-dm-list { display: flex; flex-direction: column; gap: 2px; }
    .discord-dm-user { display: flex; align-items: center; gap: 0.45rem; min-width: 0; flex: 1; }
    .discord-av-wrap { position: relative; flex-shrink: 0; }
    .discord-online-dot { position: absolute; right: -1px; bottom: -1px; width: 9px; height: 9px; border-radius: 50%; background: #23a55a; border: 2px solid #2b2d31; }
    .discord-dm-name { white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .discord-dm-btn .badge { margin-left: 6px; flex-shrink: 0; font-size: 0.68rem; padding: 1px 6px; }
    .discord-dm-btn.has-unread { color: #ffffff; font-weight: 700; background: rgba(234, 67, 53, 0.14); }
    :root[data-theme="light"] .discord-dm-btn.has-unread { color: #060607; background: rgba(234, 67, 53, 0.12); }
    .dm-unread-pills { display: flex; flex-wrap: wrap; gap: 4px; align-items: center; }
    .dm-unread-pill { padding: 0.2rem 0.55rem; font-size: 0.74rem; border-radius: 999px; background: #ea4335; color: #fff; font-weight: 700; }
    .discord-user-card { background: #232428; padding: 0.45rem 0.55rem; display: flex; align-items: center; gap: 0.5rem; border-top: 1px solid #1f2023; flex-shrink: 0; }
    .discord-self-meta { min-width: 0; flex: 1; }
    .discord-self-name { font-size: 0.8rem; font-weight: 700; color: #f2f3f5; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .discord-self-status { font-size: 0.68rem; color: #949ba4; }
    #chat-panel.discord-mode .chat-messages { padding: 0.65rem 0; gap: 0; background: #313338; }
    .discord-welcome { padding: 0.9rem 1rem 0.75rem; margin-bottom: 0.45rem; border-bottom: 1px solid #3f4147; }
    .discord-welcome-ico { width: 52px; height: 52px; border-radius: 50%; background: #41434a; color: #fff; font-size: 1.75rem; font-weight: 700; display: flex; align-items: center; justify-content: center; margin-bottom: 0.55rem; }
    .discord-welcome h3 { margin: 0 0 0.25rem; font-size: 1.15rem; color: #f2f3f5; }
    .discord-welcome p { margin: 0; font-size: 0.82rem; color: #949ba4; }
    .discord-msg { display: flex; align-items: flex-start; gap: 0.75rem; padding: 0.45rem 0.95rem 0.25rem; margin-top: 0.4rem; position: relative; transition: background 0.1s; contain: layout style; content-visibility: auto; contain-intrinsic-size: 52px; }
    .discord-msg:hover { background: rgba(255, 255, 255, 0.03); }
    .discord-msg.compact-msg { margin-top: 0; padding-top: 0.12rem; padding-bottom: 0.12rem; }
    .discord-msg-avatar { width: 38px; height: 38px; border-radius: 50%; flex-shrink: 0; cursor: pointer; border: none; }
    .discord-gutter-ts { width: 38px; flex-shrink: 0; font-size: 0.65rem; color: #949ba4; text-align: right; padding-top: 3px; opacity: 0; user-select: none; }
    .discord-msg.compact-msg:hover .discord-gutter-ts { opacity: 1; }
    .discord-msg-body { flex: 1; min-width: 0; }
    .discord-msg-header { display: flex; align-items: baseline; flex-wrap: wrap; gap: 0.4rem; margin-bottom: 2px; }
    .discord-author { font-weight: 600; font-size: 0.92rem; color: #f2f3f5; cursor: pointer; }
    .discord-author:hover { text-decoration: underline; }
    .discord-author.is-host { color: #f0b232; }
    .discord-author.is-self { color: #8ab4f8; }
    .discord-role-badge { background: #5865f2; color: #fff; font-size: 0.62rem; font-weight: 700; padding: 1px 5px; border-radius: 4px; text-transform: uppercase; letter-spacing: 0.03em; }
    .discord-ts { font-size: 0.7rem; color: #949ba4; }
    .discord-msg-text { font-size: 0.9rem; line-height: 1.38; color: #dbdee1; word-break: break-word; white-space: pre-wrap; }
    #chat-panel.discord-mode .chat-input-row { background: #313338; border-top: none; padding: 0.55rem 0.8rem 0.75rem; }
    #chat-panel.discord-mode .chat-input-row input[type="text"] { background: #383a40; border-color: #383a40; color: #dbdee1; border-radius: 8px; padding: 0.62rem 0.85rem; }
    #chat-panel.discord-mode #send-chat-btn { background: #5865f2; color: #fff; border-radius: 8px; }
    #chat-panel.discord-mode .chat-icon-btn { background: #383a40; color: #b5bac1; border-radius: 8px; }
    :root[data-theme="light"] #chat-panel.discord-mode { background: #ffffff; border-color: #e3e5e8; }
    :root[data-theme="light"] .discord-top-bar { background: #ffffff; border-bottom-color: #e3e5e8; }
    :root[data-theme="light"] .discord-channel-title, :root[data-theme="light"] .discord-welcome h3, :root[data-theme="light"] .discord-author, :root[data-theme="light"] .discord-server-hdr, :root[data-theme="light"] .discord-self-name { color: #060607; }
    :root[data-theme="light"] .discord-sidebar { background: #f2f3f5; border-right-color: #e3e5e8; }
    :root[data-theme="light"] .discord-server-hdr { border-bottom-color: #e3e5e8; }
    :root[data-theme="light"] .discord-channel-btn:hover, :root[data-theme="light"] .discord-dm-btn:hover { background: #e3e5e8; color: #060607; }
    :root[data-theme="light"] .discord-channel-btn.active-ch, :root[data-theme="light"] .discord-dm-btn.active-ch { background: #d4d7dc; color: #060607; }
    :root[data-theme="light"] .discord-user-card { background: #ebedef; border-top-color: #e3e5e8; }
    :root[data-theme="light"] .discord-online-dot { border-color: #f2f3f5; }
    :root[data-theme="light"] .discord-dm-search { background: #e3e5e8 !important; border-color: #d4d7dc !important; color: #060607 !important; }
    :root[data-theme="light"] #chat-panel.discord-mode .chat-messages, :root[data-theme="light"] #chat-panel.discord-mode .chat-input-row { background: #ffffff; }
    :root[data-theme="light"] .discord-welcome { border-bottom-color: #e3e5e8; }
    :root[data-theme="light"] .discord-welcome-ico { background: #e3e5e8; color: #313338; }
    :root[data-theme="light"] .discord-msg:hover { background: rgba(6, 6, 7, 0.03); }
    :root[data-theme="light"] .discord-msg-text { color: #2e3338; }
    :root[data-theme="light"] #chat-panel.discord-mode .chat-input-row input[type="text"], :root[data-theme="light"] #chat-panel.discord-mode .chat-icon-btn { background: #ebedef; border-color: #ebedef; color: #2e3338; }

    @media (max-width: 900px) {
      .hide-sm { display: none !important; }
      .mobile-only { display: inline-flex !important; }
      #mobile-view-bar { display: flex; }
      #banner-container { top: calc(48px + env(safe-area-inset-top)); }
      input[type="text"], input[type="email"], input[type="password"], input[type="datetime-local"], select, textarea { font-size: 16px; }
      #lobby-view { margin: 0; padding: 64px 0 2.5rem; gap: 1rem; }
      #hero-home, #lobby-home-sections { padding: 0 0.85rem; }
      #direct-room-card, #event-hub-card { width: calc(100% - 1.7rem); }
      .lobby-header h1 { font-size: 1.25rem; }
      .profile-setup { width: 100%; }
      .meeting-item { flex-direction: column; align-items: stretch; padding: 0.85rem; }
      .meeting-meta { flex: none; width: 100%; }
      .meeting-item > .row { width: 100%; justify-content: flex-start; gap: 0.45rem; }
      .meeting-item > .row > button,
      .meeting-item > .row > .btn-link { flex: 1 1 calc(50% - 0.45rem); min-width: 110px; padding: 0.5rem 0.65rem; font-size: 0.82rem; }
      #call-view { padding-top: 42px; }
      #controls-dock { display: flex; justify-content: center; align-items: center; padding: 0.45rem 0.55rem calc(0.5rem + env(safe-area-inset-bottom)); gap: 0.35rem; }
      .meet-bar-left { position: fixed; top: 0; left: 0; right: 0; height: 42px; padding: 0 124px 0 10px; background: var(--bg-page); border-bottom: 1px solid var(--border); z-index: 30; justify-content: flex-start; gap: 0.4rem; }
      .meet-bar-right { position: fixed; top: 2px; right: 6px; z-index: 33; gap: 0.1rem; }
      .meet-right-btn { width: 36px; height: 36px; font-size: 0.96rem; }
      .call-title-inline { max-width: 30vw; font-size: 0.86rem; }
      .primary-controls { flex: 1; justify-content: center; gap: 0.4rem; }
      .meet-btn { height: 40px; min-width: 40px; padding: 0 0.7rem; font-size: 0.82rem; }
      .meet-btn.icon-only { width: 40px; padding: 0; font-size: 1.02rem; }
      #leave-btn.meet-hangup { width: 52px; height: 40px; }
      .secondary-controls { bottom: 64px; width: calc(100vw - 16px); }
      .secondary-controls button, .secondary-controls select { flex: 1 1 44%; font-size: 0.82rem; }
      #video-grid { padding: 8px 8px 56px; }
      #video-grid.mode-grid { gap: 8px; align-content: start; }
      #video-grid.mode-compact { grid-template-columns: repeat(auto-fill, minmax(105px, 1fr)); gap: 5px; }
      #video-grid.mode-speaker { grid-template-columns: repeat(auto-fill, minmax(130px, 1fr)); gap: 6px; }
      #video-grid.mode-speaker .video-tile.featured-tile { max-height: 36dvh; }
      #video-grid.mode-sidebar { grid-template-columns: minmax(0, 1fr) 110px; gap: 6px; }
      #video-grid.mode-sidebar .video-tile { grid-column: 2; }
      #video-grid.mode-sidebar .video-tile.featured-tile { grid-column: 1; grid-row: 1 / span 24; position: sticky; top: 0; max-height: 44dvh; }
      .pin-btn, .snap-btn, .tile-mute-btn, .tile-kick-btn { opacity: 0.85; padding: 2px 6px; font-size: 0.7rem; }
      .avatar-circle.large { width: 48px; height: 48px; font-size: 1rem; }
      .video-tile .avatar-circle.large.has-img,
      .video-tile .avatar-circle.large:has(img) { width: min(88cqh, 92cqw); height: min(88cqh, 92cqw); border-radius: 0; border: none; }
      .placeholder.has-avatar-img .ph-text { font-size: 0.68rem; padding: 2px 6px; bottom: 5px; right: 6px; }
      .placeholder { font-size: 0.74rem; gap: 0.4rem; }
      .label { font-size: 0.72rem; padding: 2px 6px; bottom: 5px; left: 6px; }
      #stage.has-screen-share #screen-stage { flex: 1 1 0%; min-height: 190px; max-height: 58dvh; }
      #stage.has-screen-share #video-grid { flex: 0 0 auto; max-height: 28dvh; padding: 6px 8px 50px; }
      #screen-stage { flex: 0 0 auto; min-height: 0; max-height: 58dvh; margin: 6px 8px 0; padding: 0.45rem 0.6rem; }
      #screen-stage video { max-height: none; }
      #whiteboard-stage { max-height: 54dvh; margin: 6px 8px 0; padding: 0.45rem 0.55rem; }
      .wb-canvas-wrap { max-height: 36dvh; }
      #reaction-bar { bottom: 6px; padding: 4px 8px; gap: 2px; max-width: 96vw; overflow-x: auto; }
      .react-btn { width: 34px; height: 34px; font-size: 1.15rem; }
      #pagination-bar { bottom: 52px; left: 8px; }
      #caption-bar { bottom: 58px; font-size: 0.84rem; padding: 0.4rem 0.75rem; }
      .side-panel { position: absolute; inset: 0; width: 100%; max-width: 100%; margin: 0; height: 100%; border-radius: 0; z-index: 35; }
      #chat-panel.discord-mode, #chat-panel.discord-mode.discord-expanded { width: 100%; max-width: 100%; }
      #chat-panel.discord-mode .discord-sidebar { position: absolute; left: 0; top: 0; bottom: 0; z-index: 25; width: 215px; box-shadow: 8px 0 24px rgba(0, 0, 0, 0.55); transform: translateX(-105%); transition: transform 0.18s ease; }
      #chat-panel.discord-mode.channels-open .discord-sidebar { transform: translateX(0); }
    }
    /* Top Fixed Glass Navigation Bar (Always Shows When Scrolling) */
    #site-nav.site-nav {
      position: fixed;
      top: 0;
      left: 0;
      right: 0;
      z-index: 45;
      width: 100%;
      background: rgba(7, 11, 16, 0.82);
      backdrop-filter: blur(16px);
      -webkit-backdrop-filter: blur(16px);
      border-bottom: 1px solid rgba(0, 238, 255, 0.14);
      transition: background 0.25s ease, box-shadow 0.25s ease;
    }
    #site-nav.site-nav.is-scrolled {
      background: rgba(7, 11, 16, 0.95);
      box-shadow: 0 10px 30px rgba(0, 0, 0, 0.48);
    }
    .site-nav-inner {
      max-width: 1180px;
      margin: 0 auto;
      padding: 0.7rem 1.25rem;
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 1rem;
      flex-wrap: wrap;
      position: relative;
    }
    .nav-left-group {
      display: inline-flex;
      align-items: center;
      gap: 0.6rem;
    }
    .nav-hamburger {
      display: none;
      width: 38px;
      height: 38px;
      padding: 0;
      border-radius: 10px;
      background: rgba(255, 255, 255, 0.06);
      border: 1px solid rgba(0, 238, 255, 0.28);
      color: #e2e8f0;
      font-size: 1.2rem;
      line-height: 1;
      box-shadow: none;
    }
    .nav-hamburger:hover:not(:disabled) {
      background: rgba(0, 240, 255, 0.12);
      border-color: rgba(0, 240, 255, 0.55);
    }
    .nav-brand {
      display: inline-flex;
      align-items: center;
      gap: 0.55rem;
      color: #f1f5f9;
      font-weight: 800;
      font-size: 1.05rem;
      letter-spacing: 0.06em;
      text-decoration: none;
      cursor: pointer;
    }
    .nav-links { display: flex; align-items: center; gap: 0.35rem; flex-wrap: wrap; }
    .nav-link {
      background: transparent !important;
      color: #cbd5e1 !important;
      box-shadow: none !important;
      padding: 0.45rem 0.85rem;
      border-radius: 999px;
      font-size: 0.9rem;
      font-weight: 600;
      border: 1px solid transparent;
      transition: color 0.2s ease, background 0.2s ease, border-color 0.2s ease;
    }
    .nav-link:hover, .nav-link.nav-active {
      color: #00f0ff !important;
      background: rgba(0, 240, 255, 0.1) !important;
      border-color: rgba(0, 240, 255, 0.25);
    }
    .nav-cta { padding: 0.48rem 1rem !important; border-radius: 999px !important; font-size: 0.86rem !important; font-weight: 700 !important; }

    /* Split-Screen Hero + Photo Showcase + Login View (Fire-Hub) */
    #lobby-view.is-auth-view { max-width: none; width: 100%; margin: 0; padding: 60px 0 3rem; gap: 0; }
    #lobby-view.is-auth-view #hero-home {
      max-width: none;
      width: 100%;
      margin: 0;
      padding: 0;
      min-height: calc(100vh - 60px);
      min-height: calc(100dvh - 60px);
      display: grid;
      grid-template-columns: minmax(0, 1.35fr) minmax(420px, 0.9fr);
      grid-template-rows: 1fr;
      align-items: stretch;
    }
    #lobby-view.is-auth-view #lobby-header.auth-centered {
      grid-column: 1;
      grid-row: 1;
      display: flex;
      flex-direction: column;
      align-items: center;
      justify-content: center;
      text-align: left;
      padding: 2rem clamp(1.5rem, 3.8vw, 4rem);
      gap: 1.15rem;
    }
    #lobby-header:not(.auth-centered) .hero-split { display: block; max-width: none; }
    .hero-split {
      width: 100%;
      max-width: 540px;
      margin: 0 auto;
      display: flex;
      flex-direction: column;
      align-items: stretch;
      gap: 1.05rem;
    }
    .hero-copy {
      width: 100%;
      display: flex;
      flex-direction: column;
      align-items: flex-start;
      justify-content: center;
      gap: 0.78rem;
      min-width: 0;
      padding: 0;
      background: transparent;
      border: none;
      box-shadow: none;
      backdrop-filter: none;
      -webkit-backdrop-filter: none;
    }
    .hero-visual {
      width: 100%;
      min-width: 0;
      display: flex;
      align-items: center;
      justify-content: center;
    }
    .hero-visual-card {
      position: relative;
      width: 100%;
      border-radius: 18px;
      overflow: hidden;
      border: 1px solid rgba(0, 238, 255, 0.34);
      background: #0b131b;
      box-shadow: 0 24px 60px rgba(0, 0, 0, 0.65), 0 0 38px rgba(0, 229, 255, 0.16);
      aspect-ratio: 16 / 10;
      transition: transform 0.3s ease, box-shadow 0.3s ease, border-color 0.3s ease;
    }
    .hero-visual-card:hover {
      transform: translateY(-4px);
      border-color: rgba(0, 240, 255, 0.62);
      box-shadow: 0 28px 68px rgba(0, 0, 0, 0.72), 0 0 48px rgba(0, 229, 255, 0.24);
    }
    .hero-visual-card img {
      width: 100%;
      height: 100%;
      object-fit: cover;
      object-position: center center;
      transform: scale(1.03);
      transform-origin: center center;
      transition: transform 0.35s ease;
      display: block;
    }
    .hero-visual-card:hover img {
      transform: scale(1.07);
    }
    .hero-visual-card::after {
      content: "";
      position: absolute;
      inset: 0;
      pointer-events: none;
      background:
        linear-gradient(90deg, rgba(8, 14, 20, 0.35) 0%, transparent 18%, transparent 82%, rgba(8, 14, 20, 0.35) 100%),
        linear-gradient(180deg, transparent 55%, rgba(6, 11, 16, 0.88) 100%);
    }
    .hero-visual-caption {
      position: absolute;
      left: 14px;
      right: 14px;
      bottom: 12px;
      z-index: 2;
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 0.5rem;
      color: #f1f5f9;
      font-size: 0.78rem;
      font-weight: 600;
      text-shadow: 0 2px 8px rgba(0, 0, 0, 0.8);
    }
    .hero-live-pill {
      display: inline-flex;
      align-items: center;
      gap: 5px;
      padding: 3px 9px;
      border-radius: 999px;
      background: rgba(6, 182, 212, 0.24);
      border: 1px solid rgba(0, 240, 255, 0.48);
      color: #a5f3fc;
      font-size: 0.72rem;
      font-weight: 700;
      backdrop-filter: blur(6px);
      white-space: nowrap;
    }
    .hero-badge {
      display: inline-flex;
      align-items: center;
      gap: 0.45rem;
      padding: 0.35rem 0.85rem;
      border-radius: 999px;
      background: rgba(0, 240, 255, 0.12);
      border: 1px solid rgba(0, 240, 255, 0.35);
      color: #67e8f9;
      font-size: 0.8rem;
      font-weight: 700;
      letter-spacing: 0.03em;
    }
    #lobby-header.auth-centered h1 { gap: 0.9rem !important; justify-content: flex-start !important; }
    #lobby-header.auth-centered h1 img {
      width: 60px;
      height: 60px;
      border-radius: 16px !important;
      box-shadow: 0 0 28px rgba(0, 240, 255, 0.35), 0 8px 24px rgba(0, 0, 0, 0.6);
    }
    #lobby-header.auth-centered .brand-main {
      font-size: clamp(2rem, 3.2vw, 3rem);
      font-weight: 800;
      letter-spacing: 0.08em;
      text-transform: uppercase;
      color: #e6fbff;
      text-shadow: 0 0 26px rgba(0, 240, 255, 0.42), 0 6px 20px rgba(0, 0, 0, 0.75);
    }
    #lobby-header.auth-centered .brand-sub { display: none; }
    .hero-headline {
      margin: 0;
      font-size: clamp(1.35rem, 2.05vw, 1.85rem);
      font-weight: 700;
      line-height: 1.25;
      color: #f8fafc;
      text-shadow: 0 2px 16px rgba(0, 0, 0, 0.7);
    }
    .hero-desc { margin: 0; font-size: 0.93rem; line-height: 1.58; color: #e2e8f0; text-shadow: 0 2px 14px rgba(0, 0, 0, 0.85); }
    #lobby-view.is-auth-view #auth-card {
      grid-column: 2;
      grid-row: 1;
      max-width: none;
      width: 100%;
      margin: 0;
      padding: 2.5rem 2rem;
      border-radius: 0;
      border: none;
      border-left: 1px solid rgba(0, 238, 255, 0.14);
      background: linear-gradient(135deg, rgba(7, 12, 16, 0.76) 0%, rgba(10, 15, 20, 0.94) 55%, rgba(8, 12, 16, 0.97) 100%);
      backdrop-filter: blur(18px);
      -webkit-backdrop-filter: blur(18px);
      display: flex;
      flex-direction: column;
      align-items: center;
      justify-content: center;
      gap: 0.45rem;
      box-shadow: -24px 0 60px rgba(0, 0, 0, 0.55);
    }
    .auth-heading-wrap { width: 100%; max-width: 460px; text-align: center; margin-bottom: 1.1rem; }
    .auth-heading-wrap h2 { margin: 0 0 0.4rem; font-size: 2.15rem; font-weight: 700; color: #f8fafc; }
    .auth-lead { font-size: 1rem; color: #94a3b8; }
    .auth-inner-box {
      width: 100%;
      max-width: 460px;
      background: rgba(17, 25, 34, 0.68);
      border: 1px solid rgba(255, 255, 255, 0.09);
      border-radius: 20px;
      padding: 2rem 1.75rem;
      display: flex;
      flex-direction: column;
      gap: 0.95rem;
      box-shadow: 0 20px 50px rgba(0, 0, 0, 0.45), inset 0 1px 0 rgba(255, 255, 255, 0.06);
      transition: box-shadow 0.25s, border-color 0.25s;
    }
    .pulse-cyan {
      border-color: #00f0ff !important;
      box-shadow: 0 0 0 3px rgba(0, 240, 255, 0.32), 0 0 34px rgba(0, 240, 255, 0.28) !important;
    }
    #lobby-view.is-auth-view .oauth-stack { gap: 0.85rem; }
    #lobby-view.is-auth-view .oauth-pill-btn {
      padding: 1.05rem 1.25rem;
      font-size: 1.05rem;
      border-radius: 12px;
      gap: 12px;
      background: rgba(255, 255, 255, 0.03);
      border: 1px solid rgba(255, 255, 255, 0.14);
      color: #f1f5f9;
      transition: border-color 0.15s, background 0.15s, box-shadow 0.15s, transform 0.12s;
    }
    #lobby-view.is-auth-view .oauth-pill-btn svg { width: 24px; height: 24px; }
    #lobby-view.is-auth-view .oauth-pill-btn:hover:not(:disabled) {
      background: rgba(0, 240, 255, 0.09);
      border-color: rgba(0, 240, 255, 0.55);
      box-shadow: 0 0 18px rgba(0, 240, 255, 0.18);
      transform: translateY(-1px);
    }

    /* About, Features & Support Sections */
    .info-section { max-width: 1080px; width: 100%; margin: 0 auto; padding: 3.5rem 1.25rem 0.5rem; scroll-margin-top: 76px; }
    .section-hdr { text-align: center; margin-bottom: 1.65rem; }
    .section-kicker { font-size: 0.78rem; font-weight: 700; text-transform: uppercase; letter-spacing: 0.1em; color: #22d3ee; margin-bottom: 0.35rem; }
    .section-hdr h2 { margin: 0 0 0.45rem; font-size: clamp(1.45rem, 2.5vw, 1.95rem); color: #f8fafc; }
    .section-hdr p { margin: 0 auto; max-width: 620px; font-size: 0.94rem; color: #cbd5e1; line-height: 1.55; }
    .about-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(220px, 1fr)); gap: 1rem; }
    .stat-card { text-align: center; align-items: center; padding: 1.35rem 1rem !important; }
    .stat-num { font-size: 1.75rem; font-weight: 800; color: #00f0ff; }
    .features-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(270px, 1fr)); gap: 1.1rem; }
    .feature-card { cursor: pointer; transition: transform 0.2s ease, border-color 0.2s ease, box-shadow 0.2s ease; }
    .feature-card:hover { transform: translateY(-3px); border-color: rgba(0, 240, 255, 0.5) !important; box-shadow: 0 14px 36px rgba(0, 240, 255, 0.12) !important; }
    .feature-icon { font-size: 1.65rem; line-height: 1; }
    .feature-cta { font-size: 0.84rem; font-weight: 700; color: #22d3ee; margin-top: auto; }
    .support-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(300px, 1fr)); gap: 1.25rem; align-items: start; }
    .faq-item { border-bottom: 1px solid rgba(148, 163, 184, 0.16); padding: 0.65rem 0; }
    .faq-item:last-child { border-bottom: none; }
    .faq-q { width: 100%; justify-content: space-between; text-align: left; background: transparent !important; color: var(--text-heading) !important; box-shadow: none !important; padding: 0.35rem 0; font-size: 0.92rem; }
    .faq-a { font-size: 0.85rem; color: var(--text-muted); line-height: 1.5; padding: 0.45rem 0 0.25rem; }

    @media (max-width: 1200px) {
      #lobby-view.is-auth-view #hero-home { grid-template-columns: 1fr 1fr; }
      .hero-split { max-width: 480px; gap: 1rem; }
      .hero-visual-card { aspect-ratio: 16 / 9; }
    }

    @media (max-width: 900px) {
      .site-nav-inner { padding: 0.55rem 0.85rem; gap: 0.5rem; flex-wrap: nowrap; }
      .nav-hamburger { display: inline-flex; align-items: center; justify-content: center; }
      .nav-brand span { display: none; }
      .nav-links {
        display: none;
        position: absolute;
        top: 100%;
        left: 0;
        right: 0;
        flex-direction: column;
        align-items: stretch;
        gap: 0.35rem;
        padding: 0.75rem 0.9rem 0.9rem;
        background: rgba(7, 11, 16, 0.97);
        backdrop-filter: blur(18px);
        -webkit-backdrop-filter: blur(18px);
        border-bottom: 1px solid rgba(0, 238, 255, 0.22);
        box-shadow: 0 14px 32px rgba(0, 0, 0, 0.65);
        z-index: 44;
      }
      .nav-links.open { display: flex; animation: popIn 0.14s ease-out; }
      .nav-links .nav-link { width: 100%; justify-content: flex-start; padding: 0.65rem 0.9rem; font-size: 0.92rem; border-radius: 10px; }
      .nav-cta { padding: 0.42rem 0.9rem !important; font-size: 0.82rem !important; white-space: nowrap; }
      #lobby-view { padding: 64px 0 2.5rem; gap: 1rem; }
      #lobby-view.is-auth-view { padding: 60px 0 2.5rem; }
      #lobby-view.is-auth-view #hero-home { grid-template-columns: 1fr; grid-template-rows: auto auto; min-height: auto; padding: 1.25rem 0.9rem 1rem; gap: 1.25rem; }
      #lobby-view.is-auth-view #lobby-header.auth-centered { grid-column: 1; grid-row: 1; align-items: center; text-align: center; padding: 0.5rem 0; }
      .hero-split { max-width: 440px; }
      .hero-copy { align-items: center; text-align: center; padding: 0; }
      .hero-visual-card { aspect-ratio: 16 / 9; margin: 0 auto; }
      #lobby-header.auth-centered h1 { justify-content: center !important; }
      #lobby-header.auth-centered h1 img { width: 46px; height: 46px; }
      #lobby-view.is-auth-view #auth-card {
        grid-column: 1; grid-row: 2;
        background: transparent; backdrop-filter: none; -webkit-backdrop-filter: none;
        border-left: none; box-shadow: none; padding: 0; justify-content: flex-start;
      }
    }

    /* Minimalist Single-Line Footer */
    #lobby-view,
    #lobby-view.is-auth-view {
      flex: 1;
      padding-bottom: 0;
    }
    @media (max-width: 900px) {
      #lobby-view,
      #lobby-view.is-auth-view {
        padding-bottom: 0;
      }
    }
    #site-footer {
      margin-top: auto;
      width: 100%;
      padding: 1.35rem 1.25rem;
      background: rgba(7, 11, 16, 0.78);
      backdrop-filter: blur(12px);
      -webkit-backdrop-filter: blur(12px);
      border-top: 1px solid rgba(148, 163, 184, 0.16);
      display: flex;
      justify-content: center;
      align-items: center;
      flex-wrap: wrap;
      gap: 0.4rem 1.5rem;
      text-align: center;
      font-size: 0.84rem;
      color: #9aa0a6;
    }
    :root[data-theme="light"] #site-footer {
      background: #ffffff;
      border-top: 1px solid #dadce0;
      color: #5f6368;
    }
    .footer-copy-group {
      display: inline-flex;
      align-items: center;
      flex-wrap: wrap;
      justify-content: center;
      gap: 0.35rem;
    }
    #lobby-view #site-footer .footer-policy-btn {
      background: transparent !important;
      box-shadow: none !important;
      border: none;
      padding: 0;
      margin: 0;
      font-size: 0.84rem;
      font-weight: 500;
      color: #cbd5e1;
      cursor: pointer;
    }
    #lobby-view #site-footer .footer-policy-btn:hover {
      color: #22d3ee;
      text-decoration: underline;
    }
    :root[data-theme="light"] #lobby-view #site-footer .footer-policy-btn {
      color: #3c4043;
    }
    :root[data-theme="light"] #lobby-view #site-footer .footer-policy-btn:hover {
      color: #1a73e8;
    }
    #lobby-view #site-footer #footer-lang-select {
      width: auto;
      padding: 0.15rem 0.25rem;
      border: none;
      background: transparent !important;
      box-shadow: none !important;
      font-size: 0.84rem;
      font-weight: 600;
      color: #22d3ee;
      cursor: pointer;
    }
    :root[data-theme="light"] #lobby-view #site-footer #footer-lang-select {
      color: #0e72ed;
    }
    #lobby-view #site-footer #footer-lang-select option {
      background: #101821;
      color: #e8eaed;
    }
    :root[data-theme="light"] #lobby-view #site-footer #footer-lang-select option {
      background: #ffffff;
      color: #202124;
    }
    #legal-modal {
      position: fixed;
      inset: 0;
      background: rgba(0, 0, 0, 0.82);
      z-index: 65;
      display: flex;
      align-items: center;
      justify-content: center;
      padding: 1rem;
    }

    /* In-App Floating Marker Overlay & Toolbar */
    #app-ink-canvas {
      position: fixed; inset: 0; width: 100vw; height: 100vh; height: 100dvh;
      z-index: 61; pointer-events: none; touch-action: none;
    }
    #app-ink-canvas.draw-active { pointer-events: auto; cursor: crosshair; }
    #app-marker-bar {
      position: fixed; top: 14px; left: 50%; transform: translateX(-50%);
      z-index: 63; max-width: 96vw; background: #111827;
      border: 1px solid rgba(138, 180, 248, 0.45); border-radius: 10px;
      padding: 5px 8px; display: flex; align-items: center; gap: 4px; flex-wrap: wrap;
      box-shadow: 0 12px 32px rgba(0, 0, 0, 0.65); color: #f8fafc;
      user-select: none; -webkit-user-select: none;
    }
    .am-drag {
      display: inline-flex; align-items: center; padding: 4px 6px;
      font-size: 0.8rem; font-weight: 700; color: #94a3b8;
      cursor: grab; touch-action: none; border-radius: 6px;
    }
    .am-drag:hover { background: #1e293b; color: #f8fafc; }
    .am-drag:active { cursor: grabbing; }
    .am-body { display: flex; align-items: center; gap: 4px; flex-wrap: wrap; }
    .am-btn {
      padding: 4px 8px; font-size: 0.76rem; font-weight: 700; border-radius: 6px;
      background: #1e293b; color: #f8fafc; border: none; white-space: nowrap;
    }
    .am-btn.draw-off { background: #334155; }
    .am-btn.draw-on { background: #16a34a; color: #fff; }
    .am-btn.tool-active { background: #1a73e8; color: #fff; }
    .am-btn.undo-btn { background: #334155; }
    .am-btn.clear-btn { background: #b91c1c; color: #fff; }
    .am-btn.min-btn { background: #0284c7; color: #fff; }
    .am-btn.hide-btn { background: #475569; color: #fff; }
    .am-btn.close-btn { background: #dc2626; color: #fff; }
    .am-swatch {
      width: 18px; height: 18px; min-width: 18px; padding: 0; border-radius: 4px;
      border: 1px solid rgba(255, 255, 255, 0.28);
    }
    .am-swatch.active-swatch { border: 2px solid #fff; box-shadow: 0 0 0 2px #1a73e8; transform: scale(1.1); }
    .am-sz {
      padding: 4px 6px; font-size: 0.72rem; font-weight: 700; border-radius: 5px;
      background: #1e293b; color: #f8fafc;
    }
    .am-sz.active-sz { background: #1a73e8; color: #fff; }
  </style>
  </head>
  <body>
<div id="lobby-view">
    <div id="lobby-bg" aria-hidden="true">
      <svg viewBox="0 0 1920 1080" preserveAspectRatio="xMidYMid slice" xmlns="http://www.w3.org/2000/svg">
        <defs>
          <linearGradient id="bgBase" x1="0%" y1="0%" x2="100%" y2="100%">
            <stop offset="0%" stop-color="#090e13"/>
            <stop offset="48%" stop-color="#0d171e"/>
            <stop offset="100%" stop-color="#070b0e"/>
          </linearGradient>
          <radialGradient id="cyanAura" cx="38%" cy="52%" r="42%">
            <stop offset="0%" stop-color="#00f2ff" stop-opacity="0.34"/>
            <stop offset="45%" stop-color="#00b4d8" stop-opacity="0.12"/>
            <stop offset="100%" stop-color="#070b0e" stop-opacity="0"/>
          </radialGradient>
          <linearGradient id="cyanBeam" x1="0%" y1="0%" x2="100%" y2="100%">
            <stop offset="0%" stop-color="#67ffff"/>
            <stop offset="45%" stop-color="#00e5ff"/>
            <stop offset="100%" stop-color="#0284c7"/>
          </linearGradient>
          <linearGradient id="cyanBeamVert" x1="0%" y1="0%" x2="0%" y2="100%">
            <stop offset="0%" stop-color="#0891b2" stop-opacity="0.2"/>
            <stop offset="45%" stop-color="#00f2ff" stop-opacity="0.95"/>
            <stop offset="100%" stop-color="#06b6d4" stop-opacity="0.35"/>
          </linearGradient>
          <linearGradient id="darkFacetA" x1="0%" y1="0%" x2="100%" y2="100%">
            <stop offset="0%" stop-color="#1b262f"/>
            <stop offset="55%" stop-color="#10181f"/>
            <stop offset="100%" stop-color="#0a0f14"/>
          </linearGradient>
          <linearGradient id="darkFacetB" x1="100%" y1="0%" x2="0%" y2="100%">
            <stop offset="0%" stop-color="#22303c"/>
            <stop offset="50%" stop-color="#141d25"/>
            <stop offset="100%" stop-color="#0b1015"/>
          </linearGradient>
          <linearGradient id="darkFacetC" x1="0%" y1="100%" x2="100%" y2="0%">
            <stop offset="0%" stop-color="#0b1116"/>
            <stop offset="100%" stop-color="#1d2b36"/>
          </linearGradient>
          <filter id="neonGlow" x="-35%" y="-35%" width="170%" height="170%">
            <feGaussianBlur stdDeviation="24" result="blur"/>
            <feMerge>
              <feMergeNode in="blur"/>
              <feMergeNode in="SourceGraphic"/>
            </feMerge>
          </filter>
          <filter id="softShadow" x="-20%" y="-20%" width="140%" height="140%">
            <feDropShadow dx="10" dy="14" stdDeviation="16" flood-color="#000000" flood-opacity="0.72"/>
          </filter>
          <pattern id="diagHatch" width="22" height="22" patternTransform="rotate(-48)" patternUnits="userSpaceOnUse">
            <line x1="0" y1="0" x2="0" y2="22" stroke="#00e5ff" stroke-width="4" stroke-opacity="0.38"/>
          </pattern>
          <pattern id="darkRibs" width="20" height="20" patternTransform="rotate(42)" patternUnits="userSpaceOnUse">
            <line x1="0" y1="0" x2="0" y2="20" stroke="#06090c" stroke-width="8" stroke-opacity="0.7"/>
          </pattern>
        </defs>
        <rect width="1920" height="1080" fill="url(#bgBase)"/>
        <rect width="1920" height="1080" fill="url(#cyanAura)"/>
        <g filter="url(#neonGlow)">
          <polygon points="180,0 560,0 240,420 0,250" fill="url(#cyanBeam)" opacity="0.65"/>
          <polygon points="290,460 510,230 510,1080 260,1080" fill="url(#cyanBeamVert)" opacity="0.9"/>
          <polygon points="720,660 950,510 950,860" fill="url(#cyanBeam)" opacity="0.95"/>
          <polygon points="500,820 820,560 940,1080 480,1080" fill="#00e5ff" opacity="0.22"/>
        </g>
        <g filter="url(#softShadow)">
          <polygon points="0,0 280,0 0,340" fill="url(#darkFacetB)"/>
          <polygon points="0,310 340,0 480,0 0,560" fill="url(#darkFacetA)" opacity="0.96"/>
          <polygon points="0,310 340,0 410,0 0,470" fill="url(#darkRibs)" opacity="0.65"/>
          <polygon points="480,0 760,0 920,380 510,690 420,280" fill="url(#darkFacetC)"/>
          <polygon points="480,0 760,0 920,380" fill="none" stroke="#22d3ee" stroke-opacity="0.28" stroke-width="2"/>
          <polygon points="730,0 1040,0 890,540 610,360" fill="url(#darkFacetB)"/>
          <line x1="730" y1="0" x2="890" y2="540" stroke="#00f2ff" stroke-opacity="0.22" stroke-width="2"/>
          <polygon points="0,560 330,440 310,1080 0,1080" fill="url(#darkFacetA)"/>
          <polygon points="460,510 740,340 895,525 690,670 460,820" fill="url(#darkFacetC)"/>
        </g>
        <polygon points="745,650 935,525 935,840" fill="url(#cyanBeam)" opacity="0.92"/>
        <polygon points="745,650 935,525 890,710" fill="#a5f3fc" opacity="0.35"/>
        <polygon points="0,780 300,1080 0,1080" fill="url(#diagHatch)"/>
        <polygon points="480,1080 790,770 960,1080" fill="url(#diagHatch)" opacity="0.85"/>
        <polygon points="560,1080 940,700 940,1080" fill="url(#darkFacetA)" opacity="0.9"/>
        <line x1="315" y1="455" x2="315" y2="1080" stroke="#67e8f9" stroke-opacity="0.4" stroke-width="1.5"/>
        <line x1="935" y1="0" x2="935" y2="1080" stroke="#00e5ff" stroke-opacity="0.12" stroke-width="1.5"/>
        <line x1="1580" y1="0" x2="1920" y2="340" stroke="#00e5ff" stroke-opacity="0.06" stroke-width="2"/>
        <line x1="1650" y1="0" x2="1920" y2="270" stroke="#00e5ff" stroke-opacity="0.05" stroke-width="1.5"/>
      </svg>
    </div>

    <nav id="site-nav" class="site-nav">
      <div class="site-nav-inner">
        <div class="nav-left-group">
          <button type="button" id="nav-hamburger-btn" class="nav-hamburger" aria-label="Menu" aria-expanded="false">☰</button>
          <a class="nav-brand" id="nav-brand-btn">
            <img src="/favicon.png?v=3" alt="Fire-Hub" width="30" height="30" style="border-radius:8px;object-fit:cover;" />
            <span>FIRE-HUB</span>
          </a>
        </div>
        <div id="nav-links-menu" class="nav-links">
          <button type="button" class="nav-link nav-active" data-nav="home">Home</button>
          <button type="button" class="nav-link" data-nav="about">About</button>
          <button type="button" class="nav-link" data-nav="features">Features</button>
          <button type="button" class="nav-link" data-nav="support">Support</button>
        </div>
        <button type="button" id="nav-action-btn" class="nav-cta">Sign In</button>
      </div>
    </nav>

    <section id="hero-home">
      <div id="lobby-header" class="lobby-header auth-centered">
        <div class="hero-split">
          <div class="hero-copy">
            <h1 style="display:flex;align-items:center;justify-content:center;gap:0.65rem;">
              <img src="/favicon.png?v=3" alt="Fire-Hub" width="40" height="40" style="border-radius:10px;object-fit:cover;" />
              <span><span class="brand-main">Fire-Hub</span><span class="brand-sub"> Video Conferencing</span></span>
            </h1>
            <span class="hero-badge hero-only">⚡ Regular • Large (5,000) • Webinars &amp; Event Hubs</span>
            <h2 class="hero-headline hero-only">Seamless Video Conferencing, Webinars &amp; Multi-Session Events.</h2>
            <p class="hero-desc hero-only">Host Instant PMI meetings, Scheduled recurring calls with registration &amp; calendar invites, Large Meetings up to 5,000, Presenter-led Webinars with Q&amp;A, and branded Multi-Session Event Hubs.</p>
          </div>
          <div class="hero-visual hero-only">
            <div class="hero-visual-card">
              <img id="hero-meeting-img" src="/hero-image" alt="Fire-Hub Video Conferencing Team" onerror="this.closest('.hero-visual')?.classList.add('hidden');" />
              <div class="hero-visual-caption">
                <span class="hero-live-pill">● Live 1080p HD</span>
                <span>Meetings • Webinars • Events</span>
              </div>
            </div>
          </div>
        </div>
        <div id="profile-setup-box" class="profile-setup hidden">
          <div id="profile-avatar-preview" class="avatar-circle">U</div>
          <div style="flex: 1; min-width: 140px;"><label for="name-input" style="margin-bottom: 2px;">Your Display Name</label><input id="name-input" type="text" placeholder="Enter your name" style="padding: 0.45rem 0.65rem;" /></div>
          <div class="row"><span id="user-email-badge" class="user-badge-pill hidden"></span><input id="avatar-file-input" type="file" accept="image/*" class="hidden" /><button id="upload-avatar-btn" class="secondary" type="button" style="padding: 0.45rem 0.75rem;">🖼️ Photo</button><button id="clear-avatar-btn" class="danger hidden" type="button" style="padding: 0.45rem 0.65rem;" title="Remove Photo">✕</button><select id="lobby-theme-select" title="Appearance Mode"><option value="dark">🌙 Night</option><option value="system">🌓 System</option><option value="light">☀️ Light</option></select><button id="logout-btn" class="danger hidden" type="button" style="padding: 0.45rem 0.75rem;">Logout</button></div>
        </div>
      </div>

      <div id="auth-card" class="card auth-card hidden">
        <div class="auth-heading-wrap">
          <h2 id="auth-title">Welcome Back!</h2>
          <div class="auth-lead">Login to your Fire-Hub Account</div>
          <div id="auth-subtitle" class="meeting-sub hidden" style="margin-top:0.35rem;color:#67e8f9;"></div>
        </div>
        <div class="auth-inner-box">
          <div id="auth-error" class="auth-error hidden"></div>
          <div id="auth-info" class="auth-info hidden"></div>
          <div class="oauth-stack">
            <button type="button" class="oauth-btn oauth-pill-btn" data-provider="Google">
              <svg viewBox="0 0 24 24"><path fill="#EA4335" d="M12 5c1.62 0 3.06.56 4.21 1.64l3.15-3.15C17.45 1.09 14.97 0 12 0 7.31 0 3.25 2.69 1.27 6.61l3.66 2.84C5.79 6.86 8.64 5 12 5z"/><path fill="#4285F4" d="M23.49 12.27c0-.79-.07-1.54-.19-2.27H12v4.51h6.47c-.29 1.48-1.14 2.73-2.4 3.58l3.71 2.88c2.17-2 3.71-4.94 3.71-8.7z"/><path fill="#FBBC05" d="M4.93 14.55A7.01 7.01 0 0 1 4.56 12c0-.89.16-1.75.37-2.55L1.27 6.61A11.97 11.97 0 0 0 0 12c0 1.94.46 3.77 1.27 5.39l3.66-2.84z"/><path fill="#34A853" d="M12 24c3.24 0 5.95-1.08 7.93-2.91l-3.71-2.88c-1.08.72-2.45 1.16-4.22 1.16-3.36 0-6.21-2.26-7.07-5.32l-3.66 2.84C3.25 21.31 7.31 24 12 24z"/></svg>
              <span>Continue with Google</span>
            </button>
            <button type="button" class="oauth-btn oauth-pill-btn" data-provider="Facebook">
              <svg viewBox="0 0 24 24" fill="#1877F2"><path d="M24 12.073c0-6.627-5.373-12-12-12s-12 5.373-12 12c0 5.99 4.388 10.954 10.125 11.854v-8.385H7.078v-3.47h3.047V9.43c0-3.007 1.792-4.669 4.533-4.669 1.312 0 2.686.235 2.686.235v2.953H15.83c-1.491 0-1.956.925-1.956 1.874v2.25h3.328l-.532 3.47h-2.796v8.385C19.612 23.027 24 18.062 24 12.073z"/></svg>
              <span>Continue with Facebook</span>
            </button>
            <button type="button" class="oauth-btn oauth-pill-btn" data-provider="GitHub">
              <svg viewBox="0 0 24 24" fill="currentColor"><path d="M12 .297c-6.63 0-12 5.373-12 12 0 5.303 3.438 9.8 8.205 11.385.6.113.82-.258.82-.577 0-.285-.01-1.04-.015-2.04-3.338.724-4.042-1.61-4.042-1.61C4.422 18.07 3.633 17.7 3.633 17.7c-1.087-.744.084-.729.084-.729 1.205.084 1.838 1.236 1.838 1.236 1.07 1.835 2.809 1.305 3.495.998.108-.776.417-1.305.76-1.605-2.665-.3-5.466-1.332-5.466-5.93 0-1.31.465-2.38 1.235-3.22-.135-.303-.54-1.523.105-3.176 0 0 1.005-.322 3.3 1.23.96-.267 1.98-.399 3-.405 1.02.006 2.04.138 3 .405 2.28-1.552 3.285-1.23 3.285-1.23.645 1.653.24 2.873.12 3.176.765.84 1.23 1.91 1.23 3.22 0 4.61-2.805 5.625-5.475 5.92.42.36.81 1.096.81 2.22 0 1.606-.015 2.896-.015 3.286 0 .315.21.69.825.57C20.565 22.092 24 17.592 24 12.297c0-6.627-5.373-12-12-12"/></svg>
              <span>Continue with GitHub</span>
            </button>
          </div>
          <div class="auth-divider"><span>or</span></div>
          <button type="button" class="oauth-btn oauth-pill-btn" data-provider="Discord">
            <svg viewBox="0 0 24 24" fill="#5865F2"><path d="M20.317 4.37a19.791 19.791 0 0 0-4.885-1.515.074.074 0 0 0-.079.037c-.21.375-.444.864-.608 1.25a18.27 18.27 0 0 0-5.487 0 12.64 12.64 0 0 0-.617-1.25.077.077 0 0 0-.079-.037A19.736 19.736 0 0 0 3.677 4.37a.07.07 0 0 0-.032.027C.533 9.046-.32 13.58.099 18.057a.082.082 0 0 0 .031.057 19.9 19.9 0 0 0 5.993 3.03.078.078 0 0 0 .084-.028c.462-.63.874-1.295 1.226-1.994.021-.041.001-.09-.041-.106a13.107 13.107 0 0 1-1.872-.892.077.077 0 0 1-.008-.128 10.2 10.2 0 0 0 .372-.292.074.074 0 0 1 .077-.01c3.928 1.793 8.18 1.793 12.062 0a.074.074 0 0 1 .078.01c.12.098.246.198.373.292a.077.077 0 0 1-.006.127 12.299 12.299 0 0 1-1.873.892.077.077 0 0 0-.041.107c.36.698.772 1.362 1.225 1.993a.076.076 0 0 0 .084.028 19.839 19.839 0 0 0 6.002-3.03.077.077 0 0 0 .032-.054c.5-5.177-.838-9.674-3.549-13.66a.061.061 0 0 0-.031-.028zM8.02 15.33c-1.183 0-2.157-1.085-2.157-2.419 0-1.333.956-2.419 2.157-2.419 1.21 0 2.176 1.096 2.157 2.42 0 1.333-.956 2.418-2.157 2.418zm7.975 0c-1.183 0-2.157-1.085-2.157-2.419 0-1.333.955-2.419 2.157-2.419 1.21 0 2.176 1.096 2.157 2.42 0 1.333-.946 2.418-2.157 2.418z"/></svg>
            <span>Continue with Discord</span>
          </button>
        </div>
      </div>
    </section>

    <div id="direct-room-card" class="card hidden">
      <div class="row" style="justify-content:space-between;">
        <h2 id="direct-room-title">Ready to join meeting</h2>
        <div id="direct-room-badges" class="row"></div>
      </div>
      <div id="direct-room-time" class="meeting-sub"></div>
      <div id="direct-room-perms" class="meeting-sub"></div>
      <div id="direct-room-link" class="link-box"></div>
      <div id="direct-exp-notice" class="exp-notice-box hidden">
        <span id="direct-exp-msg"></span>
        <div class="row">
          <button id="direct-recover-btn" type="button" class="active hidden">♻️ Recover Meeting</button>
          <button id="direct-back-home-btn" type="button" class="secondary">← Back to My Meetings</button>
        </div>
      </div>
      <div id="direct-reg-box" class="reg-box hidden">
        <strong style="font-size:0.95rem;">📝 Attendee Registration Required</strong>
        <div class="meeting-sub">Please register before joining this session.</div>
        <div class="row">
          <div style="flex:1;min-width:160px;"><label for="reg-name-input">Full Name</label><input id="reg-name-input" type="text" placeholder="Your name" /></div>
          <div style="flex:1;min-width:160px;"><label for="reg-note-input">Company / Role (Optional)</label><input id="reg-note-input" type="text" placeholder="e.g. Guest, Student, Team" /></div>
        </div>
        <button id="direct-reg-btn" type="button" class="active">📝 Register to Join</button>
      </div>
      <div id="direct-room-actions" class="row">
        <button id="direct-join-btn">Join Meeting Now</button>
        <button id="direct-copy-btn" class="secondary">Copy Link</button>
        <a id="direct-ics-btn" class="btn-link secondary" href="#" download>📅 Add to Calendar (.ics)</a>
      </div>
    </div>

    <div id="event-hub-card" class="card hidden">
      <div id="event-hub-banner" class="event-banner">
        <div class="row" style="justify-content:space-between;">
          <span class="format-badge event">🎪 Multi-Session Event Hub</span>
          <button id="event-hub-back-btn" type="button" class="secondary" style="padding:0.32rem 0.7rem;">← All Meetings</button>
        </div>
        <h2 id="event-hub-title" style="font-size:1.45rem;margin:0.2rem 0 0;">Event Hub</h2>
        <div id="event-hub-meta" class="meeting-sub"></div>
        <p id="event-hub-desc" style="margin:0.25rem 0 0;font-size:0.9rem;line-height:1.45;"></p>
        <div class="row" style="margin-top:0.35rem;">
          <button id="event-hub-copy-btn" type="button" class="secondary">🔗 Copy Event Hub Link</button>
        </div>
      </div>
      <div id="event-hub-sessions" class="meeting-list"></div>
      <div id="event-hub-add-box" class="reg-box hidden">
        <strong>➕ Add Session / Stage to This Event</strong>
        <div class="row">
          <input id="hub-add-title" type="text" placeholder="Session Title (e.g. Q&A Panel)" style="flex:2;min-width:150px;" />
          <input id="hub-add-speaker" type="text" placeholder="Speaker / Host" style="flex:1;min-width:120px;" />
          <select id="hub-add-format" style="flex:1;min-width:130px;">
            <option value="webinar">🎙️ Webinar</option>
            <option value="regular">💬 Regular Meeting</option>
            <option value="large">🏟️ Large Meeting</option>
          </select>
          <button id="hub-add-btn" type="button" class="active">Add Session</button>
        </div>
      </div>
    </div>

    <div id="lobby-home-sections">
      <div class="cards">
        <div class="card">
          <h2>Start or Join a Meeting</h2>
          <div id="pmi-box" class="pmi-box hidden">
            <div class="pmi-row">
              <span style="font-size:0.82rem;font-weight:600;">🔑 Personal Meeting ID (PMI):</span>
              <span id="pmi-code-text" class="pmi-code-pill">---</span>
            </div>
            <div class="pmi-row">
              <label class="checkbox-row"><input id="instant-use-pmi-chk" type="checkbox" /> Use my PMI for Instant Meeting</label>
              <div class="row" style="gap:4px;">
                <button id="pmi-copy-btn" type="button" class="secondary" style="padding:0.25rem 0.55rem;font-size:0.75rem;">📋 Copy</button>
                <button id="pmi-regen-btn" type="button" class="secondary" style="padding:0.25rem 0.55rem;font-size:0.75rem;" title="Generate a new PMI">🔄 New PMI</button>
              </div>
            </div>
            <div class="meeting-sub" style="font-size:0.74rem;">PMI links remain valid for 365 days from last use.</div>
          </div>
          <div><label for="instant-title">Instant Meeting Title (Optional)</label><input id="instant-title" type="text" placeholder="e.g. Quick Team Sync" /></div>
          <div class="row">
            <div style="flex:1;min-width:160px;"><label for="instant-format">Session Format</label><select id="instant-format"><option value="regular">💬 Regular Meeting (Interactive)</option><option value="large">🏟️ Large Meeting (500–5,000)</option><option value="webinar">🎙️ Webinar (Presenter + View-Only &amp; Q&amp;A)</option></select></div>
            <div style="flex:1;min-width:130px;"><label for="instant-max-users">Max Capacity</label><select id="instant-max-users"><option value="100">100 Users</option><option value="500">500 Users</option><option value="1000">1,000 Users</option><option value="5000">5,000 Users</option></select></div>
          </div>
          <div><label for="instant-num-rooms">Rooms in This Meeting Link</label><select id="instant-num-rooms"><option value="1">1 Room (Main Room Only)</option><option value="2">2 Rooms (Main + Room 1)</option><option value="3">3 Rooms (Main + 2 Rooms)</option><option value="4">4 Rooms (Main + 3 Rooms)</option><option value="5">5 Rooms (Main + 4 Rooms)</option><option value="6">6 Rooms (Main + 5 Rooms)</option><option value="8">8 Rooms (Main + 7 Rooms)</option><option value="10">10 Rooms (Main + 9 Rooms)</option><option value="15">15 Rooms (Main + 14 Rooms)</option><option value="20">20 Rooms (Main + 19 Rooms)</option></select></div>
          <div><label for="instant-join-mode">Room Joining Permission</label><select id="instant-join-mode"><option value="direct">Direct Join (No Owner Approval)</option><option value="approval">Need Owner's Approval (Waiting Room)</option></select></div>
          <div><label for="instant-duration">Meeting Duration</label><select id="instant-duration"><option value="0">Unlimited (No Time Limit)</option><option value="15">15 Minutes</option><option value="30">30 Minutes</option><option value="45">45 Minutes</option><option value="60">1 Hour (60 Minutes)</option><option value="90">1.5 Hours (90 Minutes)</option><option value="120">2 Hours</option><option value="180">3 Hours</option><option value="240">4 Hours</option><option value="300">5 Hours</option><option value="360">6 Hours</option><option value="420">7 Hours</option><option value="480">8 Hours</option><option value="540">9 Hours</option><option value="600">10 Hours</option><option value="660">11 Hours</option><option value="720">12 Hours</option></select></div>
          <div><label for="instant-chat-mode">Chat View Option</label><select id="instant-chat-mode"><option value="standard">💬 Standard Meeting Chat</option><option value="discord">🎮 Discord-Style Chat View</option></select></div>
          <label class="checkbox-row"><input id="instant-approval-chk" type="checkbox" checked /> Require host approval to share screen</label>
          <label class="checkbox-row"><input id="instant-voicefx-chk" type="checkbox" checked /> 🎙️ Allow voice changer for participants</label>
          <label class="checkbox-row"><input id="instant-record-chk" type="checkbox" /> Record this meeting automatically</label>
          <label class="checkbox-row"><input id="instant-bell-chk" type="checkbox" checked /> 🔔 Play entry bell when someone enters</label>
          <div><label for="instant-bell-ringtone">Entry Bell Ringtone</label><select id="instant-bell-ringtone"><option value="classic">🔔 Classic Chime</option><option value="doorbell">🚪 Ding-Dong Doorbell</option><option value="crystal">✨ Crystal Arpeggio</option><option value="piano">🎹 Soft Piano</option><option value="zen">🪷 Zen Temple Bell</option><option value="retro">🕹️ Retro Chime</option></select></div>
          <div class="meeting-sub" style="font-size:0.75rem;">⏱️ Non-PMI instant links expire immediately after the meeting ends.</div>
          <button id="instant-btn" class="active">New Instant Meeting</button>
          <hr style="border: 0; border-top: 1px solid var(--border); width: 100%; margin: 0.25rem 0;" />
          <div><label for="room-input">Join with Meeting Code or Link</label><div class="row"><input id="room-input" type="text" placeholder="e.g. abc-defg-hij or /event/..." style="flex: 1;" /><button id="join-btn">Join</button></div></div>
        </div>
        <div class="card">
          <h2>Schedule a Meeting or Webinar</h2>
          <div><label for="sched-title">Meeting Title</label><input id="sched-title" type="text" placeholder="e.g. All-Hands or Keynote Webinar" /></div>
          <div class="row">
            <div style="flex:1;min-width:160px;"><label for="sched-time">Date &amp; Time</label><input id="sched-time" type="datetime-local" /></div>
            <div style="flex:1;min-width:130px;"><label for="sched-recurrence">Recurring</label><select id="sched-recurrence"><option value="none">One-Time (30d expiry)</option><option value="daily">🔁 Daily (365d expiry)</option><option value="weekly">🔁 Weekly (365d expiry)</option><option value="monthly">🔁 Monthly (365d expiry)</option></select></div>
          </div>
          <div class="row">
            <div style="flex:1;min-width:160px;"><label for="sched-format">Session Format</label><select id="sched-format"><option value="regular">💬 Regular Meeting</option><option value="large">🏟️ Large Meeting (500–5,000)</option><option value="webinar">🎙️ Webinar (Presenter + Q&amp;A)</option></select></div>
            <div style="flex:1;min-width:130px;"><label for="sched-max-users">Max Capacity</label><select id="sched-max-users"><option value="100">100 Users</option><option value="500">500 Users</option><option value="1000">1,000 Users</option><option value="5000">5,000 Users</option></select></div>
          </div>
          <div><label for="sched-num-rooms">Rooms in This Meeting Link</label><select id="sched-num-rooms"><option value="1">1 Room (Main Room Only)</option><option value="2">2 Rooms (Main + Room 1)</option><option value="3">3 Rooms (Main + 2 Rooms)</option><option value="4">4 Rooms (Main + 3 Rooms)</option><option value="5">5 Rooms (Main + 4 Rooms)</option><option value="6">6 Rooms (Main + 5 Rooms)</option><option value="8">8 Rooms (Main + 7 Rooms)</option><option value="10">10 Rooms (Main + 9 Rooms)</option><option value="15">15 Rooms (Main + 14 Rooms)</option><option value="20">20 Rooms (Main + 19 Rooms)</option></select></div>
          <div><label for="sched-duration">Meeting Duration</label><select id="sched-duration"><option value="0">Unlimited (No Time Limit)</option><option value="15">15 Minutes</option><option value="30">30 Minutes</option><option value="45">45 Minutes</option><option value="60">1 Hour (60 Minutes)</option><option value="90">1.5 Hours (90 Minutes)</option><option value="120">2 Hours</option><option value="180">3 Hours</option><option value="240">4 Hours</option><option value="300">5 Hours</option><option value="360">6 Hours</option><option value="420">7 Hours</option><option value="480">8 Hours</option><option value="540">9 Hours</option><option value="600">10 Hours</option><option value="660">11 Hours</option><option value="720">12 Hours</option></select></div>
          <div><label for="sched-join-mode">Room Joining Permission</label><select id="sched-join-mode"><option value="direct">Direct Join (No Owner Approval)</option><option value="approval">Need Owner's Approval (Waiting Room)</option></select></div>
          <div><label for="sched-chat-mode">Chat View Option</label><select id="sched-chat-mode"><option value="standard">💬 Standard Meeting Chat</option><option value="discord">🎮 Discord-Style Chat View</option></select></div>
          <label class="checkbox-row"><input id="sched-reg-chk" type="checkbox" /> 📝 Require attendee registration before joining</label>
          <label class="checkbox-row"><input id="sched-approval-chk" type="checkbox" checked /> Require host approval to share screen</label>
          <label class="checkbox-row"><input id="sched-voicefx-chk" type="checkbox" checked /> 🎙️ Allow voice changer for participants</label>
          <label class="checkbox-row"><input id="sched-record-chk" type="checkbox" /> Record this meeting automatically</label>
          <label class="checkbox-row"><input id="sched-bell-chk" type="checkbox" checked /> 🔔 Play entry bell when someone enters</label>
          <div><label for="sched-bell-ringtone">Entry Bell Ringtone</label><select id="sched-bell-ringtone"><option value="classic">🔔 Classic Chime</option><option value="doorbell">🚪 Ding-Dong Doorbell</option><option value="crystal">✨ Crystal Arpeggio</option><option value="piano">🎹 Soft Piano</option><option value="zen">🪷 Zen Temple Bell</option><option value="retro">🕹️ Retro Chime</option></select></div>
          <button id="sched-btn">Create Scheduled Link</button>
          <div id="sched-result" class="hidden" style="display:flex;flex-direction:column;gap:0.6rem;">
            <div class="link-box" id="sched-link-box"></div>
            <div>
              <label for="sched-invite-msg">Invitation Message</label>
              <textarea id="sched-invite-msg" rows="4"></textarea>
            </div>
            <div class="row">
              <button id="sched-start-btn" class="active" type="button" style="flex:1;">Start the Meeting</button>
              <button id="sched-copy-invite-btn" type="button" style="flex:1;">📋 Copy Invite</button>
              <button id="sched-copy-btn" class="secondary" type="button" style="flex:1;">🔗 Copy Link</button>
              <a id="sched-ics-btn" class="btn-link secondary" href="#" download style="flex:1;">📅 .ics Invite</a>
            </div>
          </div>
        </div>
      </div>

      <div id="event-creator-card" class="card">
        <div class="row" style="justify-content:space-between;">
          <h2>🎪 Host Multi-Session Event Hub (Zoom Events Style)</h2>
          <span class="format-badge event">Bundle Meetings &amp; Webinars</span>
        </div>
        <div class="meeting-sub">Create a branded Event Hub with multiple stages, workshops, and keynote webinars in one shareable event link.</div>
        <div class="row">
          <div style="flex:2;min-width:200px;"><label for="event-title-input">Event Hub Title</label><input id="event-title-input" type="text" placeholder="e.g. Annual Tech Expo 2026" /></div>
          <div style="flex:1;min-width:170px;"><label for="event-time-input">Event Start Date &amp; Time</label><input id="event-time-input" type="datetime-local" /></div>
        </div>
        <div><label for="event-desc-input">Event Description</label><textarea id="event-desc-input" rows="2" placeholder="Describe your conference tracks, keynote speakers, or expo booths..."></textarea></div>
        <div>
          <div class="row" style="justify-content:space-between;margin-bottom:0.4rem;">
            <label style="margin:0;">Event Sessions / Stages</label>
            <button id="add-event-session-row-btn" type="button" class="secondary" style="padding:0.28rem 0.65rem;font-size:0.78rem;">+ Add Session</button>
          </div>
          <div id="event-sessions-builder" style="display:flex;flex-direction:column;gap:0.45rem;"></div>
        </div>
        <button id="create-event-btn" type="button" class="active">🎪 Create Event Hub</button>
        <div id="event-create-result" class="hidden" style="display:flex;flex-direction:column;gap:0.55rem;">
          <div id="event-link-box" class="link-box"></div>
          <div class="row">
            <button id="open-event-hub-btn" type="button" class="active">🎪 Open Event Hub</button>
            <button id="copy-event-link-btn" type="button" class="secondary">🔗 Copy Event Link</button>
          </div>
        </div>
      </div>

      <div id="my-events-card" class="card hidden"><div class="row" style="justify-content: space-between;"><h2>My Event Hubs</h2><button id="refresh-events-btn" class="secondary" style="padding: 0.35rem 0.75rem;">Refresh</button></div><div id="events-list" class="meeting-list"><div class="meeting-sub">Loading events...</div></div></div>
      <div id="scheduled-meetings-card" class="card hidden">
        <div class="row" style="justify-content: space-between;">
          <div>
            <h2>🔗 Saved Meeting Links &amp; Permissions</h2>
            <div class="meeting-sub">All meeting titles, permissions &amp; Zoom-style expiration status are preserved.</div>
          </div>
          <button id="refresh-list-btn" class="secondary" style="padding: 0.35rem 0.75rem;">Refresh</button>
        </div>
        <div id="meeting-list" class="meeting-list"><div class="meeting-sub">Loading meetings...</div></div>
        <div id="deleted-meetings-wrap" class="hidden" style="margin-top:0.75rem;padding-top:0.75rem;border-top:1px solid var(--border);">
          <div class="row" style="justify-content:space-between;margin-bottom:0.55rem;">
            <strong style="font-size:0.95rem;color:#fde68a;">🗑️ Recently Deleted Links (Recoverable within 7 days)</strong>
          </div>
          <div id="deleted-meeting-list" class="meeting-list"></div>
        </div>
      </div>
      <div id="saved-recordings-card" class="card hidden"><div class="row" style="justify-content: space-between;"><h2>Saved Recordings (recordings/)</h2><button id="refresh-rec-btn" class="secondary" style="padding: 0.35rem 0.75rem;">Refresh</button></div><div id="recording-list" class="meeting-list"><div class="meeting-sub">Loading recordings...</div></div></div>
    </div>
    <section id="about-section" class="info-section reveal-section">
      <div class="section-hdr">
        <div class="section-kicker">About Fire-Hub</div>
        <h2>Meetings, Large Calls, Webinars &amp; Event Hubs</h2>
        <p>Fire-Hub combines instant PMI meetings, recurring scheduled sessions with registration, presenter-led webinars with Q&amp;A, and multi-session event hubs right in your browser.</p>
      </div>
      <div class="about-grid">
        <div class="card stat-card"><div class="stat-num">5,000</div><div class="meeting-title">Large Meeting &amp; Webinar Capacity</div><div class="meeting-sub">Selective HD &amp; audio prioritization keeps massive rooms smooth.</div></div>
        <div class="card stat-card"><div class="stat-num">4</div><div class="meeting-title">Session Formats</div><div class="meeting-sub">Regular, Large Meetings, Presenter Webinars (Q&amp;A), and Event Hubs.</div></div>
        <div class="card stat-card"><div class="stat-num">PMI</div><div class="meeting-title">Personal Meeting ID</div><div class="meeting-sub">Launch instant check-ins with your fixed personal link anytime.</div></div>
        <div class="card stat-card"><div class="stat-num">AI FX</div><div class="meeting-title">Zero Green Screen</div><div class="meeting-sub">Anti-feedback HD voice, background blur, and live voice changer.</div></div>
      </div>
    </section>

    <section id="features-section" class="info-section reveal-section">
      <div class="section-hdr">
        <div class="section-kicker">Features</div>
        <h2>Click Any Feature to Jump Straight to It</h2>
        <p>Every meeting format is built right into Fire-Hub—select any card below to go directly to its control.</p>
      </div>
      <div class="features-grid">
        <div class="card feature-card" data-fn="instant">
          <div class="feature-icon">⚡</div>
          <h2>Instant Meetings &amp; PMI</h2>
          <div class="meeting-sub">Start immediately with a fresh room or your Personal Meeting ID (PMI) for quick check-ins and urgent calls.</div>
          <div class="feature-cta">Go to Instant Meeting →</div>
        </div>
        <div class="card feature-card" data-fn="schedule">
          <div class="feature-icon">📅</div>
          <h2>Recurring Schedule &amp; Registration</h2>
          <div class="meeting-sub">Set recurring dates, require attendee registration, and download `.ics` calendar invites.</div>
          <div class="feature-cta">Go to Scheduler →</div>
        </div>
        <div class="card feature-card" data-fn="webinar">
          <div class="feature-icon">🎙️</div>
          <h2>Webinars &amp; Large Meetings</h2>
          <div class="meeting-sub">Scale up to 5,000 users, control Panelists vs. view-only Attendees, and run interactive Q&amp;A.</div>
          <div class="feature-cta">Launch a Webinar →</div>
        </div>
        <div class="card feature-card" data-fn="event">
          <div class="feature-icon">🎪</div>
          <h2>Multi-Session Event Hubs</h2>
          <div class="meeting-sub">Bundle multiple stages, workshops, and webinars into a single branded Event Hub link.</div>
          <div class="feature-cta">Create Event Hub →</div>
        </div>
        <div class="card feature-card" data-fn="join">
          <div class="feature-icon">🔗</div>
          <h2>Join by Code, Link or Event</h2>
          <div class="meeting-sub">Enter any meeting code, invitation link, or event URL with HD Anti-Feedback Mic or Speaker-Only mode.</div>
          <div class="feature-cta">Join a Room →</div>
        </div>
        <div class="card feature-card" data-fn="whiteboard">
          <div class="feature-icon">🎨</div>
          <h2>Whiteboard, Cam FX &amp; Discord Chat</h2>
          <div class="meeting-sub">Draw together per breakout room, apply AI backgrounds, and switch to Discord-style channels &amp; DMs.</div>
          <div class="feature-cta">Use in Any Meeting →</div>
        </div>
      </div>
    </section>

    <section id="support-section" class="info-section reveal-section">
      <div class="section-hdr">
        <div class="section-kicker">Support</div>
        <h2>Help &amp; Quick Troubleshooting</h2>
        <p>Need help with Webinars, Event Hubs, audio, or account login? Check quick answers below or generate a support report.</p>
      </div>
      <div class="support-grid">
        <div class="card">
          <h2>Frequently Asked Questions</h2>
          <div class="faq-item">
            <button type="button" class="faq-q"><span>🎙️ How do Webinars work vs Regular Meetings?</span><span>▾</span></button>
            <div class="faq-a hidden">In a <b>Webinar</b>, only the Host and promoted <b>Panelists</b> can turn on mic/camera/screen share. Attendees watch in view-only mode and participate via Chat and the <b>❓ Q&amp;A</b> panel. The Host can promote any attendee to Panelist anytime inside Participants (👥).</div>
          </div>
          <div class="faq-item">
            <button type="button" class="faq-q"><span>⏱️ How do Meeting Link Expiration &amp; Recovery work?</span><span>▾</span></button>
            <div class="faq-a hidden"><b>Instant links</b> expire right after the meeting ends. <b>Scheduled (one-time) links</b> expire 30 days after their scheduled/last-used date (restarting resets the 30-day timer). <b>Recurring &amp; PMI links</b> expire after 365 days unused. <b>Deleted links</b> become invalid immediately, and hosts can recover them within 7 days!</div>
          </div>
          <div class="faq-item">
            <button type="button" class="faq-q"><span>🛡️ How does Anti-Feedback work with mic + speaker?</span><span>▾</span></button>
            <div class="faq-a hidden">Fire-Hub combines hardware Acoustic Echo Cancellation (AEC), feedback suppression, HD vocal clarity EQ, and smart speaker-bleed ducking so your voice stays crystal clear even when using speakers without headphones.</div>
          </div>
          <div class="faq-item">
            <button type="button" class="faq-q"><span>🚪 How do multi-room transfers work in one link?</span><span>▾</span></button>
            <div class="faq-a hidden">When creating a meeting, choose 2–20 rooms. Inside the call, open <b>Participants (👥)</b> or tap the room pill to jump between rooms or transfer any member to another room anytime!</div>
          </div>
        </div>
        <div class="card">
          <h2>Contact Support</h2>
          <div><label for="support-topic">Topic</label><select id="support-topic"><option value="Login / Account">Login / Account Issue</option><option value="Audio / Video">Audio, Camera or Screen Share</option><option value="Webinar / Event">Webinar, Registration or Event Hub</option><option value="Meeting Room">Multi-Room / Host Controls</option><option value="Feedback">Feature Request / Feedback</option></select></div>
          <div><label for="support-msg">Describe your issue or feedback</label><textarea id="support-msg" rows="4" placeholder="Tell us what happened..."></textarea></div>
          <button type="button" id="support-send-btn">📨 Copy Support Report</button>
          <div id="support-feedback" class="auth-info hidden"></div>
        </div>
      </div>
    </section>

    <footer id="site-footer">
      <div class="footer-copy-group">
        <span>© <span id="footer-year">2026</span> Fire-Hub Communications. All rights reserved.</span>
        <button id="footer-privacy-btn" type="button" class="footer-policy-btn">Privacy &amp; Legal Policies</button>
      </div>
      <select id="footer-lang-select" aria-label="Language">
        <option value="en" selected>English</option>
        <option value="fil">Filipino</option>
        <option value="es">Español</option>
        <option value="ja">日本語</option>
      </select>
    </footer>
  </div>
  <div id="player-modal" class="hidden"><div class="player-box"><div class="player-header"><strong id="player-title">Recording</strong><button id="player-close-btn" class="danger" style="padding: 0.35rem 0.75rem;">✕ Close</button></div><video id="player-video" controls autoplay playsinline></video></div></div>
  <div id="img-lightbox" class="hidden"><div class="player-box"><div class="player-header"><strong id="img-lightbox-title">Image Preview</strong><div class="row"><a id="img-lightbox-download" class="btn-link" href="#" download>⬇️ Download</a><button id="img-lightbox-close" class="danger" type="button" style="padding: 0.35rem 0.75rem;">✕ Close</button></div></div><img id="img-lightbox-img" alt="Preview" /></div></div>
  <div id="legal-modal" class="hidden">
    <div class="join-modal" style="max-width:480px; text-align:left; align-items:stretch;">
      <div class="player-header">
        <strong>Privacy &amp; Legal Policies</strong>
        <button id="legal-close-btn" class="danger" type="button" style="padding: 0.32rem 0.7rem;">✕ Close</button>
      </div>
      <p style="font-size:0.86rem; line-height:1.55;">
        Fire-Hub uses OAuth session cookies strictly for authentication and LiveKit WebRTC for real-time audio, video, and screen sharing. Saved meeting metadata, attendee registrations, and host recordings are stored only for authorized hosts and active rooms.
      </p>
    </div>
  </div>

  <div id="leave-confirm-modal" class="hidden">
    <div class="join-modal" style="max-width:420px;">
      <h2>Leave Meeting?</h2>
      <p id="leave-confirm-msg">Are you sure you want to leave this meeting?</p>
      <div class="row" style="width:100%; justify-content:center;">
        <button id="leave-confirm-no" class="secondary" type="button" style="flex:1;">Stay</button>
        <button id="leave-confirm-yes" class="danger" type="button" style="flex:1;">Yes, Leave</button>
        <button id="leave-end-all-btn" class="danger hidden" type="button" style="flex:1;background:#b91c1c;">🛑 End for All</button>
      </div>
    </div>
  </div>

  <div id="kick-confirm-modal" class="hidden">
    <div class="join-modal" style="max-width:390px;">
      <h2>Kick Member?</h2>
      <p id="kick-confirm-msg">Are you sure you want to kick this member out of the meeting?</p>
      <div class="row" style="width:100%; justify-content:center;">
        <button id="kick-confirm-no" class="secondary" type="button" style="flex:1;">Cancel</button>
        <button id="kick-confirm-yes" class="danger" type="button" style="flex:1;">Yes, Kick Out</button>
      </div>
    </div>
  </div>

  <div id="kicked-modal" class="hidden">
    <div class="join-modal" style="max-width:400px; border-color:#ea4335;">
      <div style="font-size:2.4rem;">🚫</div>
      <h2>Removed from Meeting</h2>
      <p id="kicked-modal-msg">You have been kicked out of this meeting by the host.</p>
      <button id="kicked-modal-ok" class="danger" type="button" style="width:100%;">OK</button>
    </div>
  </div>

  <div id="unmute-request-modal" class="hidden">
    <div class="join-modal" style="max-width:390px; border-color:#fbbc04;">
      <div style="font-size:2.2rem;">🎤</div>
      <h2>Microphone Request</h2>
      <p id="unmute-request-modal-msg">The host is asking you to turn on your microphone.</p>
      <div class="row" style="width:100%; justify-content:center;">
        <button id="unmute-request-no" class="secondary" type="button" style="flex:1;">Stay Muted</button>
        <button id="unmute-request-yes" class="active" type="button" style="flex:1;">🎤 Turn On Mic</button>
      </div>
    </div>
  </div>

  <div id="cam-fx-modal" class="hidden">
    <div class="fx-box">
      <div class="player-header"><strong>🎭 Camera Background, Styles &amp; Effects (No Green Screen)</strong><button id="fx-close-btn" class="danger" type="button" style="padding: 0.32rem 0.7rem;">✕ Close</button></div>
      <div class="fx-preview-wrap">
        <video id="fx-preview-video" autoplay playsinline muted></video>
        <div id="fx-preview-off" class="fx-preview-off"><span>📷 Camera is currently off</span><button id="fx-toggle-cam-btn" class="active" type="button">Enable Camera to Preview</button></div>
        <span id="fx-status-pill" class="fx-status-pill hidden">Ready</span>
      </div>
      <div>
        <div class="fx-section-title">1. Virtual Background (AI Auto-Cutout, No Green Screen)</div>
        <div class="fx-grid" id="fx-bg-grid">
          <button type="button" class="fx-chip" data-bg="none">🚫 None</button>
          <button type="button" class="fx-chip" data-bg="blur-soft">🌫️ Soft Blur</button>
          <button type="button" class="fx-chip" data-bg="blur-strong">🌫️ Strong Blur</button>
          <button type="button" class="fx-chip" data-bg="office">🏢 Studio Office</button>
          <button type="button" class="fx-chip" data-bg="neon">🌃 Neon City</button>
          <button type="button" class="fx-chip" data-bg="sunset">🌅 Sunset</button>
          <button type="button" class="fx-chip" data-bg="aurora">🌌 Aurora</button>
          <button type="button" class="fx-chip" data-bg="color">🎨 Color</button>
          <input id="fx-bg-color-input" type="color" value="#1e3a8a" title="Pick solid background color" style="width:36px;height:32px;padding:2px;border-radius:6px;border:1px solid var(--border-strong);background:var(--bg-input);cursor:pointer;" />
          <input id="fx-bg-file-input" type="file" accept="image/*" class="hidden" />
          <button type="button" class="fx-chip" data-bg="custom" id="fx-bg-upload-btn">🖼️ Upload Photo</button>
        </div>
      </div>
      <div>
        <div class="fx-section-title">2. Camera Style &amp; Color</div>
        <div class="fx-grid" id="fx-style-grid">
          <button type="button" class="fx-chip" data-style="none">✨ Normal</button>
          <button type="button" class="fx-chip" data-style="beauty">🌸 Soft Beauty</button>
          <button type="button" class="fx-chip" data-style="warm">☀️ Warm Studio</button>
          <button type="button" class="fx-chip" data-style="cool">❄️ Cool Cinema</button>
          <button type="button" class="fx-chip" data-style="vivid">🌈 Vivid HD</button>
          <button type="button" class="fx-chip" data-style="bw">🎬 B&amp;W Noir</button>
          <button type="button" class="fx-chip" data-style="sepia">📜 Sepia</button>
          <button type="button" class="fx-chip" data-style="contrast">⚡ Crisp Pop</button>
        </div>
      </div>
      <div>
        <div class="fx-section-title">3. Live Effects &amp; Frames</div>
        <div class="fx-grid" id="fx-effect-grid">
          <button type="button" class="fx-chip" data-effect="none">🚫 None</button>
          <button type="button" class="fx-chip" data-effect="sparkles">✨ Sparkles</button>
          <button type="button" class="fx-chip" data-effect="snow">❄️ Snow</button>
          <button type="button" class="fx-chip" data-effect="confetti">🎉 Confetti</button>
          <button type="button" class="fx-chip" data-effect="hearts">❤️ Hearts</button>
          <button type="button" class="fx-chip" data-effect="neon-frame">🟣 Neon Frame</button>
          <button type="button" class="fx-chip" data-effect="cinema-bars">🎥 Cinema Bars</button>
          <button type="button" class="fx-chip" data-effect="vignette">🌒 Vignette</button>
        </div>
      </div>
      <div class="row" style="justify-content: space-between; border-top: 1px solid var(--border); padding-top: 0.65rem;">
        <label class="checkbox-row"><input id="fx-mirror-chk" type="checkbox" /> 🪞 Mirror Camera</label>
        <button id="fx-reset-btn" class="secondary" type="button">↺ Reset All</button>
      </div>
    </div>
  </div>

  <div id="voice-fx-modal" class="hidden">
    <div class="fx-box">
      <div class="player-header"><strong>🎙️ HD Voice &amp; Anti-Feedback Studio</strong><button id="vfx-close-btn" class="danger" type="button" style="padding: 0.32rem 0.7rem;">✕ Close</button></div>
      <div id="vfx-host-locked-banner" class="auth-error hidden" style="margin:0;">🔒 Voice Changer has been disabled by the meeting host. Only HD Clear Voice &amp; Anti-Feedback are active.</div>
      <div style="display:flex;flex-direction:column;gap:0.45rem;">
        <div class="row" style="justify-content:space-between;">
          <span id="vfx-status-pill" style="font-size:0.82rem;color:var(--text-muted);">Preset: Normal (HD Clear Voice)</span>
          <span id="vfx-mic-state" style="font-size:0.78rem;color:var(--link-color);">Mic Off</span>
        </div>
        <div class="voice-meter-wrap"><div id="vfx-meter-fill" class="voice-meter-fill"></div></div>
        <div class="row" style="justify-content:space-between;padding-top:0.25rem;gap:0.6rem;">
          <label class="checkbox-row" title="Removes speaker-to-mic feedback loop &amp; squealing when using mic + speaker together"><input id="vfx-antifb-chk" type="checkbox" checked /> 🛡️ Anti-Feedback (Mic + Speaker)</label>
          <label class="checkbox-row" title="Studio clarity EQ + noise gate + smooth vocal compressor"><input id="vfx-hdvoice-chk" type="checkbox" checked /> ✨ HD Clear Voice</label>
        </div>
      </div>
      <div>
        <div class="fx-section-title">1. Voice Presets (Real-Time)</div>
        <div class="fx-grid" id="vfx-preset-grid">
          <button type="button" class="fx-chip" data-vfx="none">🎙️ Normal</button>
          <button type="button" class="fx-chip" data-vfx="deep">🗿 Deep Bass</button>
          <button type="button" class="fx-chip" data-vfx="anime">🌸 Cute / High</button>
          <button type="button" class="fx-chip" data-vfx="helium">🐿️ Chipmunk</button>
          <button type="button" class="fx-chip" data-vfx="robot">🤖 Robot</button>
          <button type="button" class="fx-chip" data-vfx="monster">👹 Monster</button>
          <button type="button" class="fx-chip" data-vfx="alien">👽 Alien</button>
          <button type="button" class="fx-chip" data-vfx="radio">📻 Radio</button>
          <button type="button" class="fx-chip" data-vfx="echo">🏔️ Cavern Echo</button>
          <button type="button" class="fx-chip" data-vfx="phone">📞 Old Phone</button>
        </div>
      </div>
      <div>
        <div class="row" style="justify-content:space-between;margin-bottom:0.25rem;">
          <span class="fx-section-title" style="margin:0;">2. Fine-Tune Pitch</span>
          <span id="vfx-pitch-label" style="font-size:0.82rem;font-weight:700;color:var(--link-color);">0 st</span>
        </div>
        <input id="vfx-pitch-slider" type="range" min="-12" max="12" step="0.5" value="0" style="width:100%;accent-color:#1a73e8;cursor:pointer;" />
      </div>
      <div class="row" style="justify-content: space-between; border-top: 1px solid var(--border); padding-top: 0.65rem;">
        <label class="checkbox-row" title="Use headphones when testing to avoid echo"><input id="vfx-monitor-chk" type="checkbox" /> 🎧 Hear Myself (Headphones Only)</label>
        <div class="row">
          <button id="vfx-enable-mic-btn" class="active hidden" type="button">🎤 Turn On Mic</button>
          <button id="vfx-reset-btn" class="secondary" type="button">↺ Reset</button>
        </div>
      </div>
    </div>
  </div>
  <div id="call-view" class="hidden">
    <div id="banner-container"></div>
    <canvas id="app-ink-canvas" class="hidden"></canvas>
    <div id="app-marker-bar" class="hidden" role="region" aria-label="Floating Marker">
      <div id="am-drag-handle" class="am-drag" title="Drag bar anywhere">⠿</div>
      <button id="am-draw-btn" class="am-btn draw-off" type="button">⛶ Draw: OFF</button>
      <div id="am-body" class="am-body">
        <button class="am-btn am-tool tool-active" type="button" data-amtool="pen">✏️ Pen</button>
        <button class="am-btn am-tool" type="button" data-amtool="marker" title="Marker">🖍️</button>
        <button class="am-btn am-tool" type="button" data-amtool="arrow" title="Arrow">➡️</button>
        <button class="am-btn am-tool" type="button" data-amtool="circle" title="Circle">⭕</button>
        <button class="am-btn am-tool" type="button" data-amtool="rect" title="Box">⬜</button>
        <button class="am-btn am-tool" type="button" data-amtool="eraser" title="Eraser">🧹</button>
        <button type="button" class="am-swatch active-swatch" data-amcolor="#ef4444" style="background:#ef4444;" title="Red"></button>
        <button type="button" class="am-swatch" data-amcolor="#facc15" style="background:#facc15;" title="Yellow"></button>
        <button type="button" class="am-swatch" data-amcolor="#22d3ee" style="background:#22d3ee;" title="Cyan"></button>
        <button type="button" class="am-swatch" data-amcolor="#22c55e" style="background:#22c55e;" title="Green"></button>
        <button type="button" class="am-swatch" data-amcolor="#ffffff" style="background:#ffffff;" title="White"></button>
        <button type="button" class="am-swatch" data-amcolor="#111827" style="background:#111827;" title="Black"></button>
        <button type="button" class="am-sz" data-amsize="3">S</button>
        <button type="button" class="am-sz active-sz" data-amsize="6">M</button>
        <button type="button" class="am-sz" data-amsize="12">L</button>
        <button id="am-undo-btn" class="am-btn undo-btn" type="button">↩️ Undo</button>
        <button id="am-clear-btn" class="am-btn clear-btn" type="button">🗑️ Clear</button>
        <button id="am-min-btn" class="am-btn min-btn" type="button" title="Minimize toolbar">🗕 Min</button>
        <button id="am-hide-btn" class="am-btn hide-btn" type="button" title="Hide ink & toolbar">🙈 Hide</button>
      </div>
      <button id="am-expand-btn" class="am-btn min-btn hidden" type="button" title="Expand toolbar">🗖 Expand</button>
      <button id="am-close-btn" class="am-btn close-btn" type="button" title="Close Marker">✕</button>
    </div>

    <video id="pip-video" autoplay playsinline muted style="position:fixed;width:16px;height:16px;opacity:0.001;pointer-events:none;bottom:0;right:0;z-index:-1;"></video>
    <div id="call-body">
      <div id="stage">
        <div id="view-swipe-toast" class="hidden"></div>
        <div id="join-options-overlay" class="stage-overlay hidden"><div class="join-modal"><div id="modal-avatar-preview" class="avatar-circle large">U</div><h2 id="join-modal-title">Choose Audio &amp; Camera</h2><p id="join-modal-desc">Select how you want to join this meeting. HD Anti-Feedback is enabled so you can safely use mic + speaker.</p><div class="join-choice-grid"><button id="modal-mic-btn" class="active join-choice-btn">🎤 Join with HD Anti-Feedback Mic</button><button id="modal-speaker-btn" class="join-choice-btn">🔊 Join with Only Computer Speaker</button><button id="modal-attendee-btn" class="active join-choice-btn hidden">👁️ Join Webinar as View-Only Attendee</button></div><hr id="modal-media-hr" style="border: 0; border-top: 1px solid var(--border); width: 100%; margin: 0.2rem 0;" /><div id="modal-media-row" class="row" style="justify-content: center; width: 100%;"><button id="modal-cam-btn" class="secondary" style="flex: 1;">📷 Enable Camera</button><button id="modal-fx-btn" class="secondary" type="button">🎭 BG &amp; Effects</button><button id="modal-vfx-btn" class="secondary" type="button">🎙️ Voice FX</button></div></div></div>
        <div id="waiting-room-overlay" class="stage-overlay hidden"><div class="join-modal"><div id="waiting-avatar-preview" class="avatar-circle large">U</div><div class="spinner"></div><h2>Waiting Room</h2><p id="waiting-room-status">Waiting for the meeting owner to let you in...</p><button id="cancel-waiting-btn" class="danger" style="width: 100%;">Leave Waiting Room</button></div></div>
        <div id="reaction-layer"></div>
        <div id="audio-container" style="position:fixed;width:0;height:0;overflow:hidden;opacity:0;pointer-events:none;"></div>
        <div id="mobile-view-bar"><button type="button" class="m-view-pill" data-mode="grid">📐 Grid</button><button type="button" class="m-view-pill" data-mode="speaker">🎤 Speaker</button><button type="button" class="m-view-pill" data-mode="sidebar">◫ Sidebar</button><button type="button" class="m-view-pill" data-mode="compact">🪪 Compact</button><span class="swipe-hint">⇄ Swipe</span></div>
        <div id="screen-stage" class="hidden">
          <div class="screen-stage-header">
            <div id="screen-stage-label">Screen Share</div>
            <div class="row" style="gap:5px;flex-wrap:nowrap;">
              <span id="screen-fs-timer" class="timer-pill hidden">⏱️ 00:00</span>
              <button id="screen-zoom-out-btn" class="secondary screen-hdr-btn hidden" type="button" title="Zoom Out">➖</button>
              <button id="screen-zoom-reset-btn" class="secondary screen-hdr-btn hidden" type="button" title="Reset Zoom">🔍 1.0x</button>
              <button id="screen-zoom-in-btn" class="secondary screen-hdr-btn hidden" type="button" title="Zoom In">➕</button>
              <button id="screen-fullscreen-btn" class="secondary screen-hdr-btn hidden" type="button">⛶ Fullscreen</button>
            </div>
          </div>
          <div id="screen-warning-popup" class="screen-warning-popup hidden"></div>
          <div id="screen-video-wrap">
            <div id="screen-zoom-stage">
              <video id="screen-stage-video" autoplay playsinline muted title="Double-tap or double-click to zoom"></video>
            </div>
          </div>
        </div>
        <div id="whiteboard-stage" class="hidden">
          <div class="wb-toolbar">
            <button class="secondary wb-tool wb-tool-active" data-tool="pen">✏️ Pen</button><button class="secondary wb-tool" data-tool="highlighter">🖍️ Marker</button><button class="secondary wb-tool" data-tool="line">📏 Line</button><button class="secondary wb-tool" data-tool="rect">⬜ Rect</button><button class="secondary wb-tool" data-tool="circle">⭕ Circle</button><button class="secondary wb-tool" data-tool="text">🔤 Text</button><button class="secondary wb-tool" data-tool="eraser">🧹 Eraser</button>
            <div class="wb-colors"><button class="wb-swatch active-swatch" data-color="#111827" style="background:#111827;"></button><button class="wb-swatch" data-color="#dc2626" style="background:#dc2626;"></button><button class="wb-swatch" data-color="#2563eb" style="background:#2563eb;"></button><button class="wb-swatch" data-color="#16a34a" style="background:#16a34a;"></button><button class="wb-swatch" data-color="#d97706" style="background:#d97706;"></button><button class="wb-swatch" data-color="#9333ea" style="background:#9333ea;"></button></div>
            <select id="wb-size" style="width:auto; padding:0.3rem 0.5rem; font-size:0.78rem;"><option value="3">Thin</option><option value="6" selected>Medium</option><option value="12">Thick</option></select>
            <button id="wb-undo-btn" class="secondary" type="button">↩️ Undo</button><button id="wb-clear-btn" class="danger" type="button">🗑️ Clear</button><button id="wb-save-btn" class="secondary" type="button">💾 Save</button><button id="wb-lock-btn" class="secondary hidden" type="button">🔓 Everyone Draws</button><span id="wb-locked-pill" class="wb-lock-pill hidden">🔒 Host Only</span><button id="wb-fullscreen-btn" class="secondary" type="button">⛶ Fullscreen</button><button id="wb-close-btn" class="danger" type="button">✕ Close</button>
          </div>
          <div class="wb-canvas-wrap"><canvas id="wb-canvas" width="1600" height="900"></canvas><canvas id="wb-preview-canvas" width="1600" height="900"></canvas></div>
        </div>
        <main id="video-grid" class="mode-grid"></main>
        <div id="caption-bar" class="hidden"><span id="caption-speaker"></span><span id="caption-text">Auto Captions Enabled (listening...)</span></div>
        <div id="stage-footer">
          <div id="pagination-bar" class="hidden"><button id="prev-page-btn" class="secondary">◀ Prev</button><span id="page-indicator">Page 1 / 1</span><button id="next-page-btn" class="secondary">Next ▶</button></div>
          <div id="reaction-bar"><button class="react-btn" data-emoji="💖">💖</button><button class="react-btn" data-emoji="👍">👍</button><button class="react-btn" data-emoji="🎉">🎉</button><button class="react-btn" data-emoji="👏">👏</button><button class="react-btn" data-emoji="😂">😂</button><button class="react-btn" data-emoji="😮">😮</button><button class="react-btn" data-emoji="🤔">🤔</button><button class="react-btn" data-emoji="😢">😢</button><button class="react-btn" data-emoji="👎">👎</button></div>
        </div>
      </div>
      <aside id="participants-panel" class="side-panel hidden">
        <div class="panel-header"><span id="participants-panel-title">Participants (1)</span><button id="close-participants-btn" class="secondary" style="padding: 0.25rem 0.55rem;">✕</button></div>
        <div style="padding: 0.65rem 0.75rem; border-bottom: 1px solid var(--border);"><input id="participant-search" type="text" placeholder="Search participants..." style="padding: 0.45rem 0.65rem;" /></div>
        <div id="participants-list" class="panel-scroll"></div>
      </aside>
      <aside id="qa-panel" class="side-panel hidden">
        <div class="panel-header"><span>❓ Q&amp;A (<span id="qa-count-hdr">0</span>)</span><button id="close-qa-btn" class="secondary" style="padding: 0.25rem 0.55rem;">✕</button></div>
        <div id="qa-list" class="panel-scroll"></div>
        <div class="qa-compose">
          <textarea id="qa-input" rows="2" placeholder="Ask a question for the host &amp; panelists..."></textarea>
          <div class="row" style="justify-content:space-between;">
            <label class="checkbox-row" style="font-size:0.78rem;"><input id="qa-anon-chk" type="checkbox" /> Ask anonymously</label>
            <button id="send-qa-btn" type="button" class="active" style="padding:0.4rem 0.85rem;">Ask Question</button>
          </div>
        </div>
      </aside>
      <aside id="chat-panel" class="side-panel hidden">
        <div id="discord-top-bar" class="discord-top-bar hidden">
          <div class="discord-top-left">
            <button id="discord-channels-toggle" class="secondary mobile-only" type="button" style="padding:0.22rem 0.5rem;font-size:0.82rem;" title="Toggle Channels">☰</button>
            <span id="discord-channel-hash" class="discord-hash">#</span>
            <span id="discord-channel-title" class="discord-channel-title">general</span>
            <span id="discord-channel-topic" class="discord-channel-topic hide-sm">Meeting chat</span>
          </div>
          <div class="row" style="gap:4px;flex-wrap:nowrap;">
            <button id="discord-expand-btn" class="secondary hide-sm" type="button" style="padding:0.22rem 0.5rem;font-size:0.8rem;" title="Expand / Shrink Chat">⤢</button>
            <button id="discord-close-chat-btn" class="secondary" type="button" style="padding:0.22rem 0.55rem;">✕</button>
          </div>
        </div>
        <div class="chat-tabs-bar"><div class="chat-tabs"><button id="tab-public" class="chat-tab active-tab">Public <span id="badge-public" class="badge hidden">0</span></button><button id="tab-private" class="chat-tab">Personal (DM) <span id="badge-private" class="badge hidden">0</span></button></div><button id="close-chat-btn" class="secondary" style="margin: 0 0.5rem; padding: 0.25rem 0.55rem;">✕</button></div>
        <div class="discord-workspace">
          <div id="discord-sidebar" class="discord-sidebar hidden">
            <div class="discord-server-hdr" id="discord-server-name">Meeting</div>
            <div class="discord-sidebar-scroll">
              <div class="discord-cat">TEXT CHANNELS</div>
              <button id="discord-ch-general" type="button" class="discord-channel-btn active-ch">
                <span><span class="discord-ch-sym">#</span>general</span>
                <span id="discord-badge-public" class="badge hidden">0</span>
              </button>
              <div class="discord-cat" style="margin-top:0.65rem;">DIRECT MESSAGES <span id="discord-badge-private" class="badge hidden">0</span></div>
              <input id="discord-dm-search" type="text" placeholder="Find user..." class="discord-dm-search" />
              <div id="discord-dm-list" class="discord-dm-list"></div>
            </div>
            <div class="discord-user-card">
              <div id="discord-self-avatar" class="avatar-circle small">U</div>
              <div class="discord-self-meta">
                <div id="discord-self-name" class="discord-self-name">You</div>
                <div id="discord-self-status" class="discord-self-status">Online</div>
              </div>
            </div>
          </div>
          <div class="discord-main-col">
            <div id="chat-sound-bar" class="chat-sound-bar">
              <button id="chat-sound-toggle-btn" type="button" class="secondary chat-sound-toggle" title="Turn chat send &amp; receive sound On or Off">🔔 Sound: On</button>
              <select id="chat-sound-tone-select" class="chat-sound-select" title="Select chat send &amp; receive tone">
                <option value="pop">🫧 Bubble Pop</option>
                <option value="chime">🔔 Soft Chime</option>
                <option value="crystal">✨ Crystal Ping</option>
                <option value="tap">🪵 Soft Tap</option>
                <option value="blip">🎮 Arcade Blip</option>
                <option value="piano">🎹 Soft Piano</option>
                <option value="retro">🕹️ Retro Beep</option>
              </select>
              <button id="chat-sound-test-btn" type="button" class="secondary chat-sound-preview" title="Preview selected tone">▶</button>
            </div>
            <div id="dm-bar" class="dm-bar hidden"><label for="dm-target" style="margin-bottom: 0;">Send Private Message To:</label><div id="dm-unread-pills" class="dm-unread-pills hidden"></div><input id="dm-search" type="text" placeholder="Filter person..." style="padding: 0.35rem 0.6rem; font-size: 0.84rem;" /><select id="dm-target"></select></div>
            <div id="public-messages" class="chat-messages"></div>
            <div id="private-messages" class="chat-messages hidden"></div>
            <div id="chat-attach-preview" class="chat-attach-preview hidden"></div>
            <div id="emoji-picker" class="emoji-picker hidden"></div>
            <div class="chat-input-row"><input id="chat-file-input" type="file" multiple class="hidden" /><button id="chat-attach-btn" type="button" class="secondary chat-icon-btn" title="Attach PDF, image, or file">📎</button><button id="chat-emoji-btn" type="button" class="secondary chat-icon-btn" title="Insert emoji">😊</button><input id="chat-input" type="text" placeholder="Message everyone (or Ctrl+V image)..." /><button id="send-chat-btn">Send</button></div>
          </div>
        </div>
      </aside>
    </div>
    <footer id="controls-dock">
      <div class="meet-bar-left">
        <span class="meet-brand"><img src="/favicon.png?v=3" alt="Fire-Hub" width="24" height="24" style="border-radius:6px;object-fit:cover;" /><span class="hide-sm">Fire-Hub</span></span>
        <span class="meet-sep hide-sm">|</span>
        <span id="call-title-text" class="call-title-inline">Meeting</span>
        <span id="format-badge-pill" class="role-pill webinar hidden">🎙️ Webinar</span>
        <span id="host-badge" class="host-pill hidden">Host</span>
        <span id="webinar-role-pill" class="role-pill attendee hidden">👁️ Attendee</span>
        <button id="room-badge-pill" class="room-badge-pill hidden" type="button" title="Current Room — Click to switch or transfer rooms">🏠 Main</button>
        <span id="timer-pill" class="timer-pill hidden">⏱️ 00:00</span>
        <button id="extend-time-btn" class="secondary hidden" type="button" style="padding: 2px 7px; font-size: 0.72rem; border-radius: 999px;" title="Extend meeting by 15 minutes">+15m</button>
        <span id="joining-count-pill" class="joining-pill hidden">⏳ 0</span>
        <span id="recording-pill" class="rec-pill hidden">● REC</span>
        <span class="call-sub" id="call-sub"></span>
        <button id="copy-call-link-btn" class="meet-right-btn" type="button" title="Copy Meeting Link" style="width:32px;height:32px;font-size:0.88rem;">🔗</button>
      </div>
      <div class="primary-controls">
        <div id="mic-menu-wrap" class="mic-menu-wrap">
          <button id="mic-main-btn" class="meet-btn" type="button" title="Microphone / Anti-Feedback / Speaker Only Options">🎤 <span class="hide-sm">Mic</span> ▾</button>
          <div id="mic-popover" class="mic-popover hidden">
            <button id="use-mic-btn" type="button">🎤 Use Microphone</button>
            <button id="use-speaker-btn" type="button">🔊 Speaker Only (Mic Off)</button>
            <button id="popover-antifb-btn" type="button">🛡️ Anti-Feedback: ON</button>
            <button id="popover-vfx-btn" type="button">🎙️ HD Voice &amp; FX Studio</button>
          </div>
        </div>
        <button id="mute-speaker-btn" class="meet-btn icon-only" type="button" title="Mute or unmute incoming speaker audio">🔊</button>
        <button id="cam-btn" class="meet-btn icon-only" type="button" title="Toggle Camera">📷</button>
        <button id="toggle-reactions-btn" class="meet-btn icon-only meet-blue" type="button" title="Show / Hide Reactions">😊</button>
        <button id="screen-btn" class="meet-btn icon-only" type="button" title="Share Screen">🖥️</button>
        <button id="mobile-more-btn" class="meet-btn icon-only" type="button" title="More Options (CC, Cam FX, View, Quality, Whiteboard, Host)">⋮</button>
        <button id="leave-btn" class="meet-hangup" type="button" title="Leave Meeting"><svg width="22" height="22" viewBox="0 0 24 24" fill="currentColor"><path d="M12 9c-1.6 0-3.15.25-4.6.72v3.1c0 .39-.23.74-.56.9-.98.49-1.87 1.12-2.66 1.85-.18.18-.43.28-.7.28-.28 0-.53-.11-.71-.29L.29 13.08a.956.956 0 0 1-.29-.7c0-.28.11-.53.29-.71C3.34 8.78 7.46 7 12 7s8.66 1.78 11.71 4.67c.18.18.29.43.29.71 0 .28-.11.53-.29.71l-2.48 2.48c-.18.18-.43.29-.71.29-.27 0-.52-.11-.7-.28a11.27 11.27 0 0 0-2.67-1.85.996.996 0 0 1-.56-.9v-3.1C15.15 9.25 13.6 9 12 9z"/></svg></button>
      </div>
      <div class="meet-bar-right">
        <span id="participant-count" class="count-pill hide-sm" style="display:none;">👥 1 / 100</span>
        <button id="toggle-participants-btn" class="meet-right-btn" type="button" title="Participants &amp; Rooms">👥<span id="participants-btn-count" class="count-sup">1</span><span id="joining-btn-badge" class="badge amber hidden" style="right:auto;left:0;">0</span></button>
        <button id="toggle-qa-btn" class="meet-right-btn" type="button" title="Webinar / Meeting Q&amp;A">❓<span id="qa-badge" class="badge hidden">0</span></button>
        <button id="toggle-chat-btn" class="meet-right-btn" type="button" title="Chat">💬<span id="chat-total-badge" class="badge hidden">0</span></button>
        <button id="wb-toggle-btn" class="meet-right-btn hide-sm" type="button" title="Whiteboard">🎨</button>
      </div>
      <div class="secondary-controls">
        <button id="cc-btn" class="secondary" type="button">💬 CC: Off</button>
        <button id="cam-fx-btn" class="secondary" type="button" title="Change background (no green screen), styles &amp; camera effects">🎭 Cam FX</button>
        <button id="voice-fx-btn" class="secondary" type="button" title="HD Voice, Anti-Feedback &amp; Voice Changer">🎙️ Voice FX</button>
        <button id="chat-sound-menu-btn" class="secondary" type="button" title="Toggle chat send &amp; receive sound">🔔 Chat Sound: On</button>
        <select id="chat-sound-tone-menu" title="Chat Send &amp; Receive Sound Tone"><option value="pop">🫧 Chat Tone: Pop</option><option value="chime">🔔 Chat Tone: Chime</option><option value="crystal">✨ Chat Tone: Crystal</option><option value="tap">🪵 Chat Tone: Tap</option><option value="blip">🎮 Chat Tone: Blip</option><option value="piano">🎹 Chat Tone: Piano</option><option value="retro">🕹️ Chat Tone: Retro</option></select>
        <select id="view-mode-select" title="Switch Meeting View"><option value="grid">📐 Grid View</option><option value="speaker">🎤 Speaker View</option><option value="sidebar">◫ Sidebar View</option><option value="compact">🪪 Compact View</option></select>
        <select id="quality-mode-select" title="Video Quality &amp; Smoothness"><option value="auto">🎥 Auto HD (Smooth)</option><option value="hd">🌟 Full HD (1080p Real-Time)</option><option value="saver">📶 Data Saver (360p)</option></select>
        <select id="call-theme-select" title="Appearance Mode"><option value="dark">🌙 Night</option><option value="system">🌓 System</option><option value="light">☀️ Light</option></select>
        <button id="wake-lock-btn" class="secondary" type="button" title="Keep phone screen awake even when camera is off">🔆 Awake: On</button>
        <button id="pip-btn" class="secondary" type="button" title="Open floating mini window (Picture-in-Picture)">🪟 Float Screen</button>
        <button id="snapshot-btn" class="secondary" title="Take clean snapshot of video stage">📸 Snapshot</button>
        <button id="wb-menu-btn" class="secondary mobile-only" type="button">🎨 Whiteboard</button>
        <button id="host-record-btn" class="secondary hidden">🔴 Record</button>
        <button id="host-lock-room-btn" class="secondary hidden"></button>
        <button id="host-join-policy-btn" class="secondary hidden"></button>
        <button id="host-policy-btn" class="secondary hidden"></button>
        <button id="host-voice-fx-btn" class="secondary hidden" type="button"></button>
        <button id="host-chat-mode-btn" class="secondary hidden"></button>
        <button id="host-rooms-switch-btn" class="secondary hidden" type="button"></button>
        <button id="host-add-room-btn" class="secondary hidden" type="button">➕ Add Room</button>
        <select id="bell-ringtone-select" title="Entry Bell Ringtone"><option value="classic">🔔 Classic Chime</option><option value="doorbell">🚪 Ding-Dong Doorbell</option><option value="crystal">✨ Crystal Arpeggio</option><option value="piano">🎹 Soft Piano</option><option value="zen">🪷 Zen Temple Bell</option><option value="retro">🕹️ Retro Chime</option></select>
        <button id="host-bell-btn" class="secondary hidden" type="button"></button>
        <button id="app-marker-menu-btn" class="secondary" type="button">✏️ Floating Marker: Off</button>
        <button id="desktop-marker-menu-btn" class="secondary" type="button" title="Install Fire-Hub Desktop Marker Setup (No Python Required)">💿 Desktop Marker Setup</button>
        <button id="host-stop-share-btn" class="danger hidden">Stop Share</button>
        <button id="host-end-meeting-btn" class="danger hidden" type="button">🛑 End Meeting for All</button>
      </div>
    </footer>
  </div>
  <script>
  const VIEW_MODES = ["grid", "speaker", "sidebar", "compact"];
    const VIEW_LABELS = { grid: "📐 Grid View", speaker: "🎤 Speaker View", sidebar: "◫ Sidebar View", compact: "🪪 Compact View" };
    const FORMAT_LABELS = { regular: "💬 Regular Meeting", large: "🏟️ Large Meeting", webinar: "🎙️ Webinar", event: "🎪 Event Hub" };
    const MIC_CONSTRAINTS = {
      echoCancellation: { ideal: true },
      noiseSuppression: { ideal: true },
      autoGainControl: { ideal: true },
      channelCount: 1,
      sampleRate: { ideal: 48000 },
      sampleSize: { ideal: 16 },
      googEchoCancellation: true,
      googDAEchoCancellation: true,
      googAutoGainControl: true,
      googNoiseSuppression: true,
      googHighpassFilter: true,
      googTypingNoiseDetection: true
    };
    const CAM_PUBLISH_DEFAULTS = {
      videoCodec: "vp8",
      backupCodec: false,
      videoEncoding: { maxBitrate: 2_500_000, maxFramerate: 30, priority: "high" },
      simulcast: true,
      videoSimulcastLayers: [LivekitClient.VideoPresets.h720, LivekitClient.VideoPresets.h360],
      degradationPreference: "maintain-framerate"
    };
    const MAX_AUDIO_SUBS = 28;
    const MAX_PARTICIPANT_ROWS = 80;
    const MAX_DM_OPTIONS = 100;
    const MAX_CHAT_DOM_MSGS = 200;
    const CHAT_EMOJIS = [
      "😀","😂","😍","🥳","😎","🤔","😅","😭","🙏","👍","👎","👏","🙌","🔥","🎉","❤️",
      "💯","✅","❌","⚠️","💡","📌","📎","📄","🖼️","🎥","🎤","🔊","💻","📱","⏰","🚀",
      "🤩","😊","😉","😇","🤗","🤝","💪","👀","✨","🌟","🎯","📝","📊","📁","🔒","🔓"
    ];

    const lobbyView = document.getElementById("lobby-view");
    const lobbyHomeSections = document.getElementById("lobby-home-sections");
    const scheduledMeetingsCard = document.getElementById("scheduled-meetings-card");
    const savedRecordingsCard = document.getElementById("saved-recordings-card");
    const myEventsCard = document.getElementById("my-events-card");
    const eventsList = document.getElementById("events-list");
    const refreshEventsBtn = document.getElementById("refresh-events-btn");
    const callView = document.getElementById("call-view");
    const nameInput = document.getElementById("name-input");
    const profileAvatarPreview = document.getElementById("profile-avatar-preview");
    const avatarFileInput = document.getElementById("avatar-file-input");
    const uploadAvatarBtn = document.getElementById("upload-avatar-btn");
    const clearAvatarBtn = document.getElementById("clear-avatar-btn");
    const lobbyThemeSelect = document.getElementById("lobby-theme-select");
    const profileSetupBox = document.getElementById("profile-setup-box");
    const userEmailBadge = document.getElementById("user-email-badge");
    const logoutBtn = document.getElementById("logout-btn");
    const lobbyHeader = document.getElementById("lobby-header");
    const authCard = document.getElementById("auth-card");
    const authTitle = document.getElementById("auth-title");
    const authSubtitle = document.getElementById("auth-subtitle");
    const authErrorBox = document.getElementById("auth-error");
    const authInfoBox = document.getElementById("auth-info");
    let currentUser = null;
    let userPmiCode = "";

    const pmiBox = document.getElementById("pmi-box");
    const pmiCodeText = document.getElementById("pmi-code-text");
    const instantUsePmiChk = document.getElementById("instant-use-pmi-chk");
    const pmiCopyBtn = document.getElementById("pmi-copy-btn");
    const pmiRegenBtn = document.getElementById("pmi-regen-btn");

    const roomInput = document.getElementById("room-input");
    const joinBtn = document.getElementById("join-btn");
    const instantBtn = document.getElementById("instant-btn");
    const instantTitle = document.getElementById("instant-title");
    const instantFormat = document.getElementById("instant-format");
    const instantMaxUsers = document.getElementById("instant-max-users");
    const instantNumRooms = document.getElementById("instant-num-rooms");
    const instantJoinMode = document.getElementById("instant-join-mode");
    const instantDuration = document.getElementById("instant-duration");
    const instantChatMode = document.getElementById("instant-chat-mode");
    const instantApprovalChk = document.getElementById("instant-approval-chk");
    const instantVoiceFxChk = document.getElementById("instant-voicefx-chk");
    const instantRecordChk = document.getElementById("instant-record-chk");
    const instantBellChk = document.getElementById("instant-bell-chk");
    const instantBellRingtone = document.getElementById("instant-bell-ringtone");

    const directRoomCard = document.getElementById("direct-room-card");
    const directRoomTitle = document.getElementById("direct-room-title");
    const directRoomBadges = document.getElementById("direct-room-badges");
    const directRoomTime = document.getElementById("direct-room-time");
    const directRoomPerms = document.getElementById("direct-room-perms");
    const directRoomLink = document.getElementById("direct-room-link");
    const directExpNotice = document.getElementById("direct-exp-notice");
    const directExpMsg = document.getElementById("direct-exp-msg");
    const directRecoverBtn = document.getElementById("direct-recover-btn");
    const directBackHomeBtn = document.getElementById("direct-back-home-btn");
    const directRoomActions = document.getElementById("direct-room-actions");
    const directRegBox = document.getElementById("direct-reg-box");
    const regNameInput = document.getElementById("reg-name-input");
    const regNoteInput = document.getElementById("reg-note-input");
    const directRegBtn = document.getElementById("direct-reg-btn");
    const directJoinBtn = document.getElementById("direct-join-btn");
    const directCopyBtn = document.getElementById("direct-copy-btn");
    const directIcsBtn = document.getElementById("direct-ics-btn");

    const eventHubCard = document.getElementById("event-hub-card");
    const eventHubTitle = document.getElementById("event-hub-title");
    const eventHubMeta = document.getElementById("event-hub-meta");
    const eventHubDesc = document.getElementById("event-hub-desc");
    const eventHubBackBtn = document.getElementById("event-hub-back-btn");
    const eventHubCopyBtn = document.getElementById("event-hub-copy-btn");
    const eventHubSessions = document.getElementById("event-hub-sessions");
    const eventHubAddBox = document.getElementById("event-hub-add-box");
    const hubAddTitle = document.getElementById("hub-add-title");
    const hubAddSpeaker = document.getElementById("hub-add-speaker");
    const hubAddFormat = document.getElementById("hub-add-format");
    const hubAddBtn = document.getElementById("hub-add-btn");

    const eventCreatorCard = document.getElementById("event-creator-card");
    const eventTitleInput = document.getElementById("event-title-input");
    const eventTimeInput = document.getElementById("event-time-input");
    const eventDescInput = document.getElementById("event-desc-input");
    const eventSessionsBuilder = document.getElementById("event-sessions-builder");
    const addEventSessionRowBtn = document.getElementById("add-event-session-row-btn");
    const createEventBtn = document.getElementById("create-event-btn");
    const eventCreateResult = document.getElementById("event-create-result");
    const eventLinkBox = document.getElementById("event-link-box");
    const openEventHubBtn = document.getElementById("open-event-hub-btn");
    const copyEventLinkBtn = document.getElementById("copy-event-link-btn");

    const schedTitle = document.getElementById("sched-title");
    const schedTime = document.getElementById("sched-time");
    const schedRecurrence = document.getElementById("sched-recurrence");
    const schedFormat = document.getElementById("sched-format");
    const schedMaxUsers = document.getElementById("sched-max-users");
    const schedNumRooms = document.getElementById("sched-num-rooms");
    const schedDuration = document.getElementById("sched-duration");
    const schedJoinMode = document.getElementById("sched-join-mode");
    const schedChatMode = document.getElementById("sched-chat-mode");
    const schedRegChk = document.getElementById("sched-reg-chk");
    const schedApprovalChk = document.getElementById("sched-approval-chk");
    const schedVoiceFxChk = document.getElementById("sched-voicefx-chk");
    const schedRecordChk = document.getElementById("sched-record-chk");
    const schedBellChk = document.getElementById("sched-bell-chk");
    const schedBellRingtone = document.getElementById("sched-bell-ringtone");
    const schedBtn = document.getElementById("sched-btn");
    const schedResult = document.getElementById("sched-result");
    const schedLinkBox = document.getElementById("sched-link-box");
    const schedStartBtn = document.getElementById("sched-start-btn");
    const schedCopyBtn = document.getElementById("sched-copy-btn");
    const schedInviteMsg = document.getElementById("sched-invite-msg");
    const schedCopyInviteBtn = document.getElementById("sched-copy-invite-btn");
    const schedIcsBtn = document.getElementById("sched-ics-btn");
    const meetingList = document.getElementById("meeting-list");
    const deletedMeetingsWrap = document.getElementById("deleted-meetings-wrap");
    const deletedMeetingList = document.getElementById("deleted-meeting-list");
    const refreshListBtn = document.getElementById("refresh-list-btn");
    const recordingList = document.getElementById("recording-list");
    const refreshRecBtn = document.getElementById("refresh-rec-btn");
    const playerModal = document.getElementById("player-modal");
    const playerTitle = document.getElementById("player-title");
    const playerVideo = document.getElementById("player-video");
    const playerCloseBtn = document.getElementById("player-close-btn");
    const imgLightbox = document.getElementById("img-lightbox");
    const imgLightboxTitle = document.getElementById("img-lightbox-title");
    const imgLightboxImg = document.getElementById("img-lightbox-img");
    const imgLightboxDownload = document.getElementById("img-lightbox-download");
    const imgLightboxClose = document.getElementById("img-lightbox-close");
    const leaveConfirmModal = document.getElementById("leave-confirm-modal");
    const leaveConfirmMsg = document.getElementById("leave-confirm-msg");
    const leaveConfirmNo = document.getElementById("leave-confirm-no");
    const leaveConfirmYes = document.getElementById("leave-confirm-yes");
    const leaveEndAllBtn = document.getElementById("leave-end-all-btn");
    const kickConfirmModal = document.getElementById("kick-confirm-modal");
    const kickConfirmMsg = document.getElementById("kick-confirm-msg");
    const kickConfirmNo = document.getElementById("kick-confirm-no");
    const kickConfirmYes = document.getElementById("kick-confirm-yes");
    const kickedModal = document.getElementById("kicked-modal");
    const kickedModalMsg = document.getElementById("kicked-modal-msg");
    const kickedModalOk = document.getElementById("kicked-modal-ok");
    const unmuteRequestModal = document.getElementById("unmute-request-modal");
    const unmuteRequestModalMsg = document.getElementById("unmute-request-modal-msg");
    const unmuteRequestNo = document.getElementById("unmute-request-no");
    const unmuteRequestYes = document.getElementById("unmute-request-yes");
    const camFxModal = document.getElementById("cam-fx-modal");
    const fxPreviewVideo = document.getElementById("fx-preview-video");
    const fxPreviewOff = document.getElementById("fx-preview-off");
    const fxStatusPill = document.getElementById("fx-status-pill");
    const fxBgColorInput = document.getElementById("fx-bg-color-input");
    const fxBgFileInput = document.getElementById("fx-bg-file-input");
    const fxMirrorChk = document.getElementById("fx-mirror-chk");
    const fxResetBtn = document.getElementById("fx-reset-btn");
    const fxToggleCamBtn = document.getElementById("fx-toggle-cam-btn");
    const fxCloseBtn = document.getElementById("fx-close-btn");
    const voiceFxModal = document.getElementById("voice-fx-modal");
    const vfxCloseBtn = document.getElementById("vfx-close-btn");
    const vfxHostLockedBanner = document.getElementById("vfx-host-locked-banner");
    const vfxStatusPill = document.getElementById("vfx-status-pill");
    const vfxMicState = document.getElementById("vfx-mic-state");
    const vfxMeterFill = document.getElementById("vfx-meter-fill");
    const vfxAntiFbChk = document.getElementById("vfx-antifb-chk");
    const vfxHdVoiceChk = document.getElementById("vfx-hdvoice-chk");
    const vfxPitchSlider = document.getElementById("vfx-pitch-slider");
    const vfxPitchLabel = document.getElementById("vfx-pitch-label");
    const vfxMonitorChk = document.getElementById("vfx-monitor-chk");
    const vfxEnableMicBtn = document.getElementById("vfx-enable-mic-btn");
    const vfxResetBtn = document.getElementById("vfx-reset-btn");

    const pipVideo = document.getElementById("pip-video");
    const callTitleText = document.getElementById("call-title-text");
    const formatBadgePill = document.getElementById("format-badge-pill");
    const hostBadge = document.getElementById("host-badge");
    const webinarRolePill = document.getElementById("webinar-role-pill");
    const roomBadgePill = document.getElementById("room-badge-pill");
    const participantCountEl = document.getElementById("participant-count");
    const timerPill = document.getElementById("timer-pill");
    const extendTimeBtn = document.getElementById("extend-time-btn");
    const joiningCountPill = document.getElementById("joining-count-pill");
    const recordingPill = document.getElementById("recording-pill");
    const callSub = document.getElementById("call-sub");
    const copyCallLinkBtn = document.getElementById("copy-call-link-btn");
    const controlsDock = document.getElementById("controls-dock");
    const mobileMoreBtn = document.getElementById("mobile-more-btn");
    const hostRecordBtn = document.getElementById("host-record-btn");
    const hostLockRoomBtn = document.getElementById("host-lock-room-btn");
    const hostJoinPolicyBtn = document.getElementById("host-join-policy-btn");
    const hostPolicyBtn = document.getElementById("host-policy-btn");
    const hostVoiceFxBtn = document.getElementById("host-voice-fx-btn");
    const hostChatModeBtn = document.getElementById("host-chat-mode-btn");
    const hostRoomsSwitchBtn = document.getElementById("host-rooms-switch-btn");
    const hostAddRoomBtn = document.getElementById("host-add-room-btn");
    const hostBellBtn = document.getElementById("host-bell-btn");
    const bellRingtoneSelect = document.getElementById("bell-ringtone-select");
    const hostStopShareBtn = document.getElementById("host-stop-share-btn");
    const hostEndMeetingBtn = document.getElementById("host-end-meeting-btn");
    const camFxBtn = document.getElementById("cam-fx-btn");
    const voiceFxBtn = document.getElementById("voice-fx-btn");
    const chatSoundMenuBtn = document.getElementById("chat-sound-menu-btn");
    const chatSoundToneMenu = document.getElementById("chat-sound-tone-menu");
    const viewModeSelect = document.getElementById("view-mode-select");
    const qualityModeSelect = document.getElementById("quality-mode-select");
    const callThemeSelect = document.getElementById("call-theme-select");
    const wakeLockBtn = document.getElementById("wake-lock-btn");
    const pipBtn = document.getElementById("pip-btn");
    const viewSwipeToast = document.getElementById("view-swipe-toast");
    const micMenuWrap = document.getElementById("mic-menu-wrap");
    const micMainBtn = document.getElementById("mic-main-btn");
    const micPopover = document.getElementById("mic-popover");
    const useMicBtn = document.getElementById("use-mic-btn");
    const useSpeakerBtn = document.getElementById("use-speaker-btn");
    const popoverAntiFbBtn = document.getElementById("popover-antifb-btn");
    const popoverVfxBtn = document.getElementById("popover-vfx-btn");
    const muteSpeakerBtn = document.getElementById("mute-speaker-btn");
    const camBtn = document.getElementById("cam-btn");
    const snapshotBtn = document.getElementById("snapshot-btn");
    const wbToggleBtn = document.getElementById("wb-toggle-btn");
    const wbMenuBtn = document.getElementById("wb-menu-btn");
    const screenBtn = document.getElementById("screen-btn");
    const ccBtn = document.getElementById("cc-btn");
    const toggleReactionsBtn = document.getElementById("toggle-reactions-btn");
    const reactionBar = document.getElementById("reaction-bar");
    const toggleParticipantsBtn = document.getElementById("toggle-participants-btn");
    const participantsBtnCount = document.getElementById("participants-btn-count");
    const joiningBtnBadge = document.getElementById("joining-btn-badge");
    const toggleQaBtn = document.getElementById("toggle-qa-btn");
    const qaBadge = document.getElementById("qa-badge");
    const toggleChatBtn = document.getElementById("toggle-chat-btn");
    const chatTotalBadge = document.getElementById("chat-total-badge");
    const leaveBtn = document.getElementById("leave-btn");
    const audioContainer = document.getElementById("audio-container");
    const screenStage = document.getElementById("screen-stage");
    const screenStageLabel = document.getElementById("screen-stage-label");
    const screenFsTimer = document.getElementById("screen-fs-timer");
    const screenZoomOutBtn = document.getElementById("screen-zoom-out-btn");
    const screenZoomResetBtn = document.getElementById("screen-zoom-reset-btn");
    const screenZoomInBtn = document.getElementById("screen-zoom-in-btn");
    const screenWarningPopup = document.getElementById("screen-warning-popup");
    const screenVideoWrap = document.getElementById("screen-video-wrap");
    const screenZoomStage = document.getElementById("screen-zoom-stage");
    const screenStageVideo = document.getElementById("screen-stage-video");
    const screenFullscreenBtn = document.getElementById("screen-fullscreen-btn");
    const whiteboardStage = document.getElementById("whiteboard-stage");
    const wbCanvas = document.getElementById("wb-canvas");
    const wbPreviewCanvas = document.getElementById("wb-preview-canvas");
    const wbCtx = wbCanvas.getContext("2d");
    const wbPreviewCtx = wbPreviewCanvas.getContext("2d");
    const wbSizeSelect = document.getElementById("wb-size");
    const wbUndoBtn = document.getElementById("wb-undo-btn");
    const wbClearBtn = document.getElementById("wb-clear-btn");
    const wbSaveBtn = document.getElementById("wb-save-btn");
    const wbLockBtn = document.getElementById("wb-lock-btn");
    const wbLockedPill = document.getElementById("wb-locked-pill");
    const wbFullscreenBtn = document.getElementById("wb-fullscreen-btn");
    const wbCloseBtn = document.getElementById("wb-close-btn");
    const videoGrid = document.getElementById("video-grid");
    const captionBar = document.getElementById("caption-bar");
    const captionSpeaker = document.getElementById("caption-speaker");
    const captionText = document.getElementById("caption-text");
    const paginationBar = document.getElementById("pagination-bar");
    const prevPageBtn = document.getElementById("prev-page-btn");
    const nextPageBtn = document.getElementById("next-page-btn");
    const pageIndicator = document.getElementById("page-indicator");
    const reactionLayer = document.getElementById("reaction-layer");
    const bannerContainer = document.getElementById("banner-container");
    const joinOptionsOverlay = document.getElementById("join-options-overlay");
    const modalAvatarPreview = document.getElementById("modal-avatar-preview");
    const joinModalTitle = document.getElementById("join-modal-title");
    const joinModalDesc = document.getElementById("join-modal-desc");
    const modalMicBtn = document.getElementById("modal-mic-btn");
    const modalSpeakerBtn = document.getElementById("modal-speaker-btn");
    const modalAttendeeBtn = document.getElementById("modal-attendee-btn");
    const modalMediaHr = document.getElementById("modal-media-hr");
    const modalMediaRow = document.getElementById("modal-media-row");
    const modalCamBtn = document.getElementById("modal-cam-btn");
    const modalFxBtn = document.getElementById("modal-fx-btn");
    const modalVfxBtn = document.getElementById("modal-vfx-btn");
    const waitingRoomOverlay = document.getElementById("waiting-room-overlay");
    const waitingAvatarPreview = document.getElementById("waiting-avatar-preview");
    const waitingRoomStatus = document.getElementById("waiting-room-status");
    const cancelWaitingBtn = document.getElementById("cancel-waiting-btn");
    const participantsPanel = document.getElementById("participants-panel");
    const participantsPanelTitle = document.getElementById("participants-panel-title");
    const closeParticipantsBtn = document.getElementById("close-participants-btn");
    const participantSearch = document.getElementById("participant-search");
    const participantsList = document.getElementById("participants-list");
    const qaPanel = document.getElementById("qa-panel");
    const qaCountHdr = document.getElementById("qa-count-hdr");
    const closeQaBtn = document.getElementById("close-qa-btn");
    const qaList = document.getElementById("qa-list");
    const qaInput = document.getElementById("qa-input");
    const qaAnonChk = document.getElementById("qa-anon-chk");
    const sendQaBtn = document.getElementById("send-qa-btn");
    const chatPanel = document.getElementById("chat-panel");
    const chatTabsBar = chatPanel.querySelector(".chat-tabs-bar");
    const closeChatBtn = document.getElementById("close-chat-btn");
    const discordTopBar = document.getElementById("discord-top-bar");
    const discordChannelsToggle = document.getElementById("discord-channels-toggle");
    const discordChannelHash = document.getElementById("discord-channel-hash");
    const discordChannelTitle = document.getElementById("discord-channel-title");
    const discordChannelTopic = document.getElementById("discord-channel-topic");
    const discordExpandBtn = document.getElementById("discord-expand-btn");
    const discordCloseChatBtn = document.getElementById("discord-close-chat-btn");
    const discordSidebar = document.getElementById("discord-sidebar");
    const discordServerName = document.getElementById("discord-server-name");
    const discordChGeneral = document.getElementById("discord-ch-general");
    const discordBadgePublic = document.getElementById("discord-badge-public");
    const discordBadgePrivate = document.getElementById("discord-badge-private");
    const discordDmSearch = document.getElementById("discord-dm-search");
    const discordDmList = document.getElementById("discord-dm-list");
    const discordSelfAvatar = document.getElementById("discord-self-avatar");
    const discordSelfName = document.getElementById("discord-self-name");
    const discordSelfStatus = document.getElementById("discord-self-status");
    const chatSoundToggleBtn = document.getElementById("chat-sound-toggle-btn");
    const chatSoundToneSelect = document.getElementById("chat-sound-tone-select");
    const chatSoundTestBtn = document.getElementById("chat-sound-test-btn");
    const tabPublic = document.getElementById("tab-public");
    const tabPrivate = document.getElementById("tab-private");
    const badgePublic = document.getElementById("badge-public");
    const badgePrivate = document.getElementById("badge-private");
    const dmBar = document.getElementById("dm-bar");
    const dmUnreadPills = document.getElementById("dm-unread-pills");
    const dmSearch = document.getElementById("dm-search");
    const dmTarget = document.getElementById("dm-target");
    const publicMessages = document.getElementById("public-messages");
    const privateMessages = document.getElementById("private-messages");
    const chatAttachPreview = document.getElementById("chat-attach-preview");
    const emojiPicker = document.getElementById("emoji-picker");
    const chatFileInput = document.getElementById("chat-file-input");
    const chatAttachBtn = document.getElementById("chat-attach-btn");
    const chatEmojiBtn = document.getElementById("chat-emoji-btn");
    const chatInput = document.getElementById("chat-input");
    const sendChatBtn = document.getElementById("send-chat-btn");

    const clientId = Math.random().toString(36).substring(2, 10) + Math.random().toString(36).substring(2, 6);
    let rejoinToken = "", uploadToken = "";

    let isMainHostServer = false, currentRoomId = null, currentMeetingTitle = "Meeting", maxUsersInRoom = 100;
    let sessionFormat = "regular", myWebinarRole = "host", panelistIds = new Set(), qaItems = [], unreadQa = 0;
    let requireRegistration = false, meetingRecurrence = "none", currentEventId = null;
    let numRoomsInMeeting = 1, currentSubRoom = 0, roomsAllowSelfSwitch = false;
    let allMeetingMembers = {}; // { [uid]: { id, name, avatar_v, sub_room } }
    let totalMeetingMembers = 1, subRoomCounts = {}, isLargeMemberCap = false;
    let ws = null, wsPingTimer = null, wsReconnectTimer = null, isLeavingCall = false, lkRoom = null, activeScreenPublication = null;
    let peerNames = {}, peerAvatarVers = {}, waitingUsers = {}, pendingScreenRequests = {};
    let waitingCount = 0, currentHostId = null, tileOrder = ["local"], currentPage = 1, tileReactionTimers = {};
    const seenMsgIds = new Set();

    let meetingEndsAtMs = null, serverTimeOffsetMs = 0, countdownTimer = null, realtimeSyncTimer = null, screenWarningTimer = null;
    let themeMode = localStorage.getItem("vc_theme") || "dark";
    let keepAwakeEnabled = localStorage.getItem("vc_keep_awake") !== "0";
    let wakeLockSentinel = null, bgKeepaliveCtx = null, bgKeepaliveAudio = null, bgKeepaliveStream = null, keepaliveWorker = null, keepaliveWorkerUrl = null, uiSoundCtx = null;
    let pipCanvas = null, pipWorker = null, pipWorkerUrl = null, pipDrawTimer = null, pipStream = null, isPipActive = false;

    let currentViewMode = localStorage.getItem("vc_view_mode") || "grid";
    let qualityMode = localStorage.getItem("vc_quality_mode") || "auto";
    let pinnedTileId = null, lastActiveSpeakerTileId = null, lastSpeakerSwitchAt = 0, lastSpeakerPromoteAt = 0, lastSpeakingKey = "";
    let lkSpeakingIds = new Set(), localMicSpeaking = false, localHoldTimer = null, localVadCtx = null, localVadTimer = null, swipeToastTimer = null;
    let participantsRenderTimer = null, dmRefreshTimer = null, subSyncTimer = null, lastVisibleTileCount = 1, currentVisibleTileIds = new Set(["local"]);
    const appliedTrackQuality = new Map(), audioLastSpokeAt = new Map();

    let wantMicOnJoin = false, wantCamOnJoin = false, micEnabled = false, camEnabled = false, speakerMuted = false;
    let isSharingScreen = false, hasJoinedRoom = false, isHost = false;
    let requireScreenApproval = true, requireJoinApproval = false, roomLocked = false, autoRecordOnJoin = false, isMeetingRecording = false;
    let allowVoiceChanger = true;
    let entryBellEnabled = true, entryBellRingtone = localStorage.getItem("vc_bell_ringtone") || "classic";
    let chatSoundEnabled = localStorage.getItem("vc_chat_sound_enabled") !== "0";
    let chatSoundTone = localStorage.getItem("vc_chat_sound_tone") || "pop";
    let activeSharer = null, activeSharerName = null, screenRequestPending = false, screenShareApproved = false;

    let screenZoomScale = 1, screenZoomTx = 0, screenZoomTy = 0;

    let camBgMode = localStorage.getItem("vc_cam_bg_mode") || "none";
    let camBgColor = localStorage.getItem("vc_cam_bg_color") || "#1e3a8a";
    let camBgCustomUrl = localStorage.getItem("vc_cam_bg_custom") || "";
    let camStyle = localStorage.getItem("vc_cam_style") || "none";
    let camEffect = localStorage.getItem("vc_cam_effect") || "none";
    let camMirror = localStorage.getItem("vc_cam_mirror") === "1";
    let rawCamStream = null, rawCamVideo = null, fxCanvas = null, fxCtx = null, personCanvas = null, personCtx = null;
    let segMaskCanvas = null, segMaskCtx = null, segInputCanvas = null, segInputCtx = null;
    let blurBgCanvas = null, blurBgCtx = null, fxStream = null, fxWorker = null, fxWorkerUrl = null, fxLoopTimer = null, fxRafId = null;
    let selfieSeg = null, segReady = false, segBusy = false, segInitPromise = null, lastSegSentAt = 0, lastFxFrameAt = 0, customBgImg = null;
    const presetBgCache = {}, fxParticles = [];

    let antiFeedbackEnabled = localStorage.getItem("vc_anti_feedback") !== "0";
    let hdVoiceEnabled = localStorage.getItem("vc_hd_voice") !== "0";
    let voicePreset = localStorage.getItem("vc_voice_preset") || "none";
    let voicePitch = Number(localStorage.getItem("vc_voice_pitch") || 0) || 0;
    let voiceMonitorSelf = false;
    let rawMicStream = null, voiceFxCtx = null, voiceFxDest = null, voiceFxWorkletLoaded = false, voiceFxWorkletLoading = null;
    let voiceFxSource = null, voiceFxMonitorGain = null, voiceFxDryAnalyser = null, voiceFxMeterTimer = null;
    let voiceFxActiveNodes = [], voiceFxPitchNode = null, voiceFxGateNode = null, voiceFxOscNode = null;
    let remoteMonitorCtx = null, remoteMonitorSources = new Map(), remoteAudioLevel = 0, remoteMonitorTimer = null;

    let wbOpen = false, wbLocked = false, wbTool = "pen", wbColor = "#111827", wbHistory = [];
    let wbIsDrawing = false, wbCurrentStroke = null, wbLastPoint = null, wbLastLiveSentAt = 0;

    let isRecordingLocally = false, mediaRecorder = null, recordedChunks = [];
    let recAudioCtx = null, recAudioDest = null, recSilentOsc = null, recConnectedTrackIds = new Set();
    let recCanvas = null, recDrawTimer = null, recWorker = null, recWorkerUrl = null, recStartTime = 0, recStopPromise = null, localScreenMirrorVideo = null;

    let captionsEnabled = false, speechRecognition = null, captionClearTimer = null, lastCaptionSentAt = 0;
    let whisperWorker = null, whisperWorkerUrl = null, whisperReady = false, whisperBusy = false;
    let whisperAudioCtx = null, whisperProcessor = null, whisperSilentGain = null, whisperSources = new Map();
    let whisperBuffers = [], whisperSampleCount = 0, whisperVoiceFrames = 0, whisperActiveSpeakerLabel = "Speaker";

    let activeChatTab = "public", unreadPublic = 0, unreadPrivate = 0, unreadDmByUser = {}, localAvatar = localStorage.getItem("vc_avatar") || "";
    let chatViewMode = "standard", pendingKickTarget = null;
    let pendingChatFiles = [], isSendingChat = false;

    function syncFormatDefaults(formatEl, maxEl) {
      if (!formatEl || !maxEl) return;
      if (formatEl.value === "regular") maxEl.value = "100";
      else if (formatEl.value === "large") maxEl.value = "500";
      else if (formatEl.value === "webinar") maxEl.value = "1000";
    }
    instantFormat?.addEventListener("change", () => syncFormatDefaults(instantFormat, instantMaxUsers));
    schedFormat?.addEventListener("change", () => syncFormatDefaults(schedFormat, schedMaxUsers));

    if (window.innerWidth <= 900) {
      reactionBar.classList.add("hidden");
      toggleReactionsBtn.classList.remove("meet-blue");
    }
    toggleReactionsBtn.onclick = () => {
      const show = reactionBar.classList.contains("hidden");
      reactionBar.classList.toggle("hidden", !show);
      toggleReactionsBtn.classList.toggle("meet-blue", show);
    };

    micMainBtn.onclick = (e) => {
      e.preventDefault(); e.stopPropagation();
      if (sessionFormat === "webinar" && myWebinarRole === "attendee") {
        showNoticeBanner("👁️ You are a Webinar Attendee (listen-only). Ask the host to promote you to Panelist to speak.", "", 3500);
        return;
      }
      controlsDock.classList.remove("more-open");
      micPopover.classList.toggle("hidden");
    };

    const secondaryControlsEl = document.querySelector(".secondary-controls");
    mobileMoreBtn.onclick = (e) => {
      e.preventDefault(); e.stopPropagation();
      micPopover.classList.add("hidden");
      const willOpen = !controlsDock.classList.contains("more-open");
      if (willOpen && secondaryControlsEl) {
        secondaryControlsEl.style.bottom = window.innerWidth <= 900 ? `${controlsDock.offsetHeight + 8}px` : "";
      }
      controlsDock.classList.toggle("more-open", willOpen);
    };
    document.addEventListener("click", (e) => {
      if (!controlsDock.contains(e.target)) controlsDock.classList.remove("more-open");
      if (micMenuWrap && !micMenuWrap.contains(e.target)) micPopover.classList.add("hidden");
    });

    async function checkOwnerAccess() {
      try { isMainHostServer = Boolean((await (await fetch("/api/owner-status")).json()).is_main_host); } catch { isMainHostServer = false; }
      scheduledMeetingsCard.classList.toggle("hidden", !currentUser);
      savedRecordingsCard.classList.toggle("hidden", !isMainHostServer);
      if (currentUser) loadMeetings();
      if (isMainHostServer) loadRecordings();
    }

    nameInput.value = localStorage.getItem("vc_display_name") || "User-" + clientId.slice(0, 4);
    nameInput.addEventListener("input", () => { localStorage.setItem("vc_display_name", nameInput.value.trim()); renderAvatarPreviews(); });
    function getDisplayName() { return nameInput.value.trim() || "Guest"; }

    function getSubRoomLabel(idx) {
      const n = Number(idx || 0);
      return n <= 0 ? "Main Room" : `Room ${n}`;
    }

    function isSafeAvatarUrl(url) {
      if (typeof url !== "string" || !url) return false;
      if (/^data:image\/(png|jpeg|webp|gif);base64,[A-Za-z0-9+/=]+$/.test(url) && url.length <= 200000) return true;
      if (/^\/api\/avatars\/[a-zA-Z0-9_.-]{3,64}\/[a-zA-Z0-9_.-]{3,64}(\?v=[a-zA-Z0-9]+)?$/.test(url)) return true;
      return false;
    }
    function getAvatarSrc(id, verOverride = "") {
      if (id === "local" || id === clientId) return isSafeAvatarUrl(localAvatar) ? localAvatar : "";
      const ver = verOverride || peerAvatarVers[id] || "";
      if (!ver || !currentRoomId) return "";
      return `/api/avatars/${encodeURIComponent(currentRoomId)}/${encodeURIComponent(id)}?v=${encodeURIComponent(ver)}`;
    }
    function renderAvatarCircle(el, avatarUrl, name) {
      if (!el) return;
      const fallbackText = (name || "U").trim().slice(0, 2).toUpperCase();
      if (isSafeAvatarUrl(avatarUrl)) {
        const existingImg = el.querySelector("img");
        if (existingImg && existingImg.dataset.src === avatarUrl) return;
        el.classList.add("has-img");
        el.closest(".placeholder")?.classList.add("has-avatar-img");
        el.innerHTML = "";
        const img = document.createElement("img");
        img.dataset.src = avatarUrl;
        img.src = avatarUrl;
        img.alt = "Avatar";
        img.decoding = "async";
        img.onerror = () => {
          el.classList.remove("has-img");
          el.closest(".placeholder")?.classList.remove("has-avatar-img");
          el.textContent = fallbackText;
        };
        el.appendChild(img);
      } else {
        el.classList.remove("has-img");
        el.closest(".placeholder")?.classList.remove("has-avatar-img");
        el.textContent = fallbackText;
      }
    }
    function renderAvatarPreviews() {
      const name = getDisplayName();
      if (!isSafeAvatarUrl(localAvatar)) localAvatar = "";
      renderAvatarCircle(profileAvatarPreview, localAvatar, name);
      renderAvatarCircle(modalAvatarPreview, localAvatar, name);
      renderAvatarCircle(waitingAvatarPreview, localAvatar, name);
      clearAvatarBtn.classList.toggle("hidden", !localAvatar);
    }
    uploadAvatarBtn.onclick = () => avatarFileInput.click();
    avatarFileInput.onchange = (e) => {
      const file = e.target.files?.[0]; if (!file) return;
      const reader = new FileReader();
      reader.onload = (ev) => {
        const img = new Image();
        img.onload = () => {
          const size = Math.min(img.width, img.height);
          const encodeAvatar = (dim) => {
            const canvas = document.createElement("canvas"); canvas.width = dim; canvas.height = dim;
            const ctx = canvas.getContext("2d");
            ctx.imageSmoothingEnabled = true; ctx.imageSmoothingQuality = "high";
            ctx.drawImage(img, (img.width - size) / 2, (img.height - size) / 2, size, size, 0, 0, dim, dim);
            for (const [mime, q] of [["image/webp", 0.86], ["image/webp", 0.72], ["image/jpeg", 0.84], ["image/jpeg", 0.72], ["image/jpeg", 0.58]]) {
              const out = canvas.toDataURL(mime, q);
              if ((mime !== "image/webp" || out.startsWith("data:image/webp")) && out.length <= 150000) return out;
            }
            return "";
          };
          let dataUrl = encodeAvatar(Math.min(512, size)) || encodeAvatar(320) || encodeAvatar(224);
          if (!dataUrl) {
            const c = document.createElement("canvas"); c.width = 192; c.height = 192;
            c.getContext("2d").drawImage(img, (img.width - size) / 2, (img.height - size) / 2, size, size, 0, 0, 192, 192);
            dataUrl = c.toDataURL("image/jpeg", 0.6);
          }
          localAvatar = dataUrl;
          try { localStorage.setItem("vc_avatar", localAvatar); } catch {}
          renderAvatarPreviews();
        };
        img.src = ev.target.result;
      };
      reader.readAsDataURL(file); avatarFileInput.value = "";
    };
    clearAvatarBtn.onclick = () => { localAvatar = ""; localStorage.removeItem("vc_avatar"); renderAvatarPreviews(); };
    renderAvatarPreviews();

    const systemLightMq = window.matchMedia ? window.matchMedia("(prefers-color-scheme: light)") : null;
    function applyTheme(mode) {
      if (!["dark", "system", "light"].includes(mode)) mode = "dark";
      themeMode = mode;
      try { localStorage.setItem("vc_theme", mode); } catch {}
      if (lobbyThemeSelect) lobbyThemeSelect.value = mode;
      if (callThemeSelect) callThemeSelect.value = mode;
      const resolved = mode === "system" ? (systemLightMq?.matches ? "light" : "dark") : mode;
      document.documentElement.setAttribute("data-theme", resolved);
    }
    lobbyThemeSelect.onchange = () => applyTheme(lobbyThemeSelect.value);
    callThemeSelect.onchange = () => { applyTheme(callThemeSelect.value); controlsDock.classList.remove("more-open"); };
    if (systemLightMq?.addEventListener) systemLightMq.addEventListener("change", () => { if (themeMode === "system") applyTheme("system"); });
    applyTheme(themeMode);
    function unlockUiAudio() {
      try {
        const AudioCtx = window.AudioContext || window.webkitAudioContext;
        if (!AudioCtx) return null;
        if (!uiSoundCtx || uiSoundCtx.state === "closed") uiSoundCtx = new AudioCtx({ latencyHint: "interactive" });
        if (uiSoundCtx.state === "suspended") uiSoundCtx.resume().catch(() => {});
        return uiSoundCtx;
      } catch { return null; }
    }
    window.addEventListener("pointerdown", unlockUiAudio, { passive: true });
    window.addEventListener("keydown", unlockUiAudio, { passive: true });

    function tuneLowLatencyTrack(track) {
      if (!track) return;
      const isAudio = track.kind === LivekitClient.Track.Kind.Audio;
      try { track.setPlayoutDelay?.(isAudio ? 0.04 : 0); } catch {}
      try {
        const r = track.receiver;
        if (r) {
          if ("playoutDelayHint" in r) r.playoutDelayHint = isAudio ? 0.04 : 0;
          if ("jitterBufferTarget" in r && !isAudio) r.jitterBufferTarget = 0;
        }
      } catch {}
    }
    function enforceRealtimeMediaSync() {
      if (!lkRoom || lkRoom.state !== "connected") return;
      for (const p of lkRoom.remoteParticipants.values()) {
        for (const pub of p.trackPublications.values()) {
          if (pub.isSubscribed && pub.track) tuneLowLatencyTrack(pub.track);
        }
      }
      if (!speakerMuted) audioContainer.querySelectorAll("audio").forEach((a) => { if (a.paused) a.play().catch(() => {}); });
      syncSelectiveSubscriptions();
    }

    async function requestWakeLock() {
      if (!keepAwakeEnabled || !hasJoinedRoom || isLeavingCall || !("wakeLock" in navigator)) return;
      try {
        if (wakeLockSentinel && !wakeLockSentinel.released) return;
        wakeLockSentinel = await navigator.wakeLock.request("screen");
        wakeLockSentinel.addEventListener("release", () => { wakeLockSentinel = null; updateControlButtons(); });
        updateControlButtons();
      } catch {}
    }
    async function releaseWakeLock() {
      if (wakeLockSentinel) { try { await wakeLockSentinel.release(); } catch {} wakeLockSentinel = null; }
    }
    wakeLockBtn.onclick = async () => {
      keepAwakeEnabled = !keepAwakeEnabled;
      try { localStorage.setItem("vc_keep_awake", keepAwakeEnabled ? "1" : "0"); } catch {}
      if (keepAwakeEnabled) {
        await requestWakeLock();
        showNoticeBanner("wakeLock" in navigator ? "🔆 Screen standby kept ON (even with camera off)." : "⚠️ Screen Wake Lock not supported in this browser.", "wakeLock" in navigator ? "approved" : "denied", 3000);
      } else {
        await releaseWakeLock();
        showNoticeBanner("🌙 Screen Wake Lock off (device can sleep normally).", "", 2500);
      }
      updateControlButtons();
      controlsDock.classList.remove("more-open");
    };
    function runBackgroundKeepaliveTick() {
      if (!hasJoinedRoom || isLeavingCall) return;
      if (ws?.readyState === WebSocket.OPEN) {
        try { ws.send(JSON.stringify({ type: "ping" })); } catch {}
      } else if (!ws || ws.readyState === WebSocket.CLOSED) {
        clearTimeout(wsReconnectTimer);
        connectToRoomSocket(true);
      }
      if (bgKeepaliveCtx?.state === "suspended") bgKeepaliveCtx.resume().catch(() => {});
      if (bgKeepaliveAudio?.paused) bgKeepaliveAudio.play().catch(() => {});
      if (isPipActive && pipVideo?.srcObject && pipVideo.paused) pipVideo.play().catch(() => {});
      if (!speakerMuted) audioContainer.querySelectorAll("audio").forEach((a) => { if (a.paused) a.play().catch(() => {}); });
      if (micEnabled && lkRoom?.state === "connected") {
        const lp = lkRoom.localParticipant.getTrackPublication(LivekitClient.Track.Source.Microphone);
        const rawEnded = rawMicStream?.getAudioTracks()[0]?.readyState === "ended";
        if (!lp?.track || lp.track.mediaStreamTrack?.readyState === "ended" || rawEnded) enableMicrophone();
      }
    }
    function startBackgroundKeepalive() {
      unlockUiAudio();
      if (!bgKeepaliveAudio) {
        try {
          const AudioCtx = window.AudioContext || window.webkitAudioContext;
          bgKeepaliveCtx = new AudioCtx({ latencyHint: "interactive" });
          if (bgKeepaliveCtx.state === "suspended") bgKeepaliveCtx.resume().catch(() => {});
          const dest = bgKeepaliveCtx.createMediaStreamDestination();
          const silentBuf = bgKeepaliveCtx.createBuffer(1, bgKeepaliveCtx.sampleRate, bgKeepaliveCtx.sampleRate);
          const src = bgKeepaliveCtx.createBufferSource();
          src.buffer = silentBuf; src.loop = true;
          const osc = bgKeepaliveCtx.createOscillator(), gain = bgKeepaliveCtx.createGain();
          gain.gain.value = 0.0001;
          osc.connect(gain); gain.connect(dest); src.connect(dest);
          osc.start(); src.start();
          bgKeepaliveStream = dest.stream;
          bgKeepaliveAudio = document.createElement("audio");
          bgKeepaliveAudio.playsInline = true;
          bgKeepaliveAudio.srcObject = bgKeepaliveStream;
          bgKeepaliveAudio.play().catch(() => {});
        } catch {}
      }
      if (!keepaliveWorker) {
        try {
          const code = `let t=null; self.onmessage=(e)=>{ if(e.data==="start"){clearInterval(t);t=setInterval(()=>self.postMessage(0),5000);} else if(e.data==="stop"){clearInterval(t);t=null;} };`;
          keepaliveWorkerUrl = URL.createObjectURL(new Blob([code], { type: "application/javascript" }));
          keepaliveWorker = new Worker(keepaliveWorkerUrl);
          keepaliveWorker.onmessage = runBackgroundKeepaliveTick;
          keepaliveWorker.postMessage("start");
        } catch {}
      }
      updateMediaSession();
    }
    function stopBackgroundKeepalive() {
      if (keepaliveWorker) { keepaliveWorker.postMessage("stop"); keepaliveWorker.terminate(); keepaliveWorker = null; }
      if (keepaliveWorkerUrl) { URL.revokeObjectURL(keepaliveWorkerUrl); keepaliveWorkerUrl = null; }
      if (bgKeepaliveAudio) { try { bgKeepaliveAudio.pause(); bgKeepaliveAudio.srcObject = null; } catch {} bgKeepaliveAudio = null; }
      bgKeepaliveStream = null;
      if (bgKeepaliveCtx) { bgKeepaliveCtx.close().catch(() => {}); bgKeepaliveCtx = null; }
      if ("mediaSession" in navigator) { try { navigator.mediaSession.playbackState = "none"; } catch {} }
    }
    function updateMediaSession() {
      if (!("mediaSession" in navigator)) return;
      try {
        navigator.mediaSession.metadata = new MediaMetadata({
          title: `${currentMeetingTitle || "Video Meeting"}${numRoomsInMeeting > 1 ? ` (${getSubRoomLabel(currentSubRoom)})` : ""}`,
          artist: `${Math.max(Object.keys(peerNames).length + 1, totalMeetingMembers)} participant(s) • ${micEnabled ? "Mic On" : "Speaker Only"}`,
          album: "LiveKit Conference"
        });
        navigator.mediaSession.playbackState = hasJoinedRoom ? "playing" : "none";
        navigator.mediaSession.setActionHandler("play", () => {
          if (bgKeepaliveCtx?.state === "suspended") bgKeepaliveCtx.resume().catch(() => {});
          bgKeepaliveAudio?.play?.().catch(() => {});
          if (!speakerMuted) audioContainer.querySelectorAll("audio").forEach(a => a.play().catch(() => {}));
          if (pipVideo?.srcObject && pipVideo.paused) pipVideo.play().catch(() => {});
        });
        navigator.mediaSession.setActionHandler("pause", () => {});
        try { navigator.mediaSession.setActionHandler("togglemicrophone", () => { if (micEnabled) useSpeakerOnly(); else enableMicrophone(); }); } catch {}
        try { navigator.mediaSession.setActionHandler("enterpictureinpicture", () => { if (hasJoinedRoom && !isPipActive) enterFloatingPip(); }); } catch {}
      } catch {}
    }

    function drawPipFrame() {
      if (!pipCanvas) return;
      const ctx = pipCanvas.getContext("2d"), w = pipCanvas.width, h = pipCanvas.height;
      ctx.fillStyle = "#202124"; ctx.fillRect(0, 0, w, h);

      let drewMedia = false, statusLabel = `${currentMeetingTitle || "Meeting"} • ${Math.max(Object.keys(peerNames).length + 1, totalMeetingMembers)}/${maxUsersInRoom}`;
      if (!screenStage.classList.contains("hidden") && !screenStageVideo.classList.contains("hidden") && screenStageVideo.videoWidth > 0) {
        drawContained(ctx, screenStageVideo, 0, 0, w, h);
        drewMedia = true; statusLabel = screenStageLabel.textContent || "Screen Share";
      } else if (isSharingScreen && localScreenMirrorVideo?.videoWidth > 0) {
        drawContained(ctx, localScreenMirrorVideo, 0, 0, w, h);
        drewMedia = true; statusLabel = "Sharing your screen";
      } else if (wbOpen && !whiteboardStage.classList.contains("hidden")) {
        drawContained(ctx, wbCanvas, 0, 0, w, h); drewMedia = true; statusLabel = "Whiteboard";
      } else {
        const candidateIds = [];
        if (pinnedTileId) candidateIds.push(pinnedTileId);
        if (lastActiveSpeakerTileId && !candidateIds.includes(lastActiveSpeakerTileId)) candidateIds.push(lastActiveSpeakerTileId);
        for (const id of currentVisibleTileIds) { if (id !== "local" && !candidateIds.includes(id)) candidateIds.push(id); }
        if (!candidateIds.includes("local")) candidateIds.push("local");

        for (const tid of candidateIds) {
          const tile = document.getElementById(`tile-${tid}`);
          const vid = tile?.querySelector("video"), ph = tile?.querySelector(".placeholder");
          if (vid && ph && ph.classList.contains("hidden") && vid.videoWidth > 0) {
            drawContained(ctx, vid, 0, 0, w, h); drewMedia = true;
            statusLabel = tile.querySelector(".label")?.textContent || statusLabel;
            break;
          }
        }
        if (!drewMedia) {
          const spId = (lastActiveSpeakerTileId && (lastActiveSpeakerTileId === "local" || peerNames[lastActiveSpeakerTileId])) ? lastActiveSpeakerTileId : (tileOrder.find(id => id !== "local") || "local");
          const spName = spId === "local" ? `${getDisplayName()} (You)` : (peerNames[spId] || "Waiting in call");
          const isSpeaking = Boolean(document.getElementById(`tile-${spId}`)?.classList.contains("speaking"));
          ctx.beginPath(); ctx.arc(w / 2, h / 2 - 18, 52, 0, Math.PI * 2);
          ctx.fillStyle = isSpeaking ? "#1a73e8" : "#5f6368"; ctx.fill();
          if (isSpeaking) { ctx.lineWidth = 5; ctx.strokeStyle = "#8ab4f8"; ctx.stroke(); }
          ctx.fillStyle = "#fff"; ctx.font = "bold 30px system-ui, sans-serif"; ctx.textAlign = "center"; ctx.textBaseline = "middle";
          ctx.fillText(spName.trim().slice(0, 2).toUpperCase(), w / 2, h / 2 - 18);
          ctx.fillStyle = "#e8eaed"; ctx.font = "600 20px system-ui, sans-serif";
          ctx.fillText(isSpeaking ? `🎤 ${spName}` : spName, w / 2, h / 2 + 56);
        }
      }
      ctx.fillStyle = "rgba(0, 0, 0, 0.72)"; ctx.fillRect(10, h - 38, Math.min(w - 20, 420), 28);
      ctx.fillStyle = "#fff"; ctx.font = "600 15px system-ui, sans-serif"; ctx.textAlign = "left"; ctx.textBaseline = "middle";
      const timerTxt = !timerPill.classList.contains("hidden") ? `  ${timerPill.textContent}` : "";
      ctx.fillText(`${statusLabel}${timerTxt}`.slice(0, 46), 18, h - 24);
    }
    function ensurePipStreamStarted() {
      if (!pipCanvas) { pipCanvas = document.createElement("canvas"); pipCanvas.width = 640; pipCanvas.height = 360; }
      drawPipFrame();
      if (!pipStream) {
        pipStream = new MediaStream(pipCanvas.captureStream(15).getVideoTracks());
        pipVideo.muted = true; pipVideo.srcObject = pipStream; pipVideo.autoPictureInPicture = true;
      }
      if (!pipWorker && !pipDrawTimer) {
        try {
          const code = `let t=null,ms=900; function run(){clearInterval(t);t=setInterval(()=>self.postMessage(0),ms);} self.onmessage=(e)=>{ if(e.data==="fast"){ms=120;run();} else if(e.data==="idle"){ms=900;run();} else if(e.data==="stop"){clearInterval(t);t=null;} };`;
          pipWorkerUrl = URL.createObjectURL(new Blob([code], { type: "application/javascript" }));
          pipWorker = new Worker(pipWorkerUrl); pipWorker.onmessage = drawPipFrame;
          pipWorker.postMessage(isPipActive ? "fast" : "idle");
        } catch { pipDrawTimer = setInterval(drawPipFrame, 150); }
      }
      pipVideo.play().catch(() => {});
    }
    function stopPipStream() {
      if (pipWorker) { pipWorker.postMessage("stop"); pipWorker.terminate(); pipWorker = null; }
      if (pipWorkerUrl) { URL.revokeObjectURL(pipWorkerUrl); pipWorkerUrl = null; }
      if (pipDrawTimer) { clearInterval(pipDrawTimer); pipDrawTimer = null; }
      if (pipStream) { pipStream.getTracks().forEach(t => t.stop()); pipStream = null; }
      pipVideo.srcObject = null; isPipActive = false;
    }
    async function enterFloatingPip() {
      if (!hasJoinedRoom) return;
      startBackgroundKeepalive(); ensurePipStreamStarted();
      if (pipVideo.paused) { try { await pipVideo.play(); } catch {} }
      try {
        if (document.pictureInPictureElement === pipVideo) return;
        if (document.pictureInPictureEnabled && typeof pipVideo.requestPictureInPicture === "function") {
          await pipVideo.requestPictureInPicture();
          showNoticeBanner("🪟 Floating Screen ON — you stay connected & can keep speaking while switching apps.", "approved", 4000);
        } else if (typeof pipVideo.webkitSetPresentationMode === "function") {
          pipVideo.webkitSetPresentationMode("picture-in-picture"); isPipActive = true; updateControlButtons();
        } else {
          showNoticeBanner("⚠️ Floating window is not supported by this browser (background audio still works).", "denied", 4500);
        }
      } catch {
        showNoticeBanner("⚠️ Tap 'Float Screen' before pressing Home (check Android Picture-in-Picture permission for Chrome).", "denied", 4500);
      }
    }
    async function exitFloatingPip() {
      try {
        if (document.pictureInPictureElement === pipVideo && document.exitPictureInPicture) await document.exitPictureInPicture();
        else if (typeof pipVideo.webkitSetPresentationMode === "function" && pipVideo.webkitPresentationMode === "picture-in-picture") pipVideo.webkitSetPresentationMode("inline");
      } catch {}
      isPipActive = false; updateControlButtons();
    }
    pipVideo.addEventListener("enterpictureinpicture", () => { isPipActive = true; pipWorker?.postMessage("fast"); updateControlButtons(); });
    pipVideo.addEventListener("leavepictureinpicture", () => { isPipActive = false; pipWorker?.postMessage("idle"); updateControlButtons(); });
    pipBtn.onclick = async () => { controlsDock.classList.remove("more-open"); if (isPipActive) await exitFloatingPip(); else await enterFloatingPip(); };

    async function restartMicrophoneIfOsMuted() {
      if (!hasJoinedRoom || isLeavingCall || !wantMicOnJoin || !lkRoom || lkRoom.state !== "connected") return;
      const lp = lkRoom.localParticipant.getTrackPublication(LivekitClient.Track.Source.Microphone);
      const track = lp?.track?.mediaStreamTrack, rawTrack = rawMicStream?.getAudioTracks()[0];
      if (!track || track.readyState === "ended" || track.muted || !rawTrack || rawTrack.readyState === "ended" || rawTrack.muted) {
        if (lp?.track) { try { await lkRoom.localParticipant.unpublishTrack(lp.track, true); } catch {} }
        stopVoiceFxPipeline(); stopRawMicStream();
        await enableMicrophone();
      }
    }
    document.addEventListener("visibilitychange", () => {
      if (document.visibilityState === "visible") {
        if (hasJoinedRoom && keepAwakeEnabled) requestWakeLock();
        runBackgroundKeepaliveTick(); enforceRealtimeMediaSync();
        setTimeout(restartMicrophoneIfOsMuted, 600);
      } else if (hasJoinedRoom) { updateMediaSession(); runBackgroundKeepaliveTick(); }
    });
    function formatDurationLabel(mins) {
      const m = Number(mins || 0);
      if (!m || m <= 0) return "Unlimited";
      if (m >= 60 && m % 60 === 0) return `${m / 60} hr`;
      if (m > 60) return `${Math.floor(m / 60)}h ${m % 60}m`;
      return `${m} min`;
    }
    function syncMeetingCountdown(endsAtIso, serverNowIso) {
      if (serverNowIso) { const sMs = Date.parse(serverNowIso); if (!isNaN(sMs)) serverTimeOffsetMs = sMs - Date.now(); }
      if (!endsAtIso) {
        meetingEndsAtMs = null; clearInterval(countdownTimer); countdownTimer = null;
        timerPill.classList.add("hidden"); screenFsTimer.classList.add("hidden"); extendTimeBtn.classList.add("hidden"); return;
      }
      const parsed = Date.parse(endsAtIso); if (isNaN(parsed)) return;
      meetingEndsAtMs = parsed; updateCountdownDisplay();
      if (!countdownTimer) countdownTimer = setInterval(updateCountdownDisplay, 500);
    }
    function updateCountdownDisplay() {
      if (!meetingEndsAtMs) { timerPill.classList.add("hidden"); screenFsTimer.classList.add("hidden"); extendTimeBtn.classList.add("hidden"); return; }
      const remSec = Math.max(0, Math.ceil((meetingEndsAtMs - (Date.now() + serverTimeOffsetMs)) / 1000));
      const hrs = Math.floor(remSec / 3600), mins = Math.floor((remSec % 3600) / 60), secs = remSec % 60;
      const pad = (n) => String(n).padStart(2, "0");
      const text = hrs > 0 ? `⏱️ ${hrs}:${pad(mins)}:${pad(secs)}` : `⏱️ ${pad(mins)}:${pad(secs)}`;
      for (const el of [timerPill, screenFsTimer]) {
        el.textContent = text; el.classList.remove("hidden", "warning", "danger");
        if (remSec <= 60) el.classList.add("danger"); else if (remSec <= 300) el.classList.add("warning");
      }
      extendTimeBtn.classList.toggle("hidden", !(isHost && currentHostId === clientId));
    }
    extendTimeBtn.onclick = () => { if (isHost && currentHostId === clientId) sendSignal({ type: "extend_meeting", minutes: 15 }); };

    function showTimeWarningBanner(minutesLeft) {
      document.getElementById("time-warning-banner")?.remove();
      const strictHost = Boolean(isHost && currentHostId === clientId);
      const html = `<span class="banner-text">⏳ <b>${minutesLeft} minute${minutesLeft > 1 ? "s" : ""} remaining</b> in this meeting.</span>${strictHost ? `<div class="row" style="flex-shrink:0;"><button class="active extend-banner-btn" style="padding:0.35rem 0.7rem;">+15 min</button></div>` : ""}`;
      const card = document.createElement("div"); card.id = "time-warning-banner"; card.className = "banner-card waiting-req"; card.innerHTML = html;
      if (strictHost) card.querySelector(".extend-banner-btn").onclick = () => { sendSignal({ type: "extend_meeting", minutes: 15 }); card.remove(); screenWarningPopup.classList.add("hidden"); };
      bannerContainer.appendChild(card); setTimeout(() => card.remove(), 12000);
      if (!screenStage.classList.contains("hidden")) {
        screenWarningPopup.innerHTML = `${html}<button class="secondary close-sw-btn" type="button" style="padding:0.25rem 0.5rem;font-size:0.75rem;">✕</button>`;
        if (strictHost) screenWarningPopup.querySelector(".extend-banner-btn").onclick = () => { sendSignal({ type: "extend_meeting", minutes: 15 }); card.remove(); screenWarningPopup.classList.add("hidden"); };
        screenWarningPopup.querySelector(".close-sw-btn").onclick = () => screenWarningPopup.classList.add("hidden");
        screenWarningPopup.classList.remove("hidden"); clearTimeout(screenWarningTimer);
        screenWarningTimer = setTimeout(() => screenWarningPopup.classList.add("hidden"), 12000);
      }
    }

    function downloadCanvasPng(canvas, filename, copyToClipboard = false) {
      canvas.toBlob((blob) => {
        if (!blob) { showNoticeBanner("⚠️ Could not generate PNG snapshot.", "denied", 3000); return; }
        const url = URL.createObjectURL(blob), a = document.createElement("a");
        a.href = url; a.download = filename; document.body.appendChild(a); a.click(); a.remove();
        setTimeout(() => URL.revokeObjectURL(url), 5000);
        if (copyToClipboard && navigator.clipboard?.write && typeof ClipboardItem !== "undefined") {
          navigator.clipboard.write([new ClipboardItem({ "image/png": blob })])
            .then(() => showNoticeBanner("📸 Snapshot saved & copied to clipboard!", "approved", 3000))
            .catch(() => showNoticeBanner("📸 Snapshot saved to Downloads!", "approved", 3000));
        } else showNoticeBanner("📸 Snapshot saved to Downloads!", "approved", 2800);
      }, "image/png");
    }
    function takeTileScreenshot(tileId, personName) {
      const tile = document.getElementById(`tile-${tileId}`); if (!tile) return;
      const vid = tile.querySelector("video"), ph = tile.querySelector(".placeholder");
      if (!vid || (ph && !ph.classList.contains("hidden")) || vid.readyState < 2 || vid.videoWidth === 0) {
        showNoticeBanner(`⚠️ Cannot take screenshot — ${personName}'s camera is off.`, "denied", 3000); return;
      }
      const canvas = document.createElement("canvas"); canvas.width = vid.videoWidth; canvas.height = vid.videoHeight;
      canvas.getContext("2d").drawImage(vid, 0, 0, canvas.width, canvas.height);
      tile.style.filter = "brightness(1.85)"; setTimeout(() => { tile.style.filter = ""; }, 160);
      const safeName = personName.replace(/[^a-z0-9_-]+/gi, "-").replace(/^-|-$/g, "") || "camera";
      downloadCanvasPng(canvas, `camera-${safeName}-${new Date().toISOString().replace(/[:.]/g, "-").slice(0, 19)}.png`, true);
    }
    function drawRoundedRectPath(ctx, x, y, w, h, r) {
      const rad = Math.min(r, w / 2, h / 2);
      ctx.beginPath(); ctx.moveTo(x + rad, y); ctx.arcTo(x + w, y, x + w, y + h, rad); ctx.arcTo(x + w, y + h, x, y + h, rad); ctx.arcTo(x, y + h, x, y, rad); ctx.arcTo(x, y, x + w, y, rad); ctx.closePath();
    }
    function drawCovered(ctx, sourceEl, dx, dy, dw, dh) {
      const vw = sourceEl.videoWidth || sourceEl.naturalWidth || sourceEl.width;
      const vh = sourceEl.videoHeight || sourceEl.naturalHeight || sourceEl.height;
      if (!vw || !vh || dw <= 0 || dh <= 0) return;
      const scale = Math.max(dw / vw, dh / vh), w = vw * scale, h = vh * scale;
      ctx.drawImage(sourceEl, dx + (dw - w) / 2, dy + (dh - h) / 2, w, h);
    }
    function renderStageToCanvas() {
      const stageEl = document.getElementById("stage"); if (!stageEl) return null;
      const stageRect = stageEl.getBoundingClientRect();
      const w = Math.max(640, Math.round(stageRect.width || 1280)), h = Math.max(360, Math.round(stageRect.height || 720));
      const scale = Math.min(2, Math.max(1, window.devicePixelRatio || 1));
      const canvas = document.createElement("canvas"); canvas.width = Math.round(w * scale); canvas.height = Math.round(h * scale);
      const ctx = canvas.getContext("2d"); ctx.scale(scale, scale);
      const cs = getComputedStyle(document.documentElement);
      ctx.fillStyle = cs.getPropertyValue("--bg-page").trim() || "#202124"; ctx.fillRect(0, 0, w, h);
      const rel = (el) => { const r = el.getBoundingClientRect(); return { x: r.left - stageRect.left, y: r.top - stageRect.top, w: r.width, h: r.height }; };

      if (!screenStage.classList.contains("hidden")) {
        const sr = rel(screenStage);
        if (sr.w > 0 && sr.h > 0) {
          ctx.fillStyle = "#17181b"; ctx.fillRect(sr.x, sr.y, sr.w, sr.h);
          ctx.fillStyle = "#8ab4f8"; ctx.font = "600 13px system-ui, sans-serif"; ctx.textAlign = "left"; ctx.textBaseline = "top";
          ctx.fillText(screenStageLabel.textContent || "Screen Share", sr.x + 12, sr.y + 8);
          const vid = !screenStageVideo.classList.contains("hidden") ? screenStageVideo : localScreenMirrorVideo;
          if (vid && vid.readyState >= 2 && vid.videoWidth > 0) {
            const vr = !screenStageVideo.classList.contains("hidden") ? rel(screenStageVideo) : { x: sr.x + 10, y: sr.y + 30, w: sr.w - 20, h: sr.h - 38 };
            drawContained(ctx, vid, vr.x, vr.y, Math.max(10, vr.w), Math.max(10, vr.h));
          }
        }
      }
      if (wbOpen && !whiteboardStage.classList.contains("hidden")) {
        const wr = rel(wbCanvas);
        if (wr.w > 0 && wr.h > 0) { ctx.fillStyle = "#ffffff"; ctx.fillRect(wr.x, wr.y, wr.w, wr.h); ctx.drawImage(wbCanvas, wr.x, wr.y, wr.w, wr.h); }
      }
      for (const tile of Array.from(videoGrid.querySelectorAll(".video-tile"))) {
        const r = rel(tile); if (r.w <= 4 || r.h <= 4 || r.y + r.h < 0 || r.y > h) continue;
        const isSpeaking = tile.classList.contains("speaking");
        ctx.save(); drawRoundedRectPath(ctx, r.x, r.y, r.w, r.h, 12); ctx.clip();
        ctx.fillStyle = cs.getPropertyValue("--bg-surface").trim() || "#3c4043"; ctx.fillRect(r.x, r.y, r.w, r.h);
        const vid = tile.querySelector("video"), ph = tile.querySelector(".placeholder");
        if (vid && ph && ph.classList.contains("hidden") && vid.readyState >= 2 && vid.videoWidth > 0) {
          drawCovered(ctx, vid, r.x, r.y, r.w, r.h);
        } else {
          const avImg = ph?.querySelector(".avatar-circle img"), avText = ph?.querySelector(".avatar-circle")?.textContent?.trim() || "U", phText = ph?.querySelector(".ph-text")?.textContent?.trim() || "Camera Off";
          if (avImg && avImg.complete && avImg.naturalWidth > 0) {
            const sq = Math.min(r.w * 0.92, r.h * 0.88);
            drawCovered(ctx, avImg, r.x + (r.w - sq) / 2, r.y + (r.h - sq) / 2, sq, sq);
          } else {
            const rad = Math.min(34, Math.max(16, Math.min(r.w, r.h) * 0.2)), cx = r.x + r.w / 2, cy = r.y + r.h / 2 - 10;
            ctx.save(); ctx.beginPath(); ctx.arc(cx, cy, rad, 0, Math.PI * 2); ctx.clip();
            ctx.fillStyle = isSpeaking ? "#1a73e8" : "#5f6368"; ctx.fillRect(cx - rad, cy - rad, rad * 2, rad * 2);
            ctx.fillStyle = "#ffffff"; ctx.font = `700 ${Math.round(rad * 0.72)}px system-ui, sans-serif`; ctx.textAlign = "center"; ctx.textBaseline = "middle";
            ctx.fillText(avText.slice(0, 2).toUpperCase(), cx, cy); ctx.restore();
            ctx.beginPath(); ctx.arc(cx, cy, rad, 0, Math.PI * 2); ctx.lineWidth = 2; ctx.strokeStyle = isSpeaking ? "#8ab4f8" : "rgba(255,255,255,0.2)"; ctx.stroke();
            ctx.fillStyle = cs.getPropertyValue("--text-muted").trim() || "#9aa0a6"; ctx.font = "500 12px system-ui, sans-serif"; ctx.textAlign = "center"; ctx.textBaseline = "top";
            ctx.fillText(phText, cx, cy + rad + 6);
          }
        }
        const labelText = tile.querySelector(".label")?.textContent?.trim() || "";
        if (labelText) {
          ctx.font = "500 12px system-ui, sans-serif"; const tw = Math.min(r.w - 24, ctx.measureText(labelText).width + 16);
          ctx.fillStyle = "rgba(0, 0, 0, 0.45)"; drawRoundedRectPath(ctx, r.x + 10, r.y + r.h - 28, tw, 21, 6); ctx.fill();
          ctx.fillStyle = "#ffffff"; ctx.textAlign = "left"; ctx.textBaseline = "middle";
          ctx.fillText(labelText, r.x + 18, r.y + r.h - 17.5, Math.max(20, tw - 16));
        }
        ctx.restore();
        drawRoundedRectPath(ctx, r.x, r.y, r.w, r.h, 12); ctx.lineWidth = isSpeaking ? 3 : 1; ctx.strokeStyle = isSpeaking ? "#8ab4f8" : "transparent"; ctx.stroke();
      }
      return canvas;
    }
    function takeStageScreenshot() {
      try {
        const canvas = renderStageToCanvas(); if (!canvas) { showNoticeBanner("⚠️ Could not capture snapshot.", "denied", 3000); return; }
        downloadCanvasPng(canvas, `meeting-snapshot-${currentRoomId || "meeting"}-${new Date().toISOString().replace(/[:.]/g, "-").slice(0, 19)}.png`, true);
      } catch (err) { showNoticeBanner(`⚠️ Snapshot failed: ${err?.message || err}`, "denied", 3500); }
    }
    snapshotBtn.onclick = () => { controlsDock.classList.remove("more-open"); takeStageScreenshot(); };

    function canDrawOnWhiteboard() {
      if (sessionFormat === "webinar" && myWebinarRole === "attendee") return false;
      return !wbLocked || isHost;
    }
    function updateWhiteboardUI() {
      whiteboardStage.classList.toggle("hidden", !wbOpen);
      wbToggleBtn.classList.toggle("meet-blue", wbOpen);
      wbToggleBtn.title = wbOpen ? "Close Whiteboard" : "Open Whiteboard";
      if (wbMenuBtn) { wbMenuBtn.classList.toggle("active", wbOpen); wbMenuBtn.textContent = wbOpen ? "🎨 Close Board" : "🎨 Whiteboard"; }
      const writable = canDrawOnWhiteboard();
      wbCanvas.style.pointerEvents = writable ? "auto" : "none"; wbCanvas.style.cursor = writable ? "crosshair" : "not-allowed";
      wbLockedPill.classList.toggle("hidden", !((wbLocked && !isHost) || (sessionFormat === "webinar" && myWebinarRole === "attendee")));
      wbClearBtn.disabled = !writable; wbUndoBtn.disabled = !writable;
      wbLockBtn.classList.toggle("hidden", !isHost);
      if (isHost) { wbLockBtn.textContent = wbLocked ? "🔒 Host Only Draws" : "🔓 Everyone Draws"; wbLockBtn.classList.toggle("warning", wbLocked); wbLockBtn.classList.toggle("secondary", !wbLocked); }
      requestAnimationFrame(() => updateGridCols(lastVisibleTileCount));
    }
    function drawSingleStroke(ctx, stroke) {
      const w = wbCanvas.width, h = wbCanvas.height; ctx.save(); ctx.lineCap = "round"; ctx.lineJoin = "round";
      const tool = stroke.tool || "pen", baseSize = Number(stroke.size || 6);
      if (tool === "eraser") { ctx.strokeStyle = "#ffffff"; ctx.lineWidth = baseSize * 4; }
      else if (tool === "highlighter") { ctx.strokeStyle = stroke.color || "#111827"; ctx.globalAlpha = 0.35; ctx.lineWidth = baseSize * 3.5; }
      else { ctx.strokeStyle = stroke.color || "#111827"; ctx.fillStyle = stroke.color || "#111827"; ctx.lineWidth = baseSize; }
      if (tool === "pen" || tool === "highlighter" || tool === "eraser") {
        const pts = stroke.points || [];
        if (pts.length === 1) { ctx.beginPath(); ctx.arc(pts[0][0] * w, pts[0][1] * h, ctx.lineWidth / 2, 0, Math.PI * 2); ctx.fillStyle = tool === "eraser" ? "#ffffff" : ctx.strokeStyle; ctx.fill(); }
        else if (pts.length > 1) { ctx.beginPath(); ctx.moveTo(pts[0][0] * w, pts[0][1] * h); for (let i = 1; i < pts.length; i++) ctx.lineTo(pts[i][0] * w, pts[i][1] * h); ctx.stroke(); }
      } else if (tool === "line") { ctx.beginPath(); ctx.moveTo(stroke.x1 * w, stroke.y1 * h); ctx.lineTo(stroke.x2 * w, stroke.y2 * h); ctx.stroke(); }
      else if (tool === "rect") { ctx.strokeRect(Math.min(stroke.x1, stroke.x2) * w, Math.min(stroke.y1, stroke.y2) * h, Math.abs(stroke.x2 - stroke.x1) * w, Math.abs(stroke.y2 - stroke.y1) * h); }
      else if (tool === "circle") { ctx.beginPath(); ctx.ellipse(((stroke.x1 + stroke.x2) / 2) * w, ((stroke.y1 + stroke.y2) / 2) * h, Math.max(1, Math.abs(stroke.x2 - stroke.x1) * w / 2), Math.max(1, Math.abs(stroke.y2 - stroke.y1) * h / 2), 0, 0, Math.PI * 2); ctx.stroke(); }
      else if (tool === "text" && stroke.text) { ctx.font = `600 ${Math.max(20, baseSize * 5)}px system-ui, sans-serif`; ctx.textBaseline = "top"; ctx.fillText(stroke.text, stroke.x * w, stroke.y * h); }
      ctx.restore();
    }
    function redrawWhiteboard() { wbCtx.fillStyle = "#ffffff"; wbCtx.fillRect(0, 0, wbCanvas.width, wbCanvas.height); for (const s of wbHistory) drawSingleStroke(wbCtx, s); }
    function getNormalizedPoint(e) { const r = wbCanvas.getBoundingClientRect(); return [Math.max(0, Math.min(1, (e.clientX - r.left) / r.width)), Math.max(0, Math.min(1, (e.clientY - r.top) / r.height))]; }
    document.querySelectorAll(".wb-tool").forEach(btn => { btn.onclick = () => { wbTool = btn.dataset.tool; document.querySelectorAll(".wb-tool").forEach(b => b.classList.remove("wb-tool-active")); btn.classList.add("wb-tool-active"); }; });
    document.querySelectorAll(".wb-swatch").forEach(btn => { btn.onclick = () => { wbColor = btn.dataset.color; document.querySelectorAll(".wb-swatch").forEach(b => b.classList.remove("active-swatch")); btn.classList.add("active-swatch"); if (wbTool === "eraser") document.querySelector('.wb-tool[data-tool="pen"]')?.click(); }; });
    wbCanvas.addEventListener("pointerdown", (e) => {
      if (!canDrawOnWhiteboard()) return; e.preventDefault();
      const [nx, ny] = getNormalizedPoint(e), size = Number(wbSizeSelect.value || 6);
      if (wbTool === "text") {
        const text = prompt("Enter text for whiteboard:");
        if (text && text.trim()) { const stroke = { id: `${clientId}-${Date.now()}-${Math.random().toString(36).slice(2, 6)}`, sender: clientId, tool: "text", color: wbColor, size, x: nx, y: ny, text: text.trim().slice(0, 200) }; wbHistory.push(stroke); redrawWhiteboard(); sendSignal({ type: "wb_commit", stroke }); }
        return;
      }
      wbCanvas.setPointerCapture?.(e.pointerId); wbIsDrawing = true; wbLastPoint = [nx, ny];
      const strokeId = `${clientId}-${Date.now()}-${Math.random().toString(36).slice(2, 6)}`;
      if (wbTool === "pen" || wbTool === "highlighter" || wbTool === "eraser") { wbCurrentStroke = { id: strokeId, sender: clientId, tool: wbTool, color: wbColor, size, points: [[nx, ny]] }; drawSingleStroke(wbCtx, wbCurrentStroke); }
      else { wbCurrentStroke = { id: strokeId, sender: clientId, tool: wbTool, color: wbColor, size, x1: nx, y1: ny, x2: nx, y2: ny }; }
    });
    wbCanvas.addEventListener("pointermove", (e) => {
      if (!wbIsDrawing || !wbCurrentStroke) return; e.preventDefault();
      const [nx, ny] = getNormalizedPoint(e);
      if (wbCurrentStroke.points) {
        const prev = wbLastPoint; wbCurrentStroke.points.push([nx, ny]);
        drawSingleStroke(wbCtx, { tool: wbCurrentStroke.tool, color: wbCurrentStroke.color, size: wbCurrentStroke.size, points: [prev, [nx, ny]] });
        wbLastPoint = [nx, ny];
        const now = Date.now();
        if (now - wbLastLiveSentAt > 35) { wbLastLiveSentAt = now; sendSignal({ type: "wb_live", tool: wbCurrentStroke.tool, color: wbCurrentStroke.color, size: wbCurrentStroke.size, x1: prev[0], y1: prev[1], x2: nx, y2: ny }); }
      } else { wbCurrentStroke.x2 = nx; wbCurrentStroke.y2 = ny; wbPreviewCtx.clearRect(0, 0, wbPreviewCanvas.width, wbPreviewCanvas.height); drawSingleStroke(wbPreviewCtx, wbCurrentStroke); }
    });
    function finishWhiteboardStroke() {
      if (!wbIsDrawing || !wbCurrentStroke) return;
      wbIsDrawing = false; wbPreviewCtx.clearRect(0, 0, wbPreviewCanvas.width, wbPreviewCanvas.height);
      wbHistory.push(wbCurrentStroke); redrawWhiteboard(); sendSignal({ type: "wb_commit", stroke: wbCurrentStroke });
      wbCurrentStroke = null; wbLastPoint = null;
    }
    wbCanvas.addEventListener("pointerup", finishWhiteboardStroke); wbCanvas.addEventListener("pointercancel", finishWhiteboardStroke);
    wbUndoBtn.onclick = () => { if (!canDrawOnWhiteboard()) return; for (let i = wbHistory.length - 1; i >= 0; i--) { if (wbHistory[i].sender === clientId || isHost) { const [rm] = wbHistory.splice(i, 1); redrawWhiteboard(); sendSignal({ type: "wb_undo", stroke_id: rm.id }); break; } } };
    wbClearBtn.onclick = () => { if (!canDrawOnWhiteboard()) return; wbHistory = []; redrawWhiteboard(); sendSignal({ type: "wb_clear" }); };
    wbSaveBtn.onclick = () => { const a = document.createElement("a"); a.href = wbCanvas.toDataURL("image/png"); a.download = `whiteboard-${currentRoomId || "meeting"}.png`; a.click(); };
    wbLockBtn.onclick = () => { if (isHost) sendSignal({ type: "wb_lock", locked: !wbLocked }); };
    wbToggleBtn.onclick = () => { wbOpen = !wbOpen; controlsDock.classList.remove("more-open"); updateWhiteboardUI(); if (wbOpen) redrawWhiteboard(); sendSignal({ type: "wb_toggle", open: wbOpen }); };
    if (wbMenuBtn) wbMenuBtn.onclick = () => wbToggleBtn.click();
    wbCloseBtn.onclick = async () => { if (document.fullscreenElement === whiteboardStage || document.webkitFullscreenElement === whiteboardStage) { try { if (document.exitFullscreen) await document.exitFullscreen(); else if (document.webkitExitFullscreen) await document.webkitExitFullscreen(); } catch {} } wbOpen = false; updateWhiteboardUI(); sendSignal({ type: "wb_toggle", open: false }); };
    wbFullscreenBtn.onclick = async () => { const fsEl = document.fullscreenElement || document.webkitFullscreenElement; try { if (fsEl !== whiteboardStage) { if (whiteboardStage.requestFullscreen) await whiteboardStage.requestFullscreen(); else if (whiteboardStage.webkitRequestFullscreen) await whiteboardStage.webkitRequestFullscreen(); } else { if (document.exitFullscreen) await document.exitFullscreen(); else if (document.webkitExitFullscreen) await document.webkitExitFullscreen(); } } catch {} };
    redrawWhiteboard();
    let lastVadTrackId = "";
    function isTilePresenter(id) {
      if (sessionFormat !== "webinar") return true;
      if (id === "local") return myWebinarRole === "host" || myWebinarRole === "panelist" || Boolean(isHost && currentHostId === clientId);
      return id === currentHostId || panelistIds.has(id);
    }
    function startLocalVoiceMonitor(mediaStreamTrack) {
      if (!mediaStreamTrack) { stopLocalVoiceMonitor(); return; }
      if (lastVadTrackId === mediaStreamTrack.id && localVadCtx) return;
      stopLocalVoiceMonitor();
      lastVadTrackId = mediaStreamTrack.id;
      try {
        const AudioCtx = window.AudioContext || window.webkitAudioContext; localVadCtx = new AudioCtx({ latencyHint: "interactive" });
        if (localVadCtx.state === "suspended") localVadCtx.resume().catch(() => {});
        const src = localVadCtx.createMediaStreamSource(new MediaStream([mediaStreamTrack]));
        const analyser = localVadCtx.createAnalyser(); analyser.fftSize = 128; src.connect(analyser);
        const data = new Uint8Array(analyser.frequencyBinCount);
        localVadTimer = setInterval(() => {
          if (!micEnabled) { if (localMicSpeaking) { localMicSpeaking = false; updateSpeakingUI(); } return; }
          analyser.getByteFrequencyData(data);
          let sum = 0; for (let i = 0; i < data.length; i++) sum += data[i];
          if (sum / data.length > 11) { clearTimeout(localHoldTimer); localHoldTimer = null; if (!localMicSpeaking) { localMicSpeaking = true; updateSpeakingUI(); } }
          else if (localMicSpeaking && !localHoldTimer) { localHoldTimer = setTimeout(() => { localHoldTimer = null; localMicSpeaking = false; updateSpeakingUI(); }, 240); }
        }, 50);
      } catch {}
    }
    function stopLocalVoiceMonitor() {
      lastVadTrackId = "";
      if (localVadTimer) { clearInterval(localVadTimer); localVadTimer = null; }
      clearTimeout(localHoldTimer); localHoldTimer = null;
      if (localVadCtx) { localVadCtx.close().catch(() => {}); localVadCtx = null; }
      localMicSpeaking = false; updateSpeakingUI();
    }
    function promoteActiveSpeakersInOrder(speakingIds) {
      if (tileOrder.length <= getPageSize()) return false;
      const now = Date.now(); if (now - lastSpeakerPromoteAt < 1500) return false;
      let moved = false;
      for (const id of speakingIds) {
        if (id === "local" || !peerNames[id] || !isTilePresenter(id)) continue;
        const idx = tileOrder.indexOf(id);
        if (idx >= getPageSize() || (currentPage > 1 && !currentVisibleTileIds.has(id))) {
          if (idx > 0) tileOrder.splice(idx, 1);
          tileOrder.splice(1, 0, id); moved = true; break;
        }
      }
      if (moved) { lastSpeakerPromoteAt = now; renderVisibleTiles(); }
      return moved;
    }
    function updateSpeakingUI() {
      const speakingSet = new Set(lkSpeakingIds);
      if (localMicSpeaking && micEnabled) speakingSet.add("local");
      const now = Date.now();
      for (const id of speakingSet) { if (id !== "local") audioLastSpokeAt.set(id, now); }
      const key = Array.from(speakingSet).sort().join(",");
      if (key === lastSpeakingKey) return;
      lastSpeakingKey = key;
      for (const id of speakingSet) { if (id !== "local" && isTilePresenter(id)) { lastActiveSpeakerTileId = id; break; } }
      if (!lastActiveSpeakerTileId && speakingSet.has("local") && isTilePresenter("local")) lastActiveSpeakerTileId = "local";
      for (const tid of currentVisibleTileIds) document.getElementById(`tile-${tid}`)?.classList.toggle("speaking", speakingSet.has(tid));
      if (!participantsPanel.classList.contains("hidden")) {
        document.querySelectorAll("#participants-list .participant-row[data-pid]").forEach(row => {
          const pid = row.dataset.pid; row.classList.toggle("speaking", speakingSet.has(pid === clientId ? "local" : pid));
        });
      }
      if (currentViewMode === "grid" || currentViewMode === "compact") promoteActiveSpeakersInOrder(speakingSet);
      if ((currentViewMode === "speaker" || currentViewMode === "sidebar") && !pinnedTileId && now - lastSpeakerSwitchAt > 700) {
        lastSpeakerSwitchAt = now; renderVisibleTiles();
      }
    }

    function applyQualityMode(mode) {
      qualityMode = ["saver", "hd", "auto"].includes(mode) ? mode : "auto"; qualityModeSelect.value = qualityMode;
      try { localStorage.setItem("vc_quality_mode", qualityMode); } catch {}
      appliedTrackQuality.clear(); scheduleSubscriptionSync(true);
    }
    qualityModeSelect.value = qualityMode;
    qualityModeSelect.onchange = () => { applyQualityMode(qualityModeSelect.value); controlsDock.classList.remove("more-open"); };
    function getTargetVideoQuality(isFeatured) {
      if (qualityMode === "saver") return LivekitClient.VideoQuality.LOW;
      if (qualityMode === "hd" || isFeatured) return LivekitClient.VideoQuality.HIGH;
      if (currentVisibleTileIds.size > 12) return LivekitClient.VideoQuality.LOW;
      return LivekitClient.VideoQuality.MEDIUM;
    }
    function applyPublicationQuality(pub, isVisible, isFeatured) {
      if (!pub || pub.source !== LivekitClient.Track.Source.Camera) return;
      const targetQ = getTargetVideoQuality(isFeatured), cacheKey = `${isVisible ? 1 : 0}:${targetQ}`;
      if (pub.trackSid && appliedTrackQuality.get(pub.trackSid) === cacheKey) return;
      if (pub.trackSid) appliedTrackQuality.set(pub.trackSid, cacheKey);
      try {
        pub.setEnabled?.(isVisible);
        if (isVisible) {
          pub.setVideoQuality?.(targetQ);
          if (targetQ === LivekitClient.VideoQuality.HIGH) pub.setVideoDimensions?.({ width: 1920, height: 1080 });
          else if (targetQ === LivekitClient.VideoQuality.MEDIUM) pub.setVideoDimensions?.({ width: 1280, height: 720 });
          else pub.setVideoDimensions?.({ width: 640, height: 360 });
        }
      } catch {}
    }
    function scheduleSubscriptionSync(immediate = false) {
      if (immediate) { clearTimeout(subSyncTimer); subSyncTimer = null; syncSelectiveSubscriptions(); return; }
      if (subSyncTimer) return;
      subSyncTimer = setTimeout(() => { subSyncTimer = null; syncSelectiveSubscriptions(); }, 80);
    }
    function syncSelectiveSubscriptions() {
      if (!lkRoom || lkRoom.state !== "connected") return;
      const visibleIds = currentVisibleTileIds, audioCandidates = [];
      for (const participant of lkRoom.remoteParticipants.values()) {
        const pid = participant.identity, isVisible = visibleIds.has(pid);
        const isFeatured = Boolean(document.getElementById(`tile-${pid}`)?.classList.contains("featured-tile"));
        for (const pub of participant.trackPublications.values()) {
          if (pub.source === LivekitClient.Track.Source.ScreenShare || pub.source === LivekitClient.Track.Source.ScreenShareAudio) {
            if (!pub.isSubscribed) { try { pub.setSubscribed?.(true); } catch {} }
            continue;
          }
          if (pub.source === LivekitClient.Track.Source.Camera) {
            const wantCam = isVisible && !pub.isMuted;
            if (pub.isSubscribed !== wantCam) { try { pub.setSubscribed?.(wantCam); } catch {} }
            if (wantCam) applyPublicationQuality(pub, true, isFeatured);
            continue;
          }
          if (pub.source === LivekitClient.Track.Source.Microphone) {
            if (pub.isMuted) {
              if (pub.isSubscribed) { try { pub.setSubscribed?.(false); } catch {} }
            } else {
              let score = (lkSpeakingIds.has(pid) ? 10000 : 0) + (pid === currentHostId ? 5000 : 0) + (isVisible ? 1000 : 0);
              score += Math.min(999, Math.floor((audioLastSpokeAt.get(pid) || 0) / 1000) % 999);
              audioCandidates.push({ pub, score });
            }
          }
        }
      }
      if (audioCandidates.length > MAX_AUDIO_SUBS) audioCandidates.sort((a, b) => b.score - a.score);
      audioCandidates.forEach((entry, idx) => {
        const wantAudio = idx < MAX_AUDIO_SUBS;
        if (entry.pub.isSubscribed !== wantAudio) { try { entry.pub.setSubscribed?.(wantAudio); } catch {} }
      });
    }
    function pruneGhostTiles() {
      const validIds = new Set(Object.keys(peerNames));
      if (lkRoom) { for (const p of lkRoom.remoteParticipants.values()) validIds.add(p.identity); }
      let removed = false;
      for (const tid of [...tileOrder]) {
        if (tid !== "local" && !validIds.has(tid)) { tileOrder = tileOrder.filter(x => x !== tid); document.getElementById(`tile-${tid}`)?.remove(); removed = true; }
      }
      if (removed) renderVisibleTiles();
    }
    function getPageSize() { return currentViewMode === "compact" ? 24 : 12; }
    function updateGridCols(visibleCount) {
      lastVisibleTileCount = Math.max(1, visibleCount || 1);
      if (currentViewMode !== "grid") { videoGrid.style.removeProperty("--grid-cols"); videoGrid.style.removeProperty("--tile-w"); videoGrid.style.removeProperty("--tile-h"); return; }
      const stageShared = !screenStage.classList.contains("hidden") || !whiteboardStage.classList.contains("hidden");
      const isMob = window.innerWidth <= 900, gap = isMob ? 8 : 14, padX = isMob ? 16 : 36, padBottom = stageShared ? (isMob ? 48 : 54) : (isMob ? 64 : 78);
      const availW = Math.max(220, (videoGrid.clientWidth || window.innerWidth) - padX), availH = Math.max(96, (videoGrid.clientHeight || (window.innerHeight - 160)) - padBottom);
      let cols = isMob ? (lastVisibleTileCount <= 1 ? 1 : (stageShared ? Math.min(4, lastVisibleTileCount) : 2)) : (stageShared ? Math.min(6, lastVisibleTileCount) : (lastVisibleTileCount <= 1 ? 1 : (lastVisibleTileCount <= 4 ? 2 : (lastVisibleTileCount <= 9 ? 3 : 4))));
      const rows = Math.max(1, Math.ceil(lastVisibleTileCount / cols)), maxWByCol = (availW - (cols - 1) * gap) / cols;
      const maxHByRow = Math.max(stageShared ? (isMob ? 68 : 88) : (isMob ? 92 : 125), (availH - (rows - 1) * gap) / rows);
      const tileW = Math.max(130, Math.floor(Math.min(maxWByCol, maxHByRow * 16 / 9))), tileH = Math.max(76, Math.floor(tileW * 9 / 16));
      videoGrid.style.setProperty("--grid-cols", String(cols)); videoGrid.style.setProperty("--tile-w", `${tileW}px`); videoGrid.style.setProperty("--tile-h", `${tileH}px`);
    }
    if (typeof ResizeObserver !== "undefined") new ResizeObserver(() => updateGridCols(lastVisibleTileCount)).observe(videoGrid);
    window.addEventListener("resize", () => updateGridCols(lastVisibleTileCount));

    function showSwipeViewToast(mode) {
      viewSwipeToast.textContent = VIEW_LABELS[mode] || mode; viewSwipeToast.classList.remove("hidden");
      clearTimeout(swipeToastTimer); swipeToastTimer = setTimeout(() => viewSwipeToast.classList.add("hidden"), 1400);
    }
    function applyViewMode(mode, swipeDirection = null) {
      if (!VIEW_MODES.includes(mode)) mode = "grid";
      currentViewMode = mode; viewModeSelect.value = mode;
      try { localStorage.setItem("vc_view_mode", mode); } catch {}
      document.querySelectorAll("#mobile-view-bar .m-view-pill").forEach(p => p.classList.toggle("active-pill", p.dataset.mode === mode));
      videoGrid.classList.remove("mode-grid", "mode-speaker", "mode-sidebar", "mode-compact", "swipe-next", "swipe-prev");
      videoGrid.classList.add(`mode-${mode}`); videoGrid.classList.toggle("single-tile", tileOrder.length <= 1);
      if (swipeDirection === "next" || swipeDirection === "prev") { void videoGrid.offsetWidth; videoGrid.classList.add(swipeDirection === "next" ? "swipe-next" : "swipe-prev"); showSwipeViewToast(mode); }
      renderVisibleTiles();
    }
    videoGrid.addEventListener("animationend", (e) => { if (e.target === videoGrid) videoGrid.classList.remove("swipe-next", "swipe-prev"); });
    let touchStartX = 0, touchStartY = 0, touchStartTime = 0, trackingSwipe = false;
    videoGrid.addEventListener("touchstart", (e) => {
      if (e.touches.length !== 1 || e.target.closest(".pin-btn") || e.target.closest(".snap-btn") || e.target.closest(".tile-mute-btn") || e.target.closest(".tile-kick-btn")) { trackingSwipe = false; return; }
      touchStartX = e.touches[0].clientX; touchStartY = e.touches[0].clientY; touchStartTime = Date.now(); trackingSwipe = true;
    }, { passive: true });
    videoGrid.addEventListener("touchend", (e) => {
      if (!trackingSwipe || !e.changedTouches.length) return; trackingSwipe = false;
      const dx = e.changedTouches[0].clientX - touchStartX, dy = e.changedTouches[0].clientY - touchStartY;
      if (Date.now() - touchStartTime < 650 && Math.abs(dx) > 55 && Math.abs(dx) > Math.abs(dy) * 1.45) {
        const idx = VIEW_MODES.indexOf(currentViewMode);
        applyViewMode(VIEW_MODES[dx < 0 ? (idx + 1) % VIEW_MODES.length : (idx - 1 + VIEW_MODES.length) % VIEW_MODES.length], dx < 0 ? "next" : "prev");
      }
    }, { passive: true });
    document.querySelectorAll("#mobile-view-bar .m-view-pill").forEach(pill => {
      pill.onclick = () => { const tm = pill.dataset.mode; if (tm !== currentViewMode) applyViewMode(tm, VIEW_MODES.indexOf(tm) > VIEW_MODES.indexOf(currentViewMode) ? "next" : "prev"); };
    });

    function getPresenterTilesList() {
      const list = tileOrder.filter(id => isTilePresenter(id));
      if (list.length === 0) {
        if (currentHostId && (currentHostId === clientId ? true : peerNames[currentHostId])) {
          return [currentHostId === clientId ? "local" : currentHostId];
        }
        return ["local"];
      }
      return list;
    }

    function resolveFeaturedTileId() {
      if (currentViewMode !== "speaker" && currentViewMode !== "sidebar") return null;
      const presenters = getPresenterTilesList();
      if (pinnedTileId && presenters.includes(pinnedTileId)) return pinnedTileId;
      if (lastActiveSpeakerTileId && presenters.includes(lastActiveSpeakerTileId)) return lastActiveSpeakerTileId;
      return presenters.find(id => id !== "local") || presenters[0] || "local";
    }
    function detachTileVideoElement(tile) {
      const vid = tile?.querySelector("video"); if (!vid) return;
      const tid = tile.id.replace("tile-", "");
      if (tid === "local" && lkRoom) { lkRoom.localParticipant.getTrackPublication(LivekitClient.Track.Source.Camera)?.track?.detach(vid); }
      else if (lkRoom) { lkRoom.remoteParticipants.get(tid)?.getTrackPublication(LivekitClient.Track.Source.Camera)?.track?.detach(vid); }
      vid.srcObject = null;
    }
    function createOrUpdateTileDom(id) {
      const isLocal = id === "local", labelText = isLocal ? `${getDisplayName()} (You)` : (peerNames[id] || `User ${id}`);
      const cleanName = labelText.replace(/\s*\(You\)$/, ""), avatarUrl = getAvatarSrc(id);
      const isPresHost = isLocal ? Boolean(isHost && currentHostId === clientId) : (id === currentHostId);
      const roleSuffix = (sessionFormat === "webinar") ? (isPresHost ? " • Host" : (isTilePresenter(id) ? " • Panelist" : "")) : "";
      let tile = document.getElementById(`tile-${id}`);
      if (!tile) {
        tile = document.createElement("div"); tile.id = `tile-${id}`; tile.className = "video-tile";
        const video = document.createElement("video"); video.autoplay = true; video.playsInline = true; video.muted = true; video.className = "hidden";
        const placeholder = document.createElement("div"); placeholder.className = "placeholder";
        const avatarEl = document.createElement("div"); avatarEl.className = "avatar-circle large";
        const phText = document.createElement("div"); phText.className = "ph-text"; phText.textContent = isLocal ? "Camera Disabled" : "Camera Off";
        placeholder.appendChild(avatarEl); placeholder.appendChild(phText); renderAvatarCircle(avatarEl, avatarUrl, cleanName);
        const actions = document.createElement("div"); actions.className = "tile-actions";
        const pinBtn = document.createElement("button"); pinBtn.type = "button"; pinBtn.className = "pin-btn"; pinBtn.textContent = "📌 Pin"; pinBtn.title = "Pin / Spotlight";
        pinBtn.onclick = (e) => { e.stopPropagation(); if (pinnedTileId === id) pinnedTileId = null; else { pinnedTileId = id; if (currentViewMode === "grid" || currentViewMode === "compact") { applyViewMode("speaker"); return; } } renderVisibleTiles(); };
        const snapBtn = document.createElement("button"); snapBtn.type = "button"; snapBtn.className = "snap-btn"; snapBtn.textContent = "📸"; snapBtn.title = `Screenshot ${cleanName}'s camera`;
        snapBtn.onclick = (e) => { e.stopPropagation(); takeTileScreenshot(id, cleanName); };
        const muteTileBtn = document.createElement("button"); muteTileBtn.type = "button"; muteTileBtn.className = "tile-mute-btn hidden"; muteTileBtn.textContent = "🔇"; muteTileBtn.title = `Mute ${cleanName}`;
        muteTileBtn.onclick = (e) => {
          e.stopPropagation();
          const curName = peerNames[id] || cleanName;
          if (getRemoteMediaStatus(id).mic) hostMuteMember(id, curName);
          else hostRequestUnmuteMember(id, curName);
        };
        const kickTileBtn = document.createElement("button"); kickTileBtn.type = "button"; kickTileBtn.className = "tile-kick-btn hidden"; kickTileBtn.textContent = "🚫"; kickTileBtn.title = `Kick ${cleanName} out`;
        kickTileBtn.onclick = (e) => { e.stopPropagation(); requestKickMember(id, peerNames[id] || cleanName); };
        actions.appendChild(pinBtn); actions.appendChild(snapBtn); actions.appendChild(muteTileBtn); actions.appendChild(kickTileBtn);
        const label = document.createElement("div"); label.className = "label"; label.textContent = labelText + roleSuffix;
        tile.appendChild(video); tile.appendChild(placeholder); tile.appendChild(actions); tile.appendChild(label);
        videoGrid.appendChild(tile);
      } else {
        tile.querySelector(".label").textContent = labelText + roleSuffix;
        const avatarEl = tile.querySelector(".placeholder .avatar-circle");
        if (avatarEl) renderAvatarCircle(avatarEl, avatarUrl, cleanName);
      }
      return tile;
    }
    function renderVisibleTiles() {
      const displayList = getPresenterTilesList();
      const pageSize = getPageSize(), totalPages = Math.max(1, Math.ceil(displayList.length / pageSize));
      if (currentPage > totalPages) currentPage = totalPages;
      const featuredId = resolveFeaturedTileId(), start = (currentPage - 1) * pageSize, end = start + pageSize, orderedWindow = [];
      if (featuredId && displayList.includes(featuredId)) orderedWindow.push(featuredId);
      for (let i = start; i < Math.min(end, displayList.length); i++) { const id = displayList[i]; if (!orderedWindow.includes(id)) orderedWindow.push(id); }
      if (orderedWindow.length === 0) orderedWindow.push(displayList[0] || "local");
      const nextVisibleSet = new Set(orderedWindow); currentVisibleTileIds = nextVisibleSet;
      for (const child of Array.from(videoGrid.children)) {
        const tid = child.id.replace("tile-", "");
        if (!nextVisibleSet.has(tid)) { detachTileVideoElement(child); child.remove(); }
      }
      const speakingSet = new Set(lkSpeakingIds); if (localMicSpeaking && micEnabled) speakingSet.add("local");
      for (const id of orderedWindow) {
        const tile = createOrUpdateTileDom(id);
        tile.classList.toggle("featured-tile", id === featuredId); tile.classList.toggle("speaking", speakingSet.has(id));
        const pb = tile.querySelector(".pin-btn");
        if (pb) { const isP = id === pinnedTileId; pb.classList.toggle("pinned", isP); pb.textContent = isP ? "📌 Pinned" : "📌 Pin"; }
        const vid = tile.querySelector("video");
        if (id === "local") {
          const rawCamTrack = rawCamStream?.getVideoTracks?.()[0];
          if (camEnabled && rawCamStream && rawCamTrack && rawCamTrack.readyState !== "ended") {
            const lkPub = lkRoom?.localParticipant?.getTrackPublication(LivekitClient.Track.Source.Camera);
            vid.classList.remove("hidden");
            if (lkPub?.track) lkPub.track.attach(vid);
            else { const t = getDesiredLocalVideoTrack(); if (t && (!vid.srcObject || vid.srcObject.getVideoTracks()[0] !== t)) vid.srcObject = new MediaStream([t]); }
            vid.play().catch(() => {}); setTilePlaceholder("local", true, "Camera Disabled");
          } else setTilePlaceholder("local", false, sessionFormat === "webinar" && myWebinarRole === "attendee" ? "Webinar Host Stage" : "Camera Disabled");
        } else if (lkRoom) {
          const pub = lkRoom.remoteParticipants.get(id)?.getTrackPublication(LivekitClient.Track.Source.Camera);
          if (pub?.isSubscribed && pub.track && !pub.isMuted && !pub.track.isMuted && pub.track.mediaStreamTrack?.readyState !== "ended") {
            vid.classList.remove("hidden");
            pub.track.attach(vid); vid.muted = true; vid.playsInline = true; vid.play().catch(() => {}); setTilePlaceholder(id, true, "Camera Off");
          } else setTilePlaceholder(id, false, "Camera Off");
        }
      }
      videoGrid.classList.toggle("single-tile", displayList.length <= 1);
      updateTileHostMuteButtons(); updateGridCols(orderedWindow.length);
      paginationBar.classList.toggle("hidden", totalPages <= 1);
      pageIndicator.textContent = `Page ${currentPage} / ${totalPages}`;
      prevPageBtn.disabled = currentPage <= 1; nextPageBtn.disabled = currentPage >= totalPages;
      scheduleSubscriptionSync();
    }
    viewModeSelect.value = currentViewMode;
    viewModeSelect.onchange = () => { applyViewMode(viewModeSelect.value); controlsDock.classList.remove("more-open"); };
    function ensureVideoTile(id) {
      if (id !== "local" && !tileOrder.includes(id)) tileOrder.push(id);
      if (currentVisibleTileIds.has(id) && isTilePresenter(id)) { const tile = createOrUpdateTileDom(id); updateTileHostMuteButtons(); return tile; }
      renderVisibleTiles(); return document.getElementById(`tile-${id}`);
    }
    function attachRemoteCameraToTile(pid, pName, track, publication) {
      if (!tileOrder.includes(pid)) tileOrder.push(pid);
      if (!isTilePresenter(pid)) { if (publication?.isSubscribed) { try { publication.setSubscribed?.(false); } catch {} } return; }
      if (!currentVisibleTileIds.has(pid)) { if (publication?.isSubscribed) { try { publication.setSubscribed?.(false); } catch {} } return; }
      const tile = createOrUpdateTileDom(pid), vid = tile.querySelector("video");
      applyPublicationQuality(publication, true, tile.classList.contains("featured-tile"));
      const isLive = Boolean(track && !publication?.isMuted && !track.isMuted && track.mediaStreamTrack?.readyState !== "ended");
      if (track && vid && isLive) {
        vid.classList.remove("hidden");
        track.attach(vid); vid.muted = true; vid.playsInline = true; vid.play().catch(() => {});
      }
      setTilePlaceholder(pid, isLive, "Camera Off");
      if (track?.mediaStreamTrack) {
        track.mediaStreamTrack.onended = () => {
          const curTrack = lkRoom?.remoteParticipants.get(pid)?.getTrackPublication(LivekitClient.Track.Source.Camera)?.track;
          if (!curTrack || curTrack === track) {
            try { if (vid) track.detach(vid); } catch {}
            setTilePlaceholder(pid, false, "Camera Off");
          }
        };
      }
    }
    function setTilePlaceholder(id, showVideo, placeholderText = "Camera Off") {
      const tile = document.getElementById(`tile-${id}`); if (!tile) return;
      const vid = tile.querySelector("video");
      const ph = tile.querySelector(".placeholder"), phText = ph?.querySelector(".ph-text");
      if (phText) phText.textContent = placeholderText;
      if (ph) ph.classList.toggle("hidden", showVideo);
      if (vid) {
        vid.classList.toggle("hidden", !showVideo);
        if (!showVideo) {
          try { vid.pause(); } catch {}
          vid.srcObject = null;
        }
      }
    }
    function removeVideoTile(id) {
      if (pinnedTileId === id) pinnedTileId = null; if (lastActiveSpeakerTileId === id) lastActiveSpeakerTileId = null;
      const tile = document.getElementById(`tile-${id}`); if (tile) { detachTileVideoElement(tile); tile.remove(); }
      tileOrder = tileOrder.filter(x => x !== id); renderVisibleTiles();
    }
    prevPageBtn.onclick = () => { if (currentPage > 1) { currentPage--; renderVisibleTiles(); } };
    nextPageBtn.onclick = () => { if (currentPage < Math.max(1, Math.ceil(getPresenterTilesList().length / getPageSize()))) { currentPage++; renderVisibleTiles(); } };
    const BELL_RINGTONES = {
      classic: { wave: "sine", step: 0.11, vol: 0.14, notes: [[523.25, 0.18], [659.25, 0.28]] },
      doorbell: { wave: "triangle", step: 0.24, vol: 0.15, notes: [[659.25, 0.26], [523.25, 0.55]] },
      crystal: { wave: "sine", step: 0.08, vol: 0.12, notes: [[523.25, 0.18], [659.25, 0.18], [783.99, 0.2], [1046.5, 0.36]] },
      piano: { wave: "triangle", step: 0.1, vol: 0.13, notes: [[392.0, 0.22], [493.88, 0.22], [587.33, 0.24], [783.99, 0.4]] },
      zen: { wave: "sine", step: 0.02, vol: 0.13, notes: [[329.63, 0.9], [659.25, 0.7], [987.77, 0.45]] },
      retro: { wave: "square", step: 0.08, vol: 0.07, notes: [[987.77, 0.09], [1318.51, 0.26]] }
    };

    const CHAT_SOUND_TONES = {
      pop: {
        wave: "sine",
        send: { step: 0.045, vol: 0.09, notes: [[520, 0.055], [740, 0.085]] },
        receive: { step: 0.06, vol: 0.115, notes: [[660, 0.075], [880, 0.14]] }
      },
      chime: {
        wave: "sine",
        send: { step: 0.05, vol: 0.085, notes: [[587.33, 0.09]] },
        receive: { step: 0.08, vol: 0.115, notes: [[587.33, 0.11], [880, 0.2]] }
      },
      crystal: {
        wave: "sine",
        send: { step: 0.045, vol: 0.075, notes: [[880, 0.06], [1174.66, 0.095]] },
        receive: { step: 0.06, vol: 0.1, notes: [[783.99, 0.08], [1046.5, 0.09], [1318.51, 0.17]] }
      },
      tap: {
        wave: "triangle",
        send: { step: 0.03, vol: 0.1, notes: [[380, 0.045]] },
        receive: { step: 0.055, vol: 0.11, notes: [[440, 0.05], [587.33, 0.085]] }
      },
      blip: {
        wave: "triangle",
        send: { step: 0.04, vol: 0.085, notes: [[480, 0.05], [640, 0.07]] },
        receive: { step: 0.055, vol: 0.1, notes: [[523.25, 0.065], [659.25, 0.065], [783.99, 0.12]] }
      },
      piano: {
        wave: "triangle",
        send: { step: 0.05, vol: 0.085, notes: [[523.25, 0.1], [659.25, 0.14]] },
        receive: { step: 0.07, vol: 0.105, notes: [[440, 0.12], [554.37, 0.12], [659.25, 0.22]] }
      },
      retro: {
        wave: "square",
        send: { step: 0.04, vol: 0.045, notes: [[660, 0.045], [880, 0.065]] },
        receive: { step: 0.06, vol: 0.055, notes: [[784, 0.055], [1046.5, 0.12]] }
      }
    };
    if (!CHAT_SOUND_TONES[chatSoundTone]) chatSoundTone = "pop";

    function playChime(notes, waveType = "sine", stepSec = 0.11, peakVol = 0.14) {
      if (speakerMuted) return;
      try {
        const ctx = (bgKeepaliveCtx && bgKeepaliveCtx.state === "running") ? bgKeepaliveCtx : unlockUiAudio();
        if (!ctx) return;
        const schedule = () => {
          const now = ctx.currentTime + 0.005;
          notes.forEach(([freq, dur], idx) => {
            const osc = ctx.createOscillator(), gain = ctx.createGain();
            osc.type = waveType;
            osc.frequency.setValueAtTime(freq, now + idx * stepSec);
            gain.gain.setValueAtTime(0.001, now + idx * stepSec);
            gain.gain.exponentialRampToValueAtTime(peakVol, now + idx * stepSec + 0.015);
            gain.gain.exponentialRampToValueAtTime(0.001, now + idx * stepSec + dur);
            osc.connect(gain); gain.connect(ctx.destination);
            osc.start(now + idx * stepSec); osc.stop(now + idx * stepSec + dur + 0.02);
          });
        };
        if (ctx.state === "suspended") ctx.resume().then(schedule).catch(() => {});
        else schedule();
      } catch {}
    }

    function playChatSound(kind = "receive", forcePreview = false) {
      if (!forcePreview && !chatSoundEnabled) return;
      if (forcePreview && speakerMuted) {
        showNoticeBanner("🔇 Speaker is currently muted — tap 🔊 to unmute and hear tones.", "", 2500);
        return;
      }
      const preset = CHAT_SOUND_TONES[chatSoundTone] || CHAT_SOUND_TONES.pop;
      const spec = kind === "send" ? preset.send : preset.receive;
      playChime(spec.notes, preset.wave, spec.step, spec.vol);
    }

    function updateChatSoundUI() {
      if (!CHAT_SOUND_TONES[chatSoundTone]) chatSoundTone = "pop";
      if (chatSoundToggleBtn) {
        chatSoundToggleBtn.textContent = chatSoundEnabled ? "🔔 Sound: On" : "🔕 Sound: Off";
        chatSoundToggleBtn.classList.toggle("active", chatSoundEnabled);
        chatSoundToggleBtn.classList.toggle("secondary", !chatSoundEnabled);
      }
      if (chatSoundMenuBtn) {
        chatSoundMenuBtn.textContent = chatSoundEnabled ? "🔔 Chat Sound: On" : "🔕 Chat Sound: Off";
        chatSoundMenuBtn.classList.toggle("active", chatSoundEnabled);
        chatSoundMenuBtn.classList.toggle("secondary", !chatSoundEnabled);
      }
      if (chatSoundToneSelect) chatSoundToneSelect.value = chatSoundTone;
      if (chatSoundToneMenu) chatSoundToneMenu.value = chatSoundTone;
    }

    function toggleChatSound() {
      chatSoundEnabled = !chatSoundEnabled;
      try { localStorage.setItem("vc_chat_sound_enabled", chatSoundEnabled ? "1" : "0"); } catch {}
      updateChatSoundUI();
      if (chatSoundEnabled) playChatSound("receive", true);
    }

    function setChatSoundTone(toneKey) {
      chatSoundTone = CHAT_SOUND_TONES[toneKey] ? toneKey : "pop";
      try { localStorage.setItem("vc_chat_sound_tone", chatSoundTone); } catch {}
      updateChatSoundUI();
      playChatSound("receive", true);
    }

    chatSoundToggleBtn?.addEventListener("click", toggleChatSound);
    chatSoundMenuBtn?.addEventListener("click", () => { toggleChatSound(); controlsDock.classList.remove("more-open"); });
    chatSoundToneSelect?.addEventListener("change", () => setChatSoundTone(chatSoundToneSelect.value));
    chatSoundToneMenu?.addEventListener("change", () => { setChatSoundTone(chatSoundToneMenu.value); controlsDock.classList.remove("more-open"); });
    chatSoundTestBtn?.addEventListener("click", () => playChatSound("receive", true));
    updateChatSoundUI();

    function playBellTone(ringtoneKey = entryBellRingtone, forcePreview = false) {
      if (!forcePreview && !entryBellEnabled) return;
      const preset = BELL_RINGTONES[ringtoneKey] || BELL_RINGTONES.classic;
      playChime(preset.notes, preset.wave, preset.step, preset.vol);
    }
    function playJoinSound() { playBellTone(entryBellRingtone, false); }
    function playWaitingKnockSound() { playBellTone(entryBellRingtone, false); }
    function getMeetingUrl(roomId) { return `${location.origin}/room/${encodeURIComponent(roomId)}`; }
    function getEventUrl(eventId) { return `${location.origin}/event/${encodeURIComponent(eventId)}`; }
    function escapeHtml(str) { return String(str).replace(/[&<>"']/g, s => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[s])); }
    async function copyText(text, btn) {
      try { await navigator.clipboard.writeText(text); if (btn) { const o = btn.innerHTML; btn.textContent = "✓"; setTimeout(() => btn.innerHTML = o, 1500); } }
      catch { prompt("Copy this meeting link:", text); }
    }
    function formatDateTime(iso) { if (!iso) return "Instant / Unscheduled"; const d = new Date(iso); return isNaN(d) ? iso : d.toLocaleString(); }
    function rememberMsgId(id) {
      if (!id) return false; if (seenMsgIds.has(id)) return true; seenMsgIds.add(id);
      if (seenMsgIds.size > 400) seenMsgIds.delete(seenMsgIds.values().next().value);
      return false;
    }

    function getRemoteMediaStatus(pid) {
      if (!lkRoom) return { mic: false, cam: false };
      const p = lkRoom.remoteParticipants.get(pid); if (!p) return { mic: false, cam: false };
      const micPub = p.getTrackPublication(LivekitClient.Track.Source.Microphone), camPub = p.getTrackPublication(LivekitClient.Track.Source.Camera);
      return { mic: Boolean(micPub && !micPub.isMuted), cam: Boolean(camPub && !camPub.isMuted) };
    }
    function syncPeersFromLiveKit() {
      if (!lkRoom) return;
      let changed = false;
      for (const participant of lkRoom.remoteParticipants.values()) {
        const pid = participant.identity; if (!pid || pid === clientId) continue;
        const pName = participant.name || peerNames[pid] || `User ${pid}`;
        if (peerNames[pid] !== pName) { peerNames[pid] = pName; changed = true; }
        if (!tileOrder.includes(pid)) { tileOrder.push(pid); changed = true; }
      }
      if (changed) { renderVisibleTiles(); scheduleDmRefresh(); }
    }
    function hostMuteMember(targetId, targetName) {
      if (!isHost || currentHostId !== clientId || !targetId || targetId === clientId) return;
      sendSignal({ type: "host_mute_member", target: targetId });
      showNoticeBanner(`🔇 Muted ${targetName || "member"}.`, "", 2400);
    }
    function hostRequestUnmuteMember(targetId, targetName) {
      if (!isHost || currentHostId !== clientId || !targetId || targetId === clientId) return;
      sendSignal({ type: "host_request_unmute", target: targetId });
      if (lkRoom && lkRoom.state === "connected") {
        try {
          const payload = { type: "host_request_unmute", msgId: `${clientId}-${Date.now()}-${Math.random().toString(36).slice(2, 6)}`, sender: clientId, sender_name: getDisplayName(), target: targetId };
          lkRoom.localParticipant.publishData(new TextEncoder().encode(JSON.stringify(payload)), { reliable: true, destinationIdentities: [targetId] }).catch(() => {});
        } catch {}
      }
      showNoticeBanner(`🎤 Sent a notification to ${targetName || "member"} to turn on their microphone.`, "approved", 2800);
    }
    function hostSetWebinarRole(targetId, newRole, targetName) {
      if (!isHost || currentHostId !== clientId || sessionFormat !== "webinar" || !targetId || targetId === clientId) return;
      sendSignal({ type: "webinar_set_role", target: targetId, role: newRole });
      showNoticeBanner(newRole === "panelist" ? `🎙️ Promoted ${targetName || "attendee"} to Panelist.` : `👁️ Changed ${targetName || "panelist"} to View-Only Attendee.`, "approved", 3000);
    }
    function requestKickMember(targetId, targetName) {
      if (!isHost || currentHostId !== clientId || !targetId || targetId === clientId) return;
      pendingKickTarget = { id: targetId, name: targetName || "this member" };
      kickConfirmMsg.textContent = `Are you sure you want to kick ${pendingKickTarget.name} out of this meeting?`;
      kickConfirmModal.classList.remove("hidden");
    }
    kickConfirmNo.onclick = () => { pendingKickTarget = null; kickConfirmModal.classList.add("hidden"); };
    kickConfirmModal.onclick = (e) => { if (e.target === kickConfirmModal) kickConfirmNo.click(); };
    kickConfirmYes.onclick = () => {
      if (pendingKickTarget && isHost && currentHostId === clientId) {
        sendSignal({ type: "host_kick_member", target: pendingKickTarget.id });
        showNoticeBanner(`🚫 Kicked ${pendingKickTarget.name} out of the meeting.`, "denied", 3200);
      }
      pendingKickTarget = null;
      kickConfirmModal.classList.add("hidden");
    };
    kickedModalOk.onclick = () => { kickedModal.classList.add("hidden"); };
    kickedModal.onclick = (e) => { if (e.target === kickedModal) kickedModalOk.click(); };

    /* --- Multi-Room Switch & Transfer Actions --- */
    function switchToSubRoom(subRoomIdx) {
      const targetSub = Number(subRoomIdx || 0);
      if (targetSub === currentSubRoom) return;
      if (!isHost && !roomsAllowSelfSwitch) {
        showNoticeBanner("🔒 Only the host can transfer participants between rooms.", "denied", 3200);
        return;
      }
      sendSignal({ type: "switch_sub_room", sub_room: targetSub });
    }
    function hostTransferMember(targetId, subRoomIdx, memberName) {
      if (!isHost || currentHostId !== clientId) return;
      const targetSub = Number(subRoomIdx || 0);
      sendSignal({ type: "host_transfer_member", target: targetId, sub_room: targetSub });
      showNoticeBanner(`🔀 Moved ${memberName || "member"} to ${getSubRoomLabel(targetSub)}.`, "approved", 2600);
    }
    roomBadgePill.onclick = () => {
      if (participantsPanel.classList.contains("hidden")) toggleParticipantsBtn.click();
      else renderParticipantsList();
    };

    function updateTileHostMuteButtons() {
      const strictHost = Boolean(isHost && currentHostId === clientId);
      for (const tile of videoGrid.children) {
        const tid = tile.id.replace("tile-", "");
        const btn = tile.querySelector(".tile-mute-btn");
        if (btn) {
          const showBtn = strictHost && tid !== "local";
          btn.classList.toggle("hidden", !showBtn);
          if (showBtn) {
            const hasMic = getRemoteMediaStatus(tid).mic;
            const tName = peerNames[tid] || "member";
            btn.textContent = "🔇";
            btn.classList.toggle("ask-unmute", !hasMic);
            btn.title = hasMic ? `Mute ${tName}` : `Tap to notify ${tName} to turn on microphone`;
          }
        }
        const kbtn = tile.querySelector(".tile-kick-btn");
        if (kbtn) kbtn.classList.toggle("hidden", !(strictHost && tid !== "local"));
      }
    }
    function updateParticipantCounters() {
      const totalInLink = Math.max(1, totalMeetingMembers, Object.keys(allMeetingMembers).length, Object.keys(peerNames).length + 1);
      const subCnt = Number(subRoomCounts[String(currentSubRoom)] || 0);
      const inCurrentRoomCount = Math.max(Object.keys(peerNames).length + 1, subCnt);
      participantCountEl.textContent = numRoomsInMeeting > 1
        ? `👥 ${inCurrentRoomCount} here (${totalInLink} total)`
        : `👥 ${totalInLink} / ${maxUsersInRoom}`;
      participantsBtnCount.textContent = totalInLink;
      participantsPanelTitle.textContent = numRoomsInMeeting > 1
        ? `Rooms & People (${totalInLink} total)`
        : `Participants (${totalInLink} / ${maxUsersInRoom})`;
      const effectiveWaiting = (isHost ? Object.keys(waitingUsers).length : waitingCount) + (isHost ? Object.keys(pendingScreenRequests).length : 0);
      joiningCountPill.classList.toggle("hidden", effectiveWaiting === 0);
      joiningCountPill.textContent = `⏳ ${effectiveWaiting} pending`;
      joiningBtnBadge.classList.toggle("hidden", effectiveWaiting === 0);
      joiningBtnBadge.textContent = `${effectiveWaiting}`;
      updateMediaSession(); updateTileHostMuteButtons();
    }
    function sendScreenDecision(requesterId, approved) {
      delete pendingScreenRequests[requesterId];
      document.getElementById(`req-${requesterId}`)?.remove();
      sendSignal({ type: "screen_share_decision", target: requesterId, approved });
      scheduleParticipantsRender();
    }
    function scheduleParticipantsRender() {
      updateParticipantCounters();
      if (participantsPanel.classList.contains("hidden") || participantsRenderTimer) return;
      const delay = (totalMeetingMembers > 80 || Object.keys(allMeetingMembers).length > 80) ? 280 : 120;
      participantsRenderTimer = setTimeout(() => { participantsRenderTimer = null; renderParticipantsList(); }, delay);
    }
    function scheduleDmRefresh() {
      updateParticipantCounters();
      if (chatPanel.classList.contains("hidden") || activeChatTab !== "private" || dmRefreshTimer) return;
      dmRefreshTimer = setTimeout(() => { dmRefreshTimer = null; refreshDmDropdown(); }, 220);
    }

    function renderParticipantsList() {
      updateParticipantCounters();
      if (participantsPanel.classList.contains("hidden")) return;
      const filter = participantSearch.value.trim().toLowerCase();
      participantsList.innerHTML = "";
      const frag = document.createDocumentFragment();
      const strictHost = Boolean(isHost && currentHostId === clientId);
      const totalInLink = Math.max(1, totalMeetingMembers, Object.keys(allMeetingMembers).length, Object.keys(peerNames).length + 1);

      /* Breakout / Multi-Room Hub */
      if (numRoomsInMeeting > 1 || strictHost) {
        const roomCounts = {};
        for (let r = 0; r < numRoomsInMeeting; r++) roomCounts[r] = 0;
        const hasServerSubCounts = Object.keys(subRoomCounts).length > 0;
        if (hasServerSubCounts) {
          for (let r = 0; r < numRoomsInMeeting; r++) roomCounts[r] = Number(subRoomCounts[String(r)] || 0);
        } else {
          const memberEntries = Object.values(allMeetingMembers);
          if (memberEntries.length > 0) {
            for (const m of memberEntries) {
              const sr = Number(m.sub_room || 0);
              roomCounts[sr] = (roomCounts[sr] || 0) + 1;
            }
          } else {
            roomCounts[currentSubRoom] = Object.keys(peerNames).length + 1;
          }
        }

        const hub = document.createElement("div"); hub.className = "rooms-hub-box";
        const hubHdr = document.createElement("div"); hubHdr.className = "p-section-title"; hubHdr.style.marginTop = "0";
        hubHdr.innerHTML = `<span>🚪 Rooms (${numRoomsInMeeting})</span>`;
        if (strictHost) {
          const actionsWrap = document.createElement("div"); actionsWrap.className = "row"; actionsWrap.style.gap = "4px";
          if (numRoomsInMeeting < 20) {
            const addBtn = document.createElement("button"); addBtn.className = "secondary"; addBtn.style.cssText = "padding:0.18rem 0.45rem;font-size:0.7rem;";
            addBtn.textContent = "+ Room"; addBtn.title = "Add another breakout room";
            addBtn.onclick = () => sendSignal({ type: "set_num_rooms", num_rooms: Math.min(20, numRoomsInMeeting + 1) });
            actionsWrap.appendChild(addBtn);
          }
          if (numRoomsInMeeting > 1) {
            const allMainBtn = document.createElement("button"); allMainBtn.className = "active"; allMainBtn.style.cssText = "padding:0.18rem 0.45rem;font-size:0.7rem;";
            allMainBtn.textContent = "All → Main"; allMainBtn.title = "Transfer everyone back to Main Room";
            allMainBtn.onclick = () => sendSignal({ type: "host_transfer_all_main" });
            actionsWrap.appendChild(allMainBtn);
          }
          hubHdr.appendChild(actionsWrap);
        }
        hub.appendChild(hubHdr);

        if (numRoomsInMeeting > 1) {
          const grid = document.createElement("div"); grid.className = "rooms-hub-grid";
          for (let r = 0; r < numRoomsInMeeting; r++) {
            const rBtn = document.createElement("button");
            rBtn.type = "button";
            rBtn.className = `room-chip-btn${r === currentSubRoom ? " current-room" : ""}`;
            rBtn.textContent = `${r === 0 ? "🏠 Main" : `🚪 R${r}`} (${roomCounts[r] || 0})`;
            rBtn.disabled = (r === currentSubRoom) || (!strictHost && !roomsAllowSelfSwitch);
            rBtn.title = r === currentSubRoom ? "You are here" : (strictHost || roomsAllowSelfSwitch ? `Switch to ${getSubRoomLabel(r)}` : "Host controls room transfers");
            rBtn.onclick = () => switchToSubRoom(r);
            grid.appendChild(rBtn);
          }
          hub.appendChild(grid);
          if (strictHost) {
            const permRow = document.createElement("div"); permRow.className = "row"; permRow.style.justifyContent = "space-between";
            const permNote = document.createElement("span"); permNote.style.cssText = "font-size:0.72rem;color:var(--text-muted);";
            permNote.textContent = roomsAllowSelfSwitch ? "Members can switch freely" : "Only host transfers members";
            const permBtn = document.createElement("button"); permBtn.className = "secondary"; permBtn.style.cssText = "padding:0.18rem 0.48rem;font-size:0.7rem;";
            permBtn.textContent = roomsAllowSelfSwitch ? "🔓 Free Switch" : "🔒 Host Only";
            permBtn.onclick = () => sendSignal({ type: "set_rooms_allow_switch", allow: !roomsAllowSelfSwitch });
            permRow.appendChild(permNote); permRow.appendChild(permBtn);
            hub.appendChild(permRow);
          }
        }
        frag.appendChild(hub);
      }

      if (strictHost && requireRegistration) {
        const regBox = document.createElement("div"); regBox.className = "rooms-hub-box";
        const regHdr = document.createElement("div"); regHdr.className = "p-section-title"; regHdr.style.marginTop = "0";
        regHdr.innerHTML = `<span>📝 Registrations</span><button type="button" class="secondary view-regs-btn" style="padding:0.18rem 0.48rem;font-size:0.7rem;">View List</button>`;
        const regListWrap = document.createElement("div"); regListWrap.className = "meeting-sub hidden";
        regHdr.querySelector(".view-regs-btn").onclick = async () => {
          if (!regListWrap.classList.contains("hidden")) { regListWrap.classList.add("hidden"); return; }
          regListWrap.textContent = "Loading..."; regListWrap.classList.remove("hidden");
          try {
            const hk = localStorage.getItem(`vc_host_key_${currentRoomId}`) || sessionStorage.getItem(`vc_host_key_${currentRoomId}`) || "";
            const res = await fetch(`/api/meetings/${encodeURIComponent(currentRoomId)}/registrations`, { headers: { "X-Host-Key": hk } });
            if (!res.ok) { regListWrap.textContent = "Could not load registrations."; return; }
            const regs = await res.json();
            regListWrap.innerHTML = regs.length ? regs.map(r => `<div>• <b>${escapeHtml(r.name)}</b> (${escapeHtml(r.email)})${r.note ? ` — ${escapeHtml(r.note)}` : ""}</div>`).join("") : "No registrations yet.";
          } catch { regListWrap.textContent = "Could not load registrations."; }
        };
        regBox.appendChild(regHdr); regBox.appendChild(regListWrap);
        frag.appendChild(regBox);
      }

      const shareReqEntries = Object.values(pendingScreenRequests);
      if (isHost && shareReqEntries.length > 0) {
        const reqHeader = document.createElement("div"); reqHeader.className = "p-section-title"; reqHeader.innerHTML = `<span>🖥️ Screen Share Requests (${shareReqEntries.length})</span>`;
        frag.appendChild(reqHeader);
        for (const req of shareReqEntries) {
          if (filter && !req.name.toLowerCase().includes(filter)) continue;
          const row = document.createElement("div"); row.className = "participant-row"; row.style.borderColor = "#8ab4f8";
          const left = document.createElement("div"); left.className = "participant-left";
          const av = document.createElement("div"); av.className = "avatar-circle small"; renderAvatarCircle(av, getAvatarSrc(req.id), req.name);
          const nw = document.createElement("div"); nw.className = "participant-name-wrap";
          nw.innerHTML = `<span class="participant-name">${escapeHtml(req.name)}</span><span class="participant-tags"><span class="mini-tag" style="background:#1a73e8;color:#fff;">Wants to Share</span></span>`;
          left.appendChild(av); left.appendChild(nw);
          const right = document.createElement("div"); right.className = "participant-right";
          right.innerHTML = `<button class="active p-allow-share" style="padding:0.28rem 0.55rem;font-size:0.75rem;">Allow</button><button class="danger p-deny-share" style="padding:0.28rem 0.55rem;font-size:0.75rem;">Deny</button>`;
          right.querySelector(".p-allow-share").onclick = () => sendScreenDecision(req.id, true);
          right.querySelector(".p-deny-share").onclick = () => sendScreenDecision(req.id, false);
          row.appendChild(left); row.appendChild(right); frag.appendChild(row);
        }
      }

      const waitingEntries = Object.values(waitingUsers), effectiveWaiting = isHost ? waitingEntries.length : waitingCount;
      if (effectiveWaiting > 0) {
        const waitHeader = document.createElement("div"); waitHeader.className = "p-section-title"; waitHeader.innerHTML = `<span>⏳ Joining / Waiting Room (${effectiveWaiting})</span>`;
        if (isHost && waitingEntries.length > 0) {
          const allWrap = document.createElement("div"); allWrap.className = "row"; allWrap.style.gap = "4px";
          let allRoomSel = null;
          if (numRoomsInMeeting > 1) {
            allRoomSel = document.createElement("select");
            allRoomSel.className = "transfer-select";
            allRoomSel.title = "Choose room for Admit All";
            for (let r = 0; r < numRoomsInMeeting; r++) {
              const opt = document.createElement("option");
              opt.value = String(r);
              opt.textContent = r === 0 ? "🏠 Main" : `🚪 R${r}`;
              allRoomSel.appendChild(opt);
            }
            allWrap.appendChild(allRoomSel);
          }
          const admitAllBtn = document.createElement("button"); admitAllBtn.className = "active"; admitAllBtn.style.cssText = "padding: 0.2rem 0.55rem; font-size: 0.72rem;"; admitAllBtn.textContent = `Admit All (${waitingEntries.length})`;
          admitAllBtn.onclick = () => {
            const destSub = Number(allRoomSel?.value || 0);
            waitingEntries.forEach(u => document.getElementById(`wait-${u.id}`)?.remove());
            waitingUsers = {}; waitingCount = 0;
            sendSignal({ type: "admit_all", sub_room: destSub });
            renderParticipantsList();
          };
          allWrap.appendChild(admitAllBtn);
          waitHeader.appendChild(allWrap);
        }
        frag.appendChild(waitHeader);
        if (isHost) {
          let shownWait = 0;
          for (const u of waitingEntries) {
            if (filter && !u.name.toLowerCase().includes(filter)) continue;
            if (shownWait++ >= 60) break;
            const row = document.createElement("div"); row.className = "participant-row"; row.style.borderColor = "#fbbc04";
            const left = document.createElement("div"); left.className = "participant-left";
            const av = document.createElement("div"); av.className = "avatar-circle small"; renderAvatarCircle(av, getAvatarSrc(u.id, u.avatar_v), u.name);
            const nw = document.createElement("div"); nw.className = "participant-name-wrap";
            nw.innerHTML = `<span class="participant-name">${escapeHtml(u.name)}</span><span class="participant-tags"><span class="mini-tag" style="background:#b45309;color:#fff;">Waiting</span></span>`;
            left.appendChild(av); left.appendChild(nw);
            const right = document.createElement("div"); right.className = "participant-right";
            let rowRoomSel = null;
            if (numRoomsInMeeting > 1) {
              rowRoomSel = document.createElement("select");
              rowRoomSel.className = "transfer-select";
              rowRoomSel.title = `Choose room for ${u.name} before admitting`;
              for (let r = 0; r < numRoomsInMeeting; r++) {
                const opt = document.createElement("option");
                opt.value = String(r);
                opt.textContent = r === 0 ? "🏠 Main" : `🚪 R${r}`;
                rowRoomSel.appendChild(opt);
              }
              right.appendChild(rowRoomSel);
            }
            const admitBtn = document.createElement("button"); admitBtn.className = "active p-admit-btn"; admitBtn.style.cssText = "padding:0.28rem 0.55rem;font-size:0.75rem;"; admitBtn.textContent = "Admit";
            const denyBtn = document.createElement("button"); denyBtn.className = "danger p-decline-btn"; denyBtn.style.cssText = "padding:0.28rem 0.55rem;font-size:0.75rem;"; denyBtn.textContent = "✕";
            admitBtn.onclick = () => {
              const destSub = Number(rowRoomSel?.value || 0);
              delete waitingUsers[u.id];
              document.getElementById(`wait-${u.id}`)?.remove();
              sendSignal({ type: "join_decision", target: u.id, approved: true, sub_room: destSub });
              renderParticipantsList();
            };
            denyBtn.onclick = () => {
              delete waitingUsers[u.id];
              document.getElementById(`wait-${u.id}`)?.remove();
              sendSignal({ type: "join_decision", target: u.id, approved: false });
              renderParticipantsList();
            };
            right.appendChild(admitBtn); right.appendChild(denyBtn);
            row.appendChild(left); row.appendChild(right); frag.appendChild(row);
          }
        } else {
          const infoBox = document.createElement("div"); infoBox.className = "waiting-banner-box";
          infoBox.textContent = `${effectiveWaiting} participant(s) are currently in the waiting room waiting for host approval.`;
          frag.appendChild(infoBox);
        }
      }

      const speakingSet = new Set(lkSpeakingIds); if (localMicSpeaking && micEnabled) speakingSet.add("local");
      const allParticipants = [];
      const seenPids = new Set();
      const pushMember = (id, name, subRoomVal) => {
        if (!id || seenPids.has(id)) return;
        seenPids.add(id);
        const isSelf = id === clientId;
        const inSameRoom = Number(subRoomVal) === currentSubRoom;
        const s = isSelf ? { mic: micEnabled, cam: camEnabled } : (inSameRoom ? getRemoteMediaStatus(id) : { mic: false, cam: false });
        const isPanelist = panelistIds.has(id);
        allParticipants.push({
          id, name, isSelf, subRoom: Number(subRoomVal || 0), inSameRoom,
          isHost: id === currentHostId,
          isPanelist,
          isPresenting: isSelf ? isSharingScreen : (inSameRoom && id === activeSharer),
          mic: s.mic, cam: s.cam,
          speaking: inSameRoom && speakingSet.has(isSelf ? "local" : id)
        });
      };

      pushMember(clientId, getDisplayName(), currentSubRoom);
      for (const m of Object.values(allMeetingMembers)) {
        if (m.id !== clientId) pushMember(m.id, m.name || `User ${m.id}`, m.sub_room ?? 0);
      }
      for (const [id, name] of Object.entries(peerNames)) {
        pushMember(id, name, currentSubRoom);
      }

      const filteredParticipants = allParticipants.filter(p => !filter || p.name.toLowerCase().includes(filter) || getSubRoomLabel(p.subRoom).toLowerCase().includes(filter));
      filteredParticipants.sort((a, b) => {
        const score = (x) => (x.inSameRoom ? 500 : 0) + (x.isSelf ? 100 : 0) + (x.isHost ? 80 : 0) + (x.isPanelist ? 60 : 0) + (x.isPresenting ? 30 : 0) + (x.speaking ? 20 : 0) + (x.mic ? 10 : 0) + (x.cam ? 5 : 0);
        return score(b) - score(a);
      });

      const inHeader = document.createElement("div"); inHeader.className = "p-section-title";
      inHeader.innerHTML = `<span>${numRoomsInMeeting > 1 ? `All Members (${totalInLink})` : `In Meeting (${totalInLink})`}</span>`;
      if (strictHost) {
        const muteAllBtn = document.createElement("button"); muteAllBtn.className = "danger"; muteAllBtn.style.cssText = "padding: 0.2rem 0.55rem; font-size: 0.72rem;"; muteAllBtn.textContent = "🔇 Mute All";
        muteAllBtn.onclick = () => { sendSignal({ type: "host_mute_all" }); showNoticeBanner("🔇 Muted all members in this room.", "", 2500); };
        inHeader.appendChild(muteAllBtn);
      }
      frag.appendChild(inHeader);

      let renderedCount = 0;
      for (const p of filteredParticipants) {
        if (renderedCount >= MAX_PARTICIPANT_ROWS) break;
        renderedCount++;
        const row = document.createElement("div"); row.className = `participant-row${p.speaking ? " speaking" : ""}`; row.dataset.pid = p.id;
        const left = document.createElement("div"); left.className = "participant-left";
        const av = document.createElement("div"); av.className = "avatar-circle small"; renderAvatarCircle(av, getAvatarSrc(p.isSelf ? "local" : p.id), p.name);
        const tags = [];
        if (p.isSelf) tags.push(`<span class="mini-tag">You</span>`);
        if (p.isHost) tags.push(`<span class="mini-tag host">Host</span>`);
        else if (sessionFormat === "webinar") tags.push(p.isPanelist ? `<span class="mini-tag panelist">Panelist</span>` : `<span class="mini-tag attendee">Attendee</span>`);
        if (numRoomsInMeeting > 1) tags.push(`<span class="mini-tag room-tag">${escapeHtml(getSubRoomLabel(p.subRoom))}</span>`);
        if (p.isPresenting) tags.push(`<span class="mini-tag screen">Presenting</span>`);
        const nw = document.createElement("div"); nw.className = "participant-name-wrap";
        nw.innerHTML = `<span class="participant-name">${escapeHtml(p.name)}</span>${tags.length ? `<div class="participant-tags">${tags.join("")}</div>` : ""}`;
        left.appendChild(av); left.appendChild(nw);
        const right = document.createElement("div"); right.className = "participant-right";
        if (p.inSameRoom && (sessionFormat !== "webinar" || p.isHost || p.isPanelist)) {
          if (!p.isSelf && strictHost) {
            const micIconBtn = document.createElement("button");
            micIconBtn.type = "button";
            micIconBtn.className = "p-mic-icon-btn";
            micIconBtn.textContent = p.mic ? "🎤" : "🔇";
            micIconBtn.title = p.mic ? `Mute ${p.name}'s microphone` : `Tap to notify ${p.name} to turn on microphone`;
            micIconBtn.onclick = () => {
              if (p.mic) hostMuteMember(p.id, p.name);
              else hostRequestUnmuteMember(p.id, p.name);
            };
            right.appendChild(micIconBtn);
            const camSpan = document.createElement("span");
            camSpan.textContent = p.cam ? "📷" : "🚫";
            right.appendChild(camSpan);
          } else {
            right.innerHTML = `<span>${p.mic ? "🎤" : "🔇"}</span><span>${p.cam ? "📷" : "🚫"}</span>`;
          }
        }

        if (strictHost && numRoomsInMeeting > 1) {
          const sel = document.createElement("select");
          sel.className = "transfer-select";
          sel.title = `Transfer ${p.name} to another room`;
          for (let r = 0; r < numRoomsInMeeting; r++) {
            const opt = document.createElement("option");
            opt.value = String(r);
            opt.textContent = r === 0 ? "🏠 Main" : `🚪 Room ${r}`;
            if (r === p.subRoom) opt.selected = true;
            sel.appendChild(opt);
          }
          sel.onchange = () => {
            const dest = Number(sel.value);
            if (p.isSelf) switchToSubRoom(dest);
            else hostTransferMember(p.id, dest, p.name);
          };
          right.appendChild(sel);
        }

        if (!p.isSelf) {
          if (strictHost && sessionFormat === "webinar") {
            const roleBtn = document.createElement("button");
            roleBtn.className = p.isPanelist ? "secondary" : "active";
            roleBtn.style.cssText = "padding:0.25rem 0.5rem; font-size:0.72rem;";
            roleBtn.textContent = p.isPanelist ? "👁️ Demote" : "🎙️ Panelist";
            roleBtn.title = p.isPanelist ? `Demote ${p.name} to view-only Attendee` : `Promote ${p.name} to Panelist (can speak & share video)`;
            roleBtn.onclick = () => hostSetWebinarRole(p.id, p.isPanelist ? "attendee" : "panelist", p.name);
            right.appendChild(roleBtn);
          }
          if (strictHost && p.inSameRoom && (sessionFormat !== "webinar" || p.isPanelist)) {
            const muteBtn = document.createElement("button");
            muteBtn.className = p.mic ? "danger" : "warning";
            muteBtn.style.cssText = "padding:0.25rem 0.5rem; font-size:0.75rem;";
            muteBtn.textContent = p.mic ? "🔇" : "Ask Unmute";
            muteBtn.title = p.mic ? `Mute ${p.name}'s microphone` : `Tap to notify ${p.name} to turn on microphone`;
            muteBtn.onclick = () => {
              if (p.mic) hostMuteMember(p.id, p.name);
              else hostRequestUnmuteMember(p.id, p.name);
            };
            right.appendChild(muteBtn);
          }
          if (strictHost) {
            const kickBtn = document.createElement("button");
            kickBtn.className = "danger"; kickBtn.style.cssText = "padding:0.25rem 0.5rem; font-size:0.75rem;";
            kickBtn.textContent = "🚫"; kickBtn.title = `Kick ${p.name} out of this meeting`;
            kickBtn.onclick = () => requestKickMember(p.id, p.name);
            right.appendChild(kickBtn);
          }
          if (p.inSameRoom) {
            const dmBtn = document.createElement("button"); dmBtn.className = "secondary"; dmBtn.style.cssText = "padding:0.25rem 0.5rem; font-size:0.75rem;"; dmBtn.textContent = "DM";
            dmBtn.onclick = () => { participantsPanel.classList.add("hidden"); qaPanel.classList.add("hidden"); chatPanel.classList.remove("hidden"); dmSearch.value = p.name; refreshDmDropdown(); dmTarget.value = p.id; switchChatTab("private"); chatInput.focus(); };
            right.appendChild(dmBtn);
          }
        }
        row.appendChild(left); row.appendChild(right); frag.appendChild(row);
      }
      if (isLargeMemberCap || totalInLink > renderedCount) {
        const moreNote = document.createElement("div"); moreNote.className = "meeting-sub"; moreNote.style.cssText = "text-align:center;padding:0.5rem;";
        moreNote.textContent = `Showing Host, Panelists & ${renderedCount} recent of ${totalInLink} participants (lightweight large-room mode).`;
        frag.appendChild(moreNote);
      }
      participantsList.appendChild(frag);
    }

    participantSearch.addEventListener("input", renderParticipantsList);
    toggleParticipantsBtn.onclick = () => {
      const opening = participantsPanel.classList.contains("hidden");
      participantsPanel.classList.toggle("hidden", !opening);
      if (opening) { chatPanel.classList.add("hidden"); qaPanel.classList.add("hidden"); controlsDock.classList.remove("more-open"); micPopover.classList.add("hidden"); syncPeersFromLiveKit(); renderParticipantsList(); }
      updateUnreadBadges();
    };
    closeParticipantsBtn.onclick = () => { participantsPanel.classList.add("hidden"); };
    closeChatBtn.onclick = () => { chatPanel.classList.add("hidden"); chatPanel.classList.remove("channels-open"); emojiPicker.classList.add("hidden"); updateUnreadBadges(); };
    discordCloseChatBtn.onclick = () => closeChatBtn.click();
    discordExpandBtn.onclick = () => {
      const expanded = chatPanel.classList.toggle("discord-expanded");
      discordExpandBtn.textContent = expanded ? "⤡" : "⤢";
    };
    discordChannelsToggle.onclick = (e) => { e.stopPropagation(); chatPanel.classList.toggle("channels-open"); };
    discordChGeneral.onclick = () => { switchChatTab("public"); chatPanel.classList.remove("channels-open"); };
    function openRecordingPlayer(title, url) { playerTitle.textContent = title; playerVideo.src = url; playerModal.classList.remove("hidden"); }
    playerCloseBtn.onclick = () => { playerVideo.pause(); playerVideo.removeAttribute("src"); playerVideo.load(); playerModal.classList.add("hidden"); };
    function openImageLightbox(title, url, downloadUrl) {
      imgLightboxTitle.textContent = title || "Image"; imgLightboxImg.src = url;
      imgLightboxDownload.href = downloadUrl || url; imgLightboxDownload.download = title || "image.png";
      imgLightbox.classList.remove("hidden");
    }
    imgLightboxClose.onclick = () => { imgLightboxImg.removeAttribute("src"); imgLightbox.classList.add("hidden"); };
    imgLightbox.onclick = (e) => { if (e.target === imgLightbox) imgLightboxClose.click(); };

    /* --- Screen Share Fullscreen, iPhone/Android/Desktop Zoom --- */
    function isScreenFullscreen() {
      const fsEl = document.fullscreenElement || document.webkitFullscreenElement;
      return fsEl === screenStage || fsEl === screenStageVideo || screenStage.classList.contains("ios-fullscreen");
    }
    function applyHighQualityScreenShare() {
      if (!activeScreenPublication) return;
      try {
        activeScreenPublication.setVideoQuality?.(LivekitClient.VideoQuality.HIGH);
        const dpr = window.devicePixelRatio || 1;
        activeScreenPublication.setVideoDimensions?.({ width: isScreenFullscreen() ? Math.max(1920, Math.round(window.screen.width * dpr)) : 1920, height: isScreenFullscreen() ? Math.max(1080, Math.round(window.screen.height * dpr)) : 1080 });
      } catch {}
    }
    function syncScreenStageSize() {
      if (screenStage.classList.contains("hidden") || screenStageVideo.classList.contains("hidden")) return;
      const vw = screenStageVideo.videoWidth || 16, vh = screenStageVideo.videoHeight || 9;
      const availW = Math.max(240, screenVideoWrap.clientWidth || (screenStage.clientWidth - 24) || (window.innerWidth - 40));
      const fallbackH = Math.round(window.innerHeight * (window.innerWidth <= 900 ? 0.45 : 0.62));
      const availH = Math.max(180, screenVideoWrap.clientHeight || fallbackH);
      const fit = Math.min(availW / vw, availH / vh);
      const dispW = Math.max(160, Math.floor(vw * fit)), dispH = Math.max(90, Math.floor(vh * fit));
      screenZoomStage.style.width = `${dispW}px`;
      screenZoomStage.style.height = `${dispH}px`;
      applyScreenZoom();
    }
    screenStageVideo.addEventListener("loadedmetadata", syncScreenStageSize);
    screenStageVideo.addEventListener("resize", syncScreenStageSize);
    if (typeof ResizeObserver !== "undefined") {
      new ResizeObserver(() => {
        if (!screenStage.classList.contains("hidden") && !screenStageVideo.classList.contains("hidden")) syncScreenStageSize();
      }).observe(screenVideoWrap);
    }
    window.addEventListener("resize", () => {
      if (!screenStage.classList.contains("hidden") && !screenStageVideo.classList.contains("hidden")) syncScreenStageSize();
    });

    async function toggleScreenFullscreen() {
      if (screenStageVideo.classList.contains("hidden")) return;
      const canNativeFs = Boolean(screenStage.requestFullscreen || screenStage.webkitRequestFullscreen);
      if (canNativeFs) {
        try {
          if (!isScreenFullscreen()) {
            if (screenStage.requestFullscreen) await screenStage.requestFullscreen();
            else if (screenStage.webkitRequestFullscreen) await screenStage.webkitRequestFullscreen();
          } else {
            if (document.exitFullscreen) await document.exitFullscreen();
            else if (document.webkitExitFullscreen) await document.webkitExitFullscreen();
          }
          return;
        } catch {}
      }
      screenStage.classList.toggle("ios-fullscreen");
      onFullscreenChange();
    }
    async function exitScreenFullscreenIfActive() {
      const wasIosFs = screenStage.classList.contains("ios-fullscreen");
      screenStage.classList.remove("ios-fullscreen");
      const fsEl = document.fullscreenElement || document.webkitFullscreenElement;
      if (fsEl === screenStage || fsEl === screenStageVideo) {
        try { if (document.exitFullscreen) await document.exitFullscreen(); else if (document.webkitExitFullscreen) await document.webkitExitFullscreen(); } catch {}
      } else if (wasIosFs) {
        onFullscreenChange();
      }
    }
    function onFullscreenChange() {
      screenFullscreenBtn.textContent = isScreenFullscreen() ? "✕ Exit Fullscreen" : "⛶ Fullscreen";
      applyHighQualityScreenShare();
      requestAnimationFrame(syncScreenStageSize);
      wbFullscreenBtn.textContent = (document.fullscreenElement || document.webkitFullscreenElement) === whiteboardStage ? "✕ Exit" : "⛶ Fullscreen";
    }
    screenFullscreenBtn.onclick = toggleScreenFullscreen;
    document.addEventListener("fullscreenchange", onFullscreenChange);
    document.addEventListener("webkitfullscreenchange", onFullscreenChange);

    function clampScreenPan() {
      if (screenZoomScale <= 1.01) { screenZoomTx = 0; screenZoomTy = 0; return; }
      const wrapRect = screenVideoWrap.getBoundingClientRect();
      const stageW = screenZoomStage.offsetWidth || wrapRect.width;
      const stageH = screenZoomStage.offsetHeight || wrapRect.height;
      const maxX = Math.max(0, (stageW * screenZoomScale - wrapRect.width) / 2);
      const maxY = Math.max(0, (stageH * screenZoomScale - wrapRect.height) / 2);
      screenZoomTx = Math.max(-maxX, Math.min(maxX, screenZoomTx));
      screenZoomTy = Math.max(-maxY, Math.min(maxY, screenZoomTy));
    }
    function applyScreenZoom() {
      clampScreenPan();
      const tf = screenZoomScale > 1.01 ? `translate3d(${screenZoomTx}px, ${screenZoomTy}px, 0) scale(${screenZoomScale})` : "";
      screenZoomStage.style.transform = tf;
      screenZoomStage.style.webkitTransform = tf;
      screenZoomResetBtn.textContent = `🔍 ${screenZoomScale.toFixed(1)}x`;
      const showZoomBtns = !screenStageVideo.classList.contains("hidden");
      screenZoomOutBtn.classList.toggle("hidden", !showZoomBtns);
      screenZoomResetBtn.classList.toggle("hidden", !showZoomBtns);
      screenZoomInBtn.classList.toggle("hidden", !showZoomBtns);
      screenZoomOutBtn.disabled = screenZoomScale <= 1.02;
      screenZoomInBtn.disabled = screenZoomScale >= 3.98;
      screenVideoWrap.style.cursor = screenZoomScale > 1.02 ? "grab" : "default";
    }
    function resetScreenZoom() { screenZoomScale = 1; screenZoomTx = 0; screenZoomTy = 0; applyScreenZoom(); }
    screenZoomResetBtn.onclick = resetScreenZoom;
    screenZoomInBtn.onclick = () => { screenZoomScale = Math.min(4, Number((screenZoomScale + 0.5).toFixed(2))); applyScreenZoom(); };
    screenZoomOutBtn.onclick = () => { screenZoomScale = Math.max(1, Number((screenZoomScale - 0.5).toFixed(2))); applyScreenZoom(); };
    screenVideoWrap.ondblclick = () => {
      if (screenStageVideo.classList.contains("hidden")) return;
      if (screenZoomScale > 1.05) resetScreenZoom(); else { screenZoomScale = 2.2; applyScreenZoom(); }
    };
    screenVideoWrap.addEventListener("wheel", (e) => {
      if (screenStageVideo.classList.contains("hidden")) return;
      if (e.ctrlKey || e.metaKey || screenZoomScale > 1.02) {
        e.preventDefault();
        const delta = e.deltaY < 0 ? 0.2 : -0.2;
        screenZoomScale = Math.max(1, Math.min(4, Number((screenZoomScale + delta).toFixed(2))));
        applyScreenZoom();
      }
    }, { passive: false });

    let sPinchStartDist = 0, sPinchStartScale = 1, sGestureStartScale = 1, sPinchUsingTouch = false;
    let sPanStartX = 0, sPanStartY = 0, sPanOrigTx = 0, sPanOrigTy = 0, sLastTapAt = 0, sMousePanning = false;
    screenVideoWrap.addEventListener("touchstart", (e) => {
      if (screenStageVideo.classList.contains("hidden")) return;
      if (e.touches.length === 2) {
        e.preventDefault();
        sPinchUsingTouch = true;
        sPinchStartDist = Math.hypot(e.touches[0].clientX - e.touches[1].clientX, e.touches[0].clientY - e.touches[1].clientY) || 1;
        sPinchStartScale = screenZoomScale;
      } else if (e.touches.length === 1) {
        const now = Date.now();
        if (now - sLastTapAt < 280) { e.preventDefault(); sLastTapAt = 0; if (screenZoomScale > 1.05) resetScreenZoom(); else { screenZoomScale = 2.2; applyScreenZoom(); } return; }
        sLastTapAt = now;
        if (screenZoomScale > 1.02) { sPanStartX = e.touches[0].clientX; sPanStartY = e.touches[0].clientY; sPanOrigTx = screenZoomTx; sPanOrigTy = screenZoomTy; }
      }
    }, { passive: false });
    screenVideoWrap.addEventListener("touchmove", (e) => {
      if (screenStageVideo.classList.contains("hidden")) return;
      if (e.touches.length === 2) {
        e.preventDefault();
        sPinchUsingTouch = true;
        const dist = Math.hypot(e.touches[0].clientX - e.touches[1].clientX, e.touches[0].clientY - e.touches[1].clientY);
        screenZoomScale = Math.max(1, Math.min(4, sPinchStartScale * (dist / sPinchStartDist)));
        applyScreenZoom();
      } else if (e.touches.length === 1 && screenZoomScale > 1.02) {
        e.preventDefault();
        screenZoomTx = sPanOrigTx + (e.touches[0].clientX - sPanStartX);
        screenZoomTy = sPanOrigTy + (e.touches[0].clientY - sPanStartY);
        applyScreenZoom();
      }
    }, { passive: false });
    screenVideoWrap.addEventListener("touchend", (e) => {
      if (e.touches.length < 2) sPinchUsingTouch = false;
      if (e.touches.length === 1 && screenZoomScale > 1.02) {
        sPanStartX = e.touches[0].clientX; sPanStartY = e.touches[0].clientY; sPanOrigTx = screenZoomTx; sPanOrigTy = screenZoomTy;
      }
    }, { passive: true });
    screenVideoWrap.addEventListener("gesturestart", (e) => {
      if (screenStageVideo.classList.contains("hidden")) return;
      e.preventDefault();
      sGestureStartScale = screenZoomScale;
    }, { passive: false });
    screenVideoWrap.addEventListener("gesturechange", (e) => {
      if (screenStageVideo.classList.contains("hidden")) return;
      e.preventDefault();
      if (!sPinchUsingTouch && typeof e.scale === "number") {
        screenZoomScale = Math.max(1, Math.min(4, sGestureStartScale * e.scale));
        applyScreenZoom();
      }
    }, { passive: false });
    screenVideoWrap.addEventListener("gestureend", (e) => {
      if (!screenStageVideo.classList.contains("hidden")) e.preventDefault();
    }, { passive: false });
    screenVideoWrap.addEventListener("mousedown", (e) => {
      if (e.button !== 0 || screenStageVideo.classList.contains("hidden") || screenZoomScale <= 1.02) return;
      sMousePanning = true; sPanStartX = e.clientX; sPanStartY = e.clientY; sPanOrigTx = screenZoomTx; sPanOrigTy = screenZoomTy;
      screenVideoWrap.style.cursor = "grabbing";
    });
    window.addEventListener("mousemove", (e) => {
      if (!sMousePanning) return;
      screenZoomTx = sPanOrigTx + (e.clientX - sPanStartX); screenZoomTy = sPanOrigTy + (e.clientY - sPanStartY);
      applyScreenZoom();
    });
    window.addEventListener("mouseup", () => {
      if (!sMousePanning) return; sMousePanning = false; applyScreenZoom();
    });
    function showNoticeBanner(text, variant = "", durationMs = 4500) {
      while (bannerContainer.children.length > 5) bannerContainer.firstElementChild?.remove();
      const card = document.createElement("div"); card.className = `banner-card ${variant}`;
      card.innerHTML = `<span class="banner-text">${escapeHtml(text)}</span>`; bannerContainer.appendChild(card);
      if (durationMs > 0) setTimeout(() => card.remove(), durationMs);
      return card;
    }
    function showWaitingUserBanner(user) {
      if (bannerContainer.children.length > 6) return;
      document.getElementById(`wait-${user.id}`)?.remove();
      const card = document.createElement("div"); card.id = `wait-${user.id}`; card.className = "banner-card waiting-req";
      const textSpan = document.createElement("span"); textSpan.className = "banner-text";
      const avatarEl = document.createElement("div"); avatarEl.className = "avatar-circle small"; renderAvatarCircle(avatarEl, getAvatarSrc(user.id, user.avatar_v), user.name);
      const labelEl = document.createElement("span"); labelEl.innerHTML = `<b>${escapeHtml(user.name)}</b> is in the waiting room`;
      textSpan.appendChild(avatarEl); textSpan.appendChild(labelEl);
      const actions = document.createElement("div"); actions.className = "row"; actions.style.flexShrink = "0";
      let roomSel = null;
      if (numRoomsInMeeting > 1) {
        roomSel = document.createElement("select");
        roomSel.className = "transfer-select";
        roomSel.style.cssText = "background:#1e293b;color:#fff;border-color:#fbbc04;";
        roomSel.title = `Choose room for ${user.name}`;
        for (let r = 0; r < numRoomsInMeeting; r++) {
          const opt = document.createElement("option");
          opt.value = String(r);
          opt.textContent = r === 0 ? "🏠 Main" : `🚪 Room ${r}`;
          roomSel.appendChild(opt);
        }
        actions.appendChild(roomSel);
      }
      const admitBtn = document.createElement("button"); admitBtn.className = "active admit-btn"; admitBtn.style.padding = "0.4rem 0.7rem"; admitBtn.textContent = "Admit";
      const denyBtn = document.createElement("button"); denyBtn.className = "danger deny-btn"; denyBtn.style.padding = "0.4rem 0.7rem"; denyBtn.textContent = "Decline";
      admitBtn.onclick = () => {
        const destSub = Number(roomSel?.value || 0);
        delete waitingUsers[user.id];
        sendSignal({ type: "join_decision", target: user.id, approved: true, sub_room: destSub });
        card.remove();
        scheduleParticipantsRender();
      };
      denyBtn.onclick = () => {
        delete waitingUsers[user.id];
        sendSignal({ type: "join_decision", target: user.id, approved: false });
        card.remove();
        scheduleParticipantsRender();
      };
      actions.appendChild(admitBtn); actions.appendChild(denyBtn);
      card.appendChild(textSpan); card.appendChild(actions); bannerContainer.appendChild(card);
    }
    function showHostRequestBanner(requesterId, requesterName) {
      document.getElementById(`req-${requesterId}`)?.remove();
      const card = document.createElement("div"); card.id = `req-${requesterId}`; card.className = "banner-card";
      card.innerHTML = `<span class="banner-text">🔔 <b>${escapeHtml(requesterName)}</b> wants to share their screen</span><div class="row" style="flex-shrink:0;"><button class="active allow-btn" style="padding:0.4rem 0.7rem;">Allow</button><button class="danger deny-btn" style="padding:0.4rem 0.7rem;">Deny</button></div>`;
      card.querySelector(".allow-btn").onclick = () => sendScreenDecision(requesterId, true);
      card.querySelector(".deny-btn").onclick = () => sendScreenDecision(requesterId, false);
      bannerContainer.appendChild(card);
    }
    function showApprovedBanner() {
      document.getElementById("approved-banner")?.remove();
      const card = document.createElement("div"); card.id = "approved-banner"; card.className = "banner-card approved";
      card.innerHTML = `<span class="banner-text">✅ Host approved your screen share!</span><div class="row" style="flex-shrink:0;"><button class="active start-approved-btn" style="padding:0.4rem 0.75rem;">Share Now</button><button class="secondary dismiss-btn" style="padding:0.4rem 0.6rem;">✕</button></div>`;
      card.querySelector(".start-approved-btn").onclick = async () => { card.remove(); await launchDisplayMedia(); };
      card.querySelector(".dismiss-btn").onclick = () => card.remove();
      bannerContainer.appendChild(card);
    }
    let recAudioSyncTimer = null, recVideoTrack = null, recCtx = null;

    function attachAudioTrackToRecorder(mediaStreamTrack) {
      if (!isRecordingLocally || !recAudioCtx || !recAudioDest || !mediaStreamTrack || recConnectedTrackIds.has(mediaStreamTrack.id)) return;
      try {
        recAudioCtx.createMediaStreamSource(new MediaStream([mediaStreamTrack])).connect(recAudioDest);
        recConnectedTrackIds.add(mediaStreamTrack.id);
      } catch {}
    }

    function syncAllAudioToRecorder() {
      if (!isRecordingLocally) return;
      const fallbackMic = micEnabled
        ? (voiceFxDest?.stream?.getAudioTracks?.()[0] || rawMicStream?.getAudioTracks?.()[0])
        : null;

      if (!lkRoom) {
        if (fallbackMic) attachAudioTrackToRecorder(fallbackMic);
        return;
      }

      const lm = lkRoom.localParticipant.getTrackPublication(LivekitClient.Track.Source.Microphone);
      if (lm?.track?.mediaStreamTrack) {
        attachAudioTrackToRecorder(lm.track.mediaStreamTrack);
      } else if (fallbackMic) {
        attachAudioTrackToRecorder(fallbackMic);
      }

      const lsa = lkRoom.localParticipant.getTrackPublication(LivekitClient.Track.Source.ScreenShareAudio);
      if (lsa?.track?.mediaStreamTrack) attachAudioTrackToRecorder(lsa.track.mediaStreamTrack);

      for (const p of lkRoom.remoteParticipants.values()) {
        for (const pub of p.trackPublications.values()) {
          if (pub.isSubscribed && pub.track?.kind === LivekitClient.Track.Kind.Audio && pub.track.mediaStreamTrack) {
            attachAudioTrackToRecorder(pub.track.mediaStreamTrack);
          }
        }
      }
    }

    function drawRecorderTile(ctx, tile, rx, ry, rw, rh, bgSurf, textMuted) {
      if (rw <= 4 || rh <= 4) return;
      const isSpeaking = tile.classList.contains("speaking");

      ctx.save();
      drawRoundedRectPath(ctx, rx, ry, rw, rh, 12);
      ctx.clip();
      ctx.fillStyle = bgSurf;
      ctx.fillRect(rx, ry, rw, rh);

      const vid = tile.querySelector("video"), ph = tile.querySelector(".placeholder");
      if (vid && ph && ph.classList.contains("hidden") && vid.readyState >= 2 && vid.videoWidth > 0) {
        drawCovered(ctx, vid, rx, ry, rw, rh);
      } else {
        const avImg = ph?.querySelector(".avatar-circle img");
        const avText = ph?.querySelector(".avatar-circle")?.textContent?.trim() || "U";
        const phText = ph?.querySelector(".ph-text")?.textContent?.trim() || "Camera Off";

        if (avImg && avImg.complete && avImg.naturalWidth > 0) {
          const sq = Math.min(rw * 0.92, rh * 0.88);
          drawCovered(ctx, avImg, rx + (rw - sq) / 2, ry + (rh - sq) / 2, sq, sq);
          ctx.font = "500 11px system-ui, sans-serif";
          const pw = ctx.measureText(phText).width + 14;
          ctx.fillStyle = "rgba(0, 0, 0, 0.45)";
          drawRoundedRectPath(ctx, rx + rw - pw - 10, ry + rh - 27, pw, 20, 6);
          ctx.fill();
          ctx.fillStyle = "rgba(255, 255, 255, 0.88)";
          ctx.textAlign = "center";
          ctx.textBaseline = "middle";
          ctx.fillText(phText, rx + rw - pw / 2 - 10, ry + rh - 17);
        } else {
          const rad = Math.min(48, Math.max(18, Math.min(rw, rh) * 0.18));
          const cx = rx + rw / 2, cy = ry + rh / 2 - 10;
          ctx.save();
          ctx.beginPath();
          ctx.arc(cx, cy, rad, 0, Math.PI * 2);
          ctx.clip();
          ctx.fillStyle = "#1a73e8";
          ctx.fillRect(cx - rad, cy - rad, rad * 2, rad * 2);
          ctx.fillStyle = "#ffffff";
          ctx.font = `700 ${Math.round(rad * 0.68)}px system-ui, sans-serif`;
          ctx.textAlign = "center";
          ctx.textBaseline = "middle";
          ctx.fillText(avText.slice(0, 2).toUpperCase(), cx, cy);
          ctx.restore();
          ctx.beginPath();
          ctx.arc(cx, cy, rad, 0, Math.PI * 2);
          ctx.lineWidth = 2;
          ctx.strokeStyle = isSpeaking ? "#8ab4f8" : "rgba(138, 180, 248, 0.7)";
          ctx.stroke();

          ctx.fillStyle = textMuted;
          ctx.font = "500 11px system-ui, sans-serif";
          ctx.textAlign = "center";
          ctx.textBaseline = "top";
          ctx.fillText(phText, cx, cy + rad + 6);
        }
      }

      const labelText = tile.querySelector(".label")?.textContent?.trim() || "";
      if (labelText) {
        ctx.font = "500 12px system-ui, sans-serif";
        const tw = Math.min(rw - 20, ctx.measureText(labelText).width + 16);
        ctx.fillStyle = "rgba(0, 0, 0, 0.48)";
        drawRoundedRectPath(ctx, rx + 8, ry + rh - 26, tw, 20, 6);
        ctx.fill();
        ctx.fillStyle = "#ffffff";
        ctx.textAlign = "left";
        ctx.textBaseline = "middle";
        ctx.fillText(labelText, rx + 16, ry + rh - 16, Math.max(20, tw - 16));
      }

      const tileReact = tile.querySelector(".tile-reaction")?.textContent?.trim();
      if (tileReact) {
        ctx.font = "22px system-ui, sans-serif";
        ctx.textAlign = "left";
        ctx.textBaseline = "top";
        ctx.fillText(tileReact, rx + 10, ry + 8);
      }
      ctx.restore();

      drawRoundedRectPath(ctx, rx, ry, rw, rh, 12);
      ctx.lineWidth = isSpeaking ? 3 : 1;
      ctx.strokeStyle = isSpeaking ? "#8ab4f8" : "transparent";
      ctx.stroke();
    }

    let recRafId = null, recLastFrameAt = 0, recThemeColors = { bgPage: "#202124", bgSurf: "#3c4043", textMuted: "#9aa0a6" };

    function drawRecorderCaption(ctx, w, yBottom) {
      if (captionBar.classList.contains("hidden")) return;
      const capMsg = `${captionSpeaker.textContent} ${captionText.textContent}`.trim();
      if (!capMsg) return;
      const cw = Math.min(w - 80, 780), cx = (w - cw) / 2, cy = yBottom - 40;
      ctx.fillStyle = "rgba(32, 33, 36, 0.9)";
      drawRoundedRectPath(ctx, cx, cy, cw, 32, 10);
      ctx.fill();
      ctx.fillStyle = "#ffffff";
      ctx.font = "500 14px system-ui, sans-serif";
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText(capMsg, cx + cw / 2, cy + 16, cw - 20);
    }

    function drawRecorderTileStrip(ctx, w, bgSurf, textMuted) {
      const stripTiles = Array.from(videoGrid.querySelectorAll(".video-tile")).slice(0, 6);
      if (stripTiles.length === 0) return;
      const gap = 12;
      const tileW = Math.min(252, Math.floor((w - 32 - (stripTiles.length - 1) * gap) / stripTiles.length));
      const tileH = Math.min(142, Math.round((tileW * 9) / 16));
      const totalStripW = stripTiles.length * tileW + (stripTiles.length - 1) * gap;
      const startX = Math.round((w - totalStripW) / 2);
      const ty = 564 + Math.round((144 - tileH) / 2);
      for (let i = 0; i < stripTiles.length; i++) {
        drawRecorderTile(ctx, stripTiles[i], startX + i * (tileW + gap), ty, tileW, tileH, bgSurf, textMuted);
      }
    }

    function drawRecorderFrame(ctx) {
      const w = recCanvas.width, h = recCanvas.height;
      const { bgPage, bgSurf, textMuted } = recThemeColors;
      ctx.fillStyle = bgPage;
      ctx.fillRect(0, 0, w, h);

      const activeScreenVid =
        (isSharingScreen && localScreenMirrorVideo && localScreenMirrorVideo.readyState >= 2 && localScreenMirrorVideo.videoWidth > 0)
          ? localScreenMirrorVideo
          : ((!screenStage.classList.contains("hidden") && !screenStageVideo.classList.contains("hidden") && screenStageVideo.readyState >= 2 && screenStageVideo.videoWidth > 0)
              ? screenStageVideo
              : null);

      if (activeScreenVid) {
        const sx = 12, sy = 10, swBox = w - 24, shBox = 546;
        ctx.save();
        drawRoundedRectPath(ctx, sx, sy, swBox, shBox, 14);
        ctx.clip();
        ctx.fillStyle = "#17181b";
        ctx.fillRect(sx, sy, swBox, shBox);
        ctx.fillStyle = "#8ab4f8";
        ctx.font = "600 13px system-ui, sans-serif";
        ctx.textAlign = "left";
        ctx.textBaseline = "top";
        const sLabel = isSharingScreen ? `🖥️ ${getDisplayName()} (Host Screen Share)` : (screenStageLabel.textContent || "Screen Share");
        ctx.fillText(sLabel, sx + 14, sy + 8, swBox - 28);
        drawContained(ctx, activeScreenVid, sx + 8, sy + 28, swBox - 16, shBox - 34);
        ctx.restore();
        drawRecorderTileStrip(ctx, w, bgSurf, textMuted);
        drawRecorderCaption(ctx, w, sy + shBox);
        return;
      }

      if (wbOpen && !whiteboardStage.classList.contains("hidden")) {
        const sx = 12, sy = 10, swBox = w - 24, shBox = 546;
        ctx.save();
        drawRoundedRectPath(ctx, sx, sy, swBox, shBox, 14);
        ctx.clip();
        ctx.fillStyle = "#ffffff";
        ctx.fillRect(sx, sy, swBox, shBox);
        drawContained(ctx, wbCanvas, sx + 6, sy + 6, swBox - 12, shBox - 12);
        ctx.restore();
        drawRecorderTileStrip(ctx, w, bgSurf, textMuted);
        drawRecorderCaption(ctx, w, sy + shBox);
        return;
      }

      const tiles = Array.from(videoGrid.querySelectorAll(".video-tile"));
      const n = Math.max(1, tiles.length);
      const cols = n <= 1 ? 1 : (n <= 4 ? 2 : (n <= 9 ? 3 : 4));
      const rows = Math.ceil(n / cols);
      const gap = 12, padX = 20, padY = 16;
      const availW = w - padX * 2, availH = h - padY * 2;
      const cellW = (availW - (cols - 1) * gap) / cols;
      const cellH = (availH - (rows - 1) * gap) / rows;
      const tileW = Math.floor(Math.min(cellW, (cellH * 16) / 9));
      const tileH = Math.floor((tileW * 9) / 16);
      const gridW = cols * tileW + (cols - 1) * gap;
      const gridH = rows * tileH + (rows - 1) * gap;
      const ox = Math.round((w - gridW) / 2), oy = Math.round((h - gridH) / 2);

      for (let i = 0; i < tiles.length; i++) {
        const rIdx = Math.floor(i / cols), cIdx = i % cols;
        const rx = ox + cIdx * (tileW + gap), ry = oy + rIdx * (tileH + gap);
        drawRecorderTile(ctx, tiles[i], rx, ry, tileW, tileH, bgSurf, textMuted);
      }
      drawRecorderCaption(ctx, w, h - 18);
    }

    function fixWebmSeekable(rawBlob, durationMs) {
      return new Promise((resolve) => {
        let done = false;
        const finish = (b) => { if (!done) { done = true; resolve(b || rawBlob); } };
        const timer = setTimeout(() => finish(rawBlob), 1500);
        if (typeof ysFixWebmDuration === "function") {
          try {
            ysFixWebmDuration(rawBlob, durationMs, (b) => { clearTimeout(timer); finish(b || rawBlob); }, { logger: false });
            return;
          } catch {}
        }
        clearTimeout(timer);
        finish(rawBlob);
      });
    }

    async function startHostRecording() {
      if (!isHost || currentHostId !== clientId) { showNoticeBanner("🔒 Only the meeting host can record this meeting.", "denied", 3500); return; }
      if (isRecordingLocally) return;
      const saveRoomId = currentRoomId || "meeting";
      try {
        recCanvas = document.createElement("canvas");
        recCanvas.width = 1280;
        recCanvas.height = 720;
        recCtx = recCanvas.getContext("2d", { alpha: false, desynchronized: true });
        const cs = getComputedStyle(document.documentElement);
        recThemeColors = {
          bgPage: cs.getPropertyValue("--bg-page").trim() || "#202124",
          bgSurf: cs.getPropertyValue("--bg-surface").trim() || "#3c4043",
          textMuted: cs.getPropertyValue("--text-muted").trim() || "#9aa0a6"
        };

        recAudioCtx = new (window.AudioContext || window.webkitAudioContext)({ latencyHint: "interactive" });
        if (recAudioCtx.state === "suspended") await recAudioCtx.resume();
        recAudioDest = recAudioCtx.createMediaStreamDestination();
        recSilentOsc = recAudioCtx.createOscillator();
        const sg = recAudioCtx.createGain();
        sg.gain.value = 0.0001;
        recSilentOsc.connect(sg);
        sg.connect(recAudioDest);
        recSilentOsc.start();

        isRecordingLocally = true;
        recConnectedTrackIds = new Set();
        syncAllAudioToRecorder();
        recAudioSyncTimer = setInterval(syncAllAudioToRecorder, 1000);

        const canvasStream = recCanvas.captureStream(25);
        recVideoTrack = canvasStream.getVideoTracks()[0] || null;
        recLastFrameAt = 0;
        drawRecorderFrame(recCtx);

        const stepRecRaf = (ts) => {
          if (!isRecordingLocally || !recCtx) { recRafId = null; return; }
          if (!document.hidden && (ts - recLastFrameAt >= 38)) {
            recLastFrameAt = ts;
            drawRecorderFrame(recCtx);
          }
          recRafId = requestAnimationFrame(stepRecRaf);
        };
        recRafId = requestAnimationFrame(stepRecRaf);

        try {
          const workerCode = `let t=null; self.onmessage=(e)=>{ if(e.data==="start"){clearInterval(t);t=setInterval(()=>self.postMessage(0),40);} else if(e.data==="stop"){clearInterval(t);t=null;} };`;
          recWorkerUrl = URL.createObjectURL(new Blob([workerCode], { type: "application/javascript" }));
          recWorker = new Worker(recWorkerUrl);
          recWorker.onmessage = () => { if (document.hidden && isRecordingLocally && recCtx) drawRecorderFrame(recCtx); };
          recWorker.postMessage("start");
        } catch {
          recDrawTimer = setInterval(() => { if (document.hidden && isRecordingLocally && recCtx) drawRecorderFrame(recCtx); }, 40);
        }

        const combinedStream = new MediaStream([...canvasStream.getVideoTracks(), ...recAudioDest.stream.getAudioTracks()]);
        const codecCandidates = [
          "video/mp4;codecs=avc1.42E01E,mp4a.40.2",
          "video/mp4;codecs=avc1,mp4a.40.2",
          "video/mp4;codecs=h264,aac",
          "video/mp4",
          "video/webm;codecs=vp8,opus",
          "video/webm;codecs=vp9,opus",
          "video/webm"
        ];
        let mimeType = "";
        for (const c of codecCandidates) {
          if (MediaRecorder.isTypeSupported(c)) { mimeType = c; break; }
        }
        const isNativeMp4 = mimeType.includes("mp4");
        recordedChunks = [];
        try {
          mediaRecorder = mimeType
            ? new MediaRecorder(combinedStream, { mimeType, videoBitsPerSecond: 2_500_000, audioBitsPerSecond: 128_000 })
            : new MediaRecorder(combinedStream);
        } catch {
          mediaRecorder = new MediaRecorder(combinedStream);
        }

        mediaRecorder.ondataavailable = (e) => {
          if (e.data && e.data.size > 0) recordedChunks.push(e.data);
        };

        const activeRecorder = mediaRecorder;
        recStopPromise = new Promise((resolve) => {
          activeRecorder.onstop = async () => {
            const totalDurationMs = Math.max(500, Date.now() - recStartTime);
            clearInterval(recAudioSyncTimer); recAudioSyncTimer = null;
            if (typeof recRafId !== "undefined" && recRafId) { cancelAnimationFrame(recRafId); recRafId = null; }
            if (recWorker) { recWorker.postMessage("stop"); recWorker.terminate(); recWorker = null; }
            if (recWorkerUrl) { URL.revokeObjectURL(recWorkerUrl); recWorkerUrl = null; }
            if (recDrawTimer) { clearInterval(recDrawTimer); recDrawTimer = null; }
            canvasStream.getTracks().forEach(t => t.stop());
            recVideoTrack = null; recCtx = null;
            if (recSilentOsc) { try { recSilentOsc.stop(); } catch {} recSilentOsc = null; }
            if (recAudioCtx) { recAudioCtx.close().catch(() => {}); recAudioCtx = null; }
            recAudioDest = null; recConnectedTrackIds.clear();

            if (recordedChunks.length === 0) {
              showNoticeBanner("⚠️ Recording stopped but captured 0 bytes.", "denied", 4500);
              resolve();
              return;
            }

            const actualMime = activeRecorder?.mimeType || mimeType || (isNativeMp4 ? "video/mp4" : "video/webm");
            const actualIsMp4 = actualMime.includes("mp4");
            const rawBlob = new Blob(recordedChunks, { type: actualMime });
            recordedChunks = [];

            const finalBlob = actualIsMp4 ? rawBlob : await fixWebmSeekable(rawBlob, totalDurationMs);
            const ext = actualIsMp4 ? "mp4" : "webm";
            const dlName = `meeting-${saveRoomId}-${new Date().toISOString().replace(/[:.]/g, "-").slice(0, 19)}.${ext}`;

            const dlHref = URL.createObjectURL(finalBlob);
            const triggerRecSave = () => {
              const a = document.createElement("a");
              a.href = dlHref;
              a.download = dlName;
              document.body.appendChild(a);
              a.click();
              a.remove();
            };
            triggerRecSave();

            const savedBanner = showNoticeBanner(`💾 Recording saved (${dlName})!`, "approved", 12000);
            const saveAgainBtn = document.createElement("button");
            saveAgainBtn.type = "button";
            saveAgainBtn.className = "secondary";
            saveAgainBtn.style.padding = "0.3rem 0.65rem";
            saveAgainBtn.textContent = "⬇️ Save Again";
            saveAgainBtn.onclick = triggerRecSave;
            savedBanner.appendChild(saveAgainBtn);
            setTimeout(() => URL.revokeObjectURL(dlHref), 60000);

            try {
              const hk = localStorage.getItem(`vc_host_key_${saveRoomId}`) || sessionStorage.getItem(`vc_host_key_${saveRoomId}`) || "";
              const resp = await fetch(`/api/recordings/${encodeURIComponent(saveRoomId)}`, {
                method: "POST",
                headers: { "Content-Type": actualMime, "X-Rec-Ext": ext, "X-Host-Key": hk },
                body: finalBlob
              });
              if (resp.ok && isMainHostServer) loadRecordings();
            } catch {}

            resolve();
          };
        });

        recStartTime = Date.now();
        mediaRecorder.start(1000);
        isMeetingRecording = true;
        sendSignal({ type: "recording_started" });
        updateRecordingUI(true, getDisplayName());
        updateControlButtons();
        showNoticeBanner(`🔴 Recording started (${isNativeMp4 ? "MP4" : "HD Video"})...`, "approved", 2500);
      } catch (err) {
        isRecordingLocally = false;
        if (typeof recRafId !== "undefined" && recRafId) { cancelAnimationFrame(recRafId); recRafId = null; }
        clearInterval(recAudioSyncTimer); recAudioSyncTimer = null;
        showNoticeBanner(`❌ Could not start recording: ${err.message}`, "denied");
      }
    }

    async function stopHostRecording(notifyServer = true) {
      if (!isRecordingLocally) return;
      isRecordingLocally = false;
      isMeetingRecording = false;
      if (notifyServer) sendSignal({ type: "recording_stopped" });
      updateRecordingUI(false);
      updateControlButtons();
      const elapsed = Date.now() - recStartTime;
      if (elapsed < 450) await new Promise(r => setTimeout(r, 450 - elapsed));
      if (recCtx) drawRecorderFrame(recCtx);
      if (mediaRecorder && mediaRecorder.state !== "inactive") {
        try { mediaRecorder.requestData(); } catch {}
        await new Promise(r => setTimeout(r, 150));
        try { mediaRecorder.stop(); } catch {}
        if (recStopPromise) {
          await Promise.race([recStopPromise, new Promise(r => setTimeout(r, 4000))]);
        }
      }
      mediaRecorder = null;
      recStopPromise = null;
    }

    function drawContained(ctx, sourceEl, dx, dy, dw, dh) {
      const vw = sourceEl.videoWidth || sourceEl.width, vh = sourceEl.videoHeight || sourceEl.height;
      if (!vw || !vh) return null;
      const scale = Math.min(dw / vw, dh / vh), w = vw * scale, h = vh * scale, x = dx + (dw - w) / 2, y = dy + (dh - h) / 2;
      ctx.drawImage(sourceEl, x, y, w, h);
      return { x, y, w, h };
    }

    function updateRecordingUI(recording, byName = "Host") {
      isMeetingRecording = recording; recordingPill.classList.toggle("hidden", !recording);
      recordingPill.textContent = "● REC"; recordingPill.title = recording ? `Recording by ${byName}` : "";
    }
    function displayCaption(speaker, text) {
      if (!captionsEnabled) return;
      captionBar.classList.remove("hidden"); captionSpeaker.textContent = speaker ? `${speaker}:` : ""; captionText.textContent = text;
      clearTimeout(captionClearTimer);
      captionClearTimer = setTimeout(() => { if (captionsEnabled) { captionSpeaker.textContent = ""; captionText.textContent = whisperReady ? "AI Captions listening..." : (micEnabled ? "Listening for speech..." : "Speaker Only: listening to participants..."); } }, 5000);
    }
    function downsampleTo16k(float32Array, inputSampleRate) {
      if (inputSampleRate === 16000) return float32Array;
      const ratio = inputSampleRate / 16000, newLength = Math.max(1, Math.round(float32Array.length / ratio)), result = new Float32Array(newLength);
      for (let i = 0; i < newLength; i++) { const pos = i * ratio, idx = Math.floor(pos), frac = pos - idx; result[i] = (float32Array[idx] || 0) + ((float32Array[Math.min(idx + 1, float32Array.length - 1)] || float32Array[idx] || 0) - (float32Array[idx] || 0)) * frac; }
      return result;
    }
    function syncWhisperAudioTracks() {
      if (!whisperAudioCtx || !whisperProcessor) return;
      const desired = new Map();
      if (lkRoom && micEnabled) { const lm = lkRoom.localParticipant.getTrackPublication(LivekitClient.Track.Source.Microphone); if (lm?.track?.mediaStreamTrack && !speechRecognition) desired.set(lm.track.mediaStreamTrack.id, lm.track.mediaStreamTrack); }
      if (lkRoom) { for (const p of lkRoom.remoteParticipants.values()) { for (const pub of p.trackPublications.values()) { if (pub.isSubscribed && pub.track?.kind === LivekitClient.Track.Kind.Audio && pub.track.mediaStreamTrack) desired.set(pub.track.mediaStreamTrack.id, pub.track.mediaStreamTrack); } } }
      for (const [tid, node] of whisperSources.entries()) { if (!desired.has(tid)) { try { node.disconnect(); } catch {} whisperSources.delete(tid); } }
      for (const [tid, track] of desired.entries()) { if (!whisperSources.has(tid)) { try { const src = whisperAudioCtx.createMediaStreamSource(new MediaStream([track])); src.connect(whisperProcessor); whisperSources.set(tid, src); } catch {} } }
    }
    function getActiveSpeakerLabelForWhisper() {
      if (micEnabled && localMicSpeaking && !speechRecognition) return `${getDisplayName()} (You)`;
      for (const id of lkSpeakingIds) { if (id !== "local" && peerNames[id]) return peerNames[id]; }
      if (lastActiveSpeakerTileId && lastActiveSpeakerTileId !== "local" && peerNames[lastActiveSpeakerTileId]) return peerNames[lastActiveSpeakerTileId];
      return Object.values(peerNames)[0] || (micEnabled ? `${getDisplayName()} (You)` : "Participant");
    }
    function cleanWhisperTranscript(text) {
      const t = (text || "").trim();
      if (!t || /^(\[.*\]|\(.*\))$/.test(t) || /^(you|thank you\.?|thanks for watching!?|\.+|,+)$/i.test(t)) return "";
      return t;
    }
    function startWhisperCaptions() {
      if (!captionsEnabled || whisperAudioCtx) return;
      displayCaption("", "⏳ Loading AI Captions (first time ~40MB, cached after)...");
      try {
        const AudioCtx = window.AudioContext || window.webkitAudioContext; whisperAudioCtx = new AudioCtx({ sampleRate: 16000 });
        if (whisperAudioCtx.state === "suspended") whisperAudioCtx.resume().catch(() => {});
        whisperProcessor = whisperAudioCtx.createScriptProcessor(4096, 1, 1);
        whisperSilentGain = whisperAudioCtx.createGain(); whisperSilentGain.gain.value = 0;
        whisperProcessor.connect(whisperSilentGain); whisperSilentGain.connect(whisperAudioCtx.destination);
        if (!whisperWorker) {
          const workerScript = `
            import { pipeline, env } from "https://cdn.jsdelivr.net/npm/@huggingface/transformers@3.5.1";
            env.allowLocalModels = false; let transcriber = null;
            async function init() {
              try {
                try { transcriber = await pipeline("automatic-speech-recognition", "Xenova/whisper-tiny.en", { dtype: "q8" }); }
                catch { transcriber = await pipeline("automatic-speech-recognition", "Xenova/whisper-tiny.en"); }
                self.postMessage({ type: "ready" });
              } catch (err) { self.postMessage({ type: "error", message: err?.message || String(err) }); }
            }
            self.onmessage = async (e) => {
              if (e.data.type === "init") await init();
              else if (e.data.type === "transcribe" && transcriber) {
                try { const res = await transcriber(e.data.audio, { language: "english", task: "transcribe" }); self.postMessage({ type: "result", text: res?.text || "", speaker: e.data.speaker }); }
                catch { self.postMessage({ type: "done" }); }
              }
            };
          `;
          whisperWorkerUrl = URL.createObjectURL(new Blob([workerScript], { type: "application/javascript" }));
          whisperWorker = new Worker(whisperWorkerUrl, { type: "module" });
          whisperWorker.onmessage = (e) => {
            const msg = e.data;
            if (msg.type === "ready") { whisperReady = true; if (captionsEnabled) displayCaption("", "✅ AI Captions Ready (listening to speech...)"); }
            else if (msg.type === "error") { whisperReady = false; whisperBusy = false; if (captionsEnabled) displayCaption("", `⚠️ AI Captions unavailable (${msg.message}).`); }
            else if (msg.type === "result") {
              whisperBusy = false; const clean = cleanWhisperTranscript(msg.text);
              if (clean && captionsEnabled) {
                displayCaption(msg.speaker || "Speaker", clean);
                if (micEnabled && !speechRecognition && msg.speaker?.includes("(You)")) sendRoomData({ type: "caption", text: clean, is_final: true });
              }
            } else if (msg.type === "done") whisperBusy = false;
          };
          whisperWorker.postMessage({ type: "init" });
        }
        whisperBuffers = []; whisperSampleCount = 0; whisperVoiceFrames = 0;
        whisperProcessor.onaudioprocess = (ev) => {
          if (!captionsEnabled || !whisperReady) return;
          const input = ev.inputBuffer.getChannelData(0); let sumSq = 0; for (let i = 0; i < input.length; i++) sumSq += input[i] * input[i];
          if (Math.sqrt(sumSq / input.length) > 0.012) { whisperVoiceFrames++; whisperActiveSpeakerLabel = getActiveSpeakerLabelForWhisper(); }
          if (whisperVoiceFrames > 0) {
            const down = downsampleTo16k(new Float32Array(input), whisperAudioCtx.sampleRate);
            whisperBuffers.push(down); whisperSampleCount += down.length;
            if (whisperSampleCount >= 16000 * 2.5) {
              if (!whisperBusy && whisperVoiceFrames >= 2) {
                const merged = new Float32Array(whisperSampleCount); let off = 0; for (const b of whisperBuffers) { merged.set(b, off); off += b.length; }
                whisperBusy = true; whisperWorker.postMessage({ type: "transcribe", audio: merged, speaker: whisperActiveSpeakerLabel }, [merged.buffer]);
              }
              whisperBuffers = []; whisperSampleCount = 0; whisperVoiceFrames = 0;
            }
          }
        };
        syncWhisperAudioTracks();
      } catch { displayCaption("", "⚠️ Could not initialize audio captions in this browser."); }
    }
    function stopWhisperCaptions() {
      for (const s of whisperSources.values()) { try { s.disconnect(); } catch {} }
      whisperSources.clear();
      if (whisperProcessor) { whisperProcessor.onaudioprocess = null; try { whisperProcessor.disconnect(); } catch {} whisperProcessor = null; }
      if (whisperSilentGain) { try { whisperSilentGain.disconnect(); } catch {} whisperSilentGain = null; }
      if (whisperAudioCtx) { whisperAudioCtx.close().catch(() => {}); whisperAudioCtx = null; }
      whisperBuffers = []; whisperSampleCount = 0; whisperVoiceFrames = 0; whisperBusy = false;
    }
    function startSpeechRecognition() {
      if (!captionsEnabled) return;
      if (!micEnabled) { startWhisperCaptions(); return; }
      const SpeechRec = window.SpeechRecognition || window.webkitSpeechRecognition;
      if (!SpeechRec) { startWhisperCaptions(); return; }
      if (speechRecognition) return;
      const rec = new SpeechRec(); rec.continuous = true; rec.interimResults = true; rec.lang = navigator.language || "en-US";
      rec.onresult = (event) => {
        const res = event.results[event.results.length - 1], transcript = res[0].transcript.trim();
        if (!transcript) return;
        displayCaption(`${getDisplayName()} (You)`, transcript);
        const now = Date.now();
        if (res.isFinal || now - lastCaptionSentAt > 350) { lastCaptionSentAt = now; sendRoomData({ type: "caption", text: transcript, is_final: res.isFinal }); }
      };
      rec.onerror = (e) => { if (e.error === "network" || e.error === "service-not-allowed") { stopSpeechRecognition(); startWhisperCaptions(); } else if (e.error === "not-allowed") stopSpeechRecognition(); };
      rec.onend = () => { speechRecognition = null; if (captionsEnabled && micEnabled && hasJoinedRoom && !whisperAudioCtx) setTimeout(() => startSpeechRecognition(), 300); };
      try { rec.start(); speechRecognition = rec; startWhisperCaptions(); } catch { startWhisperCaptions(); }
    }
    function stopSpeechRecognition() { if (speechRecognition) { const r = speechRecognition; speechRecognition = null; try { r.onend = null; r.stop(); } catch {} } }
    function toggleAutoCaptions() {
      captionsEnabled = !captionsEnabled;
      if (captionsEnabled) { captionBar.classList.remove("hidden"); captionSpeaker.textContent = ""; captionText.textContent = "Starting Live Captions..."; startSpeechRecognition(); }
      else { stopSpeechRecognition(); stopWhisperCaptions(); clearTimeout(captionClearTimer); captionBar.classList.add("hidden"); }
      updateControlButtons();
    }
    ccBtn.onclick = () => { toggleAutoCaptions(); controlsDock.classList.remove("more-open"); };
    async function loadRecordings() {
      if (!isMainHostServer) return;
      try {
        const res = await fetch("/api/recordings"); if (!res.ok) return;
        const recs = await res.json(); recordingList.innerHTML = "";
        if (recs.length === 0) { recordingList.innerHTML = `<div class="meeting-sub">No recordings saved yet.</div>`; return; }
        for (const r of recs) {
          const item = document.createElement("div"); item.className = "meeting-item";
          item.innerHTML = `<div class="meeting-meta"><span class="meeting-title">🎬 ${escapeHtml(r.filename)}</span><span class="meeting-sub">${r.size_mb} MB</span></div><div class="row"><button class="secondary watch-rec-btn">Watch</button><a class="btn-link" href="${escapeHtml(r.url)}?download=1" download="${escapeHtml(r.filename)}">Download</a></div>`;
          item.querySelector(".watch-rec-btn").onclick = () => openRecordingPlayer(r.filename, r.url);
          recordingList.appendChild(item);
        }
      } catch { recordingList.innerHTML = `<div class="meeting-sub">Could not load recordings.</div>`; }
    }
    function buildSavedPermsSummary(m) {
      const parts = [];
      parts.push(m.require_join_approval ? "Waiting Room" : "Direct Join");
      parts.push(m.require_screen_approval ? "Screen Approval" : "Screen Open");
      parts.push(m.allow_voice_changer === false ? "Voice FX Off" : "Voice FX On");
      if (m.chat_view_mode === "discord") parts.push("🎮 Discord Chat");
      if (m.record_meeting) parts.push("Auto-Record");
      if (m.entry_bell_enabled === false) parts.push("Bell Off");
      return parts.join(" • ");
    }
    async function loadMeetings() {
      if (!currentUser) return;
      try {
        const res = await fetch("/api/meetings?include_deleted=1"); if (!res.ok) return;
        const data = await res.json();
        const meetings = Array.isArray(data) ? data : (data.meetings || []);
        const deleted = Array.isArray(data) ? [] : (data.deleted || []);

        meetingList.innerHTML = "";
        if (meetings.length === 0) {
          meetingList.innerHTML = `<div class="meeting-sub">No saved meeting links yet. Create an Instant or Scheduled meeting above!</div>`;
        } else {
          for (const m of meetings) {
            const item = document.createElement("div");
            item.className = `meeting-item${m.is_expired ? " is-expired" : ""}`;
            const link = getMeetingUrl(m.id);
            const rCount = Number(m.num_rooms || 1);
            const fmt = m.session_format || "regular";
            const fmtLabel = FORMAT_LABELS[fmt] || "Regular Meeting";
            const cap = Number(m.max_participants || 100);
            const recTxt = (m.recurrence && m.recurrence !== "none") ? ` • 🔁 ${m.recurrence}` : "";
            const regTxt = m.require_registration ? ` • 📝 Reg (${Number(m.registration_count || 0)})` : "";
            const pmiTxt = m.is_pmi ? " • 🔑 PMI" : "";
            const expClass = m.is_expired ? "expired" : ((m.status_label || "").includes("Instant") ? "warn" : "valid");
            const expLabel = m.status_label || (m.is_expired ? "Expired" : "Active");
            const permsSummary = buildSavedPermsSummary(m);

            item.innerHTML = `<div class="meeting-meta"><span class="meeting-title">${escapeHtml(m.title)} <span class="format-badge ${escapeHtml(fmt)}">${escapeHtml(fmtLabel)}</span> <span class="exp-badge ${expClass}">${escapeHtml(expLabel)}</span></span><span class="meeting-sub">Code: <b>${escapeHtml(m.id)}</b> • ${escapeHtml(formatDateTime(m.scheduled_at))}${recTxt} • 👥 Max ${cap} • 🚪 ${rCount} Room${rCount > 1 ? "s" : ""} • ⏱️ ${escapeHtml(formatDurationLabel(m.duration_minutes))}${regTxt}${pmiTxt}</span><span class="meeting-sub">Permissions: ${escapeHtml(permsSummary)}</span></div><div class="row"><a class="btn-link secondary" href="/api/meetings/${encodeURIComponent(m.id)}/ics" download="${escapeHtml(m.id)}.ics">📅 .ics</a><button class="secondary copy-m-btn">Copy Link</button><button class="join-m-btn"${m.is_expired ? " disabled title=\"Link expired\"" : ""}>${m.is_expired ? "Expired" : (m.scheduled_at ? "Start / Join" : "Join")}</button><button class="danger del-m-btn">Delete</button></div>`;
            item.querySelector(".copy-m-btn").onclick = (e) => copyText(link, e.target);
            item.querySelector(".join-m-btn").onclick = () => {
              if (m.is_expired) return;
              history.pushState({}, "", `/room/${encodeURIComponent(m.id)}`);
              enterMeetingScreen(m.id, m.title);
            };
            item.querySelector(".del-m-btn").onclick = async () => {
              await fetch(`/api/meetings/${encodeURIComponent(m.id)}`, { method: "DELETE" });
              loadMeetings();
            };
            meetingList.appendChild(item);
          }
        }

        if (deletedMeetingsWrap && deletedMeetingList) {
          deletedMeetingsWrap.classList.toggle("hidden", deleted.length === 0);
          deletedMeetingList.innerHTML = "";
          for (const d of deleted) {
            const item = document.createElement("div");
            item.className = "meeting-item is-deleted";
            const fmt = d.session_format || "regular";
            const fmtLabel = FORMAT_LABELS[fmt] || "Regular Meeting";
            item.innerHTML = `<div class="meeting-meta"><span class="meeting-title">${escapeHtml(d.title)} <span class="format-badge ${escapeHtml(fmt)}">${escapeHtml(fmtLabel)}</span> <span class="exp-badge warn">🗑️ ${escapeHtml(d.status_label || "Deleted (Recoverable)")}</span></span><span class="meeting-sub">Code: <b>${escapeHtml(d.id)}</b> • Saved Permissions: ${escapeHtml(buildSavedPermsSummary(d))}</span></div><div class="row"><button class="active rec-m-btn">♻️ Recover</button><button class="danger perm-del-m-btn">Delete Forever</button></div>`;
            item.querySelector(".rec-m-btn").onclick = async () => {
              const r = await fetch(`/api/meetings/${encodeURIComponent(d.id)}/recover`, { method: "POST" });
              if (!r.ok) { alert("Could not recover meeting (7-day recovery window may have expired)."); }
              loadMeetings();
            };
            item.querySelector(".perm-del-m-btn").onclick = async () => {
              await fetch(`/api/meetings/${encodeURIComponent(d.id)}?permanent=1`, { method: "DELETE" });
              loadMeetings();
            };
            deletedMeetingList.appendChild(item);
          }
        }
      } catch { meetingList.innerHTML = `<div class="meeting-sub">Failed to load saved meeting links.</div>`; }
    }

    async function loadUserPmi() {
      if (!currentUser) { pmiBox?.classList.add("hidden"); return; }
      try {
        const res = await fetch("/api/pmi");
        if (!res.ok) return;
        const data = await res.json();
        userPmiCode = data.pmi_code || "";
        if (userPmiCode && pmiCodeText) {
          pmiCodeText.textContent = userPmiCode;
          pmiBox.classList.remove("hidden");
        }
      } catch {}
    }
    pmiCopyBtn?.addEventListener("click", (e) => { if (userPmiCode) copyText(getMeetingUrl(userPmiCode), e.currentTarget); });
    pmiRegenBtn?.addEventListener("click", async () => {
      try {
        const res = await fetch("/api/pmi/regenerate", { method: "POST" });
        if (!res.ok) return;
        const data = await res.json();
        userPmiCode = data.pmi_code || "";
        if (userPmiCode) {
          pmiCodeText.textContent = userPmiCode;
          showNoticeBanner(`🔑 New Personal Meeting ID generated: ${userPmiCode}`, "approved", 3000);
          loadMeetings();
        }
      } catch {}
    });

    function addEventSessionBuilderRow(defTitle = "", defSpeaker = "", defFormat = "webinar") {
      if (!eventSessionsBuilder) return;
      const row = document.createElement("div");
      row.className = "event-session-row";
      row.innerHTML = `<input type="text" class="es-title" placeholder="Session Title (e.g. Keynote Stage)" value="${escapeHtml(defTitle)}" /><input type="text" class="es-speaker" placeholder="Speaker / Host" value="${escapeHtml(defSpeaker)}" /><select class="es-format"><option value="webinar"${defFormat === "webinar" ? " selected" : ""}>🎙️ Webinar</option><option value="regular"${defFormat === "regular" ? " selected" : ""}>💬 Regular Meeting</option><option value="large"${defFormat === "large" ? " selected" : ""}>🏟️ Large Meeting</option></select><button type="button" class="danger es-rm" style="padding:0.42rem 0.65rem;" title="Remove session">✕</button>`;
      row.querySelector(".es-rm").onclick = () => { if (eventSessionsBuilder.children.length > 1) row.remove(); };
      eventSessionsBuilder.appendChild(row);
    }
    if (eventSessionsBuilder && eventSessionsBuilder.children.length === 0) {
      addEventSessionBuilderRow("Opening Keynote Stage", "Host", "webinar");
      addEventSessionBuilderRow("Interactive Q&A & Breakout Lounge", "Team", "regular");
    }
    addEventSessionRowBtn?.addEventListener("click", () => addEventSessionBuilderRow("", "", "webinar"));

    async function loadMyEvents() {
      if (!currentUser || !myEventsCard) return;
      try {
        const res = await fetch("/api/events");
        if (!res.ok) return;
        const evs = await res.json();
        myEventsCard.classList.toggle("hidden", evs.length === 0);
        eventsList.innerHTML = "";
        for (const ev of evs) {
          const item = document.createElement("div"); item.className = "meeting-item";
          const link = getEventUrl(ev.id);
          item.innerHTML = `<div class="meeting-meta"><span class="meeting-title">🎪 ${escapeHtml(ev.title)} <span class="format-badge event">${Number(ev.session_count || 0)} Sessions</span></span><span class="meeting-sub">Event ID: <b>${escapeHtml(ev.id)}</b> • ${escapeHtml(formatDateTime(ev.starts_at))}</span></div><div class="row"><button class="secondary copy-ev-btn">Copy Link</button><button class="active open-ev-btn">Open Hub</button><button class="danger del-ev-btn">Delete</button></div>`;
          item.querySelector(".copy-ev-btn").onclick = (e) => copyText(link, e.currentTarget);
          item.querySelector(".open-ev-btn").onclick = () => { history.pushState({}, "", `/event/${encodeURIComponent(ev.id)}`); checkUrlRoute(); };
          item.querySelector(".del-ev-btn").onclick = async () => { await fetch(`/api/events/${encodeURIComponent(ev.id)}`, { method: "DELETE" }); loadMyEvents(); };
          eventsList.appendChild(item);
        }
      } catch {}
    }
    refreshEventsBtn?.addEventListener("click", loadMyEvents);

    createEventBtn?.addEventListener("click", async () => {
      if (!currentUser) { updateLobbyForAuth("Please sign in first to create an Event Hub."); return; }
      const title = (eventTitleInput.value || "").trim() || "Fire-Hub Virtual Event";
      const startsAt = eventTimeInput.value ? new Date(eventTimeInput.value).toISOString() : null;
      const desc = (eventDescInput.value || "").trim();
      const sessions = Array.from(eventSessionsBuilder.querySelectorAll(".event-session-row")).map((row) => ({
        title: (row.querySelector(".es-title")?.value || "").trim() || "Session",
        speaker: (row.querySelector(".es-speaker")?.value || "").trim() || getDisplayName(),
        session_format: row.querySelector(".es-format")?.value || "webinar",
        starts_at: startsAt
      })).filter(s => s.title);
      if (sessions.length === 0) return alert("Add at least 1 session to your Event Hub.");
      const res = await fetch("/api/events", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ title, description: desc, host_name: getDisplayName(), starts_at: startsAt, sessions })
      });
      if (!res.ok) { alert("Could not create Event Hub."); return; }
      const ev = await res.json();
      const url = getEventUrl(ev.id);
      if (Array.isArray(ev.sessions)) {
        ev.sessions.forEach(s => { if (s.host_key) localStorage.setItem(`vc_host_key_${s.meeting_id}`, s.host_key); });
      }
      eventLinkBox.textContent = `Event Hub Created (${ev.sessions?.length || 0} sessions)! Link: ${url}`;
      openEventHubBtn.onclick = () => { history.pushState({}, "", `/event/${encodeURIComponent(ev.id)}`); checkUrlRoute(); };
      copyEventLinkBtn.onclick = (e) => copyText(url, e.currentTarget);
      eventCreateResult.classList.remove("hidden");
      eventTitleInput.value = ""; eventDescInput.value = "";
      loadMyEvents();
      loadMeetings();
    });

    eventHubBackBtn?.addEventListener("click", () => {
      history.pushState({}, "", "/");
      checkUrlRoute();
    });

    async function checkUrlForEvent(eventId) {
      currentEventId = eventId;
      directRoomCard.classList.add("hidden");
      lobbyHomeSections.classList.add("hidden");
      eventHubCard.classList.remove("hidden");
      eventHubTitle.textContent = "Loading Event Hub...";
      eventHubSessions.innerHTML = `<div class="meeting-sub">Loading sessions...</div>`;
      try {
        const res = await fetch(`/api/events/${encodeURIComponent(eventId)}`);
        if (!res.ok) {
          eventHubTitle.textContent = "Event Not Found";
          eventHubMeta.textContent = "";
          eventHubDesc.textContent = "This event hub does not exist or has been removed.";
          eventHubSessions.innerHTML = "";
          eventHubAddBox.classList.add("hidden");
          return;
        }
        const ev = await res.json();
        eventHubTitle.textContent = ev.title || "Event Hub";
        eventHubMeta.textContent = `Hosted by ${ev.host_name || "Host"} • ${formatDateTime(ev.starts_at)} • ${ev.sessions?.length || 0} Sessions`;
        eventHubDesc.textContent = ev.description || "";
        const evUrl = getEventUrl(ev.id);
        eventHubCopyBtn.onclick = (e) => copyText(evUrl, e.currentTarget);
        eventHubSessions.innerHTML = "";
        for (const s of (ev.sessions || [])) {
          const item = document.createElement("div"); item.className = "meeting-item";
          const fmt = s.session_format || "webinar";
          const sUrl = getMeetingUrl(s.meeting_id);
          item.innerHTML = `<div class="meeting-meta"><span class="meeting-title">${escapeHtml(s.title)} <span class="format-badge ${escapeHtml(fmt)}">${escapeHtml(FORMAT_LABELS[fmt] || fmt)}</span></span><span class="meeting-sub">Speaker: <b>${escapeHtml(s.speaker || "Host")}</b> • Room: ${escapeHtml(s.meeting_id)} • ${escapeHtml(formatDateTime(s.starts_at))}</span></div><div class="row"><button class="secondary copy-es-btn">Copy Link</button><button class="active join-es-btn">Join Session</button></div>`;
          item.querySelector(".copy-es-btn").onclick = (e) => copyText(sUrl, e.currentTarget);
          item.querySelector(".join-es-btn").onclick = () => { history.pushState({}, "", `/room/${encodeURIComponent(s.meeting_id)}`); enterMeetingScreen(s.meeting_id, s.title); };
          eventHubSessions.appendChild(item);
        }
        eventHubAddBox.classList.toggle("hidden", !ev.is_owner);
        hubAddBtn.onclick = async () => {
          const st = (hubAddTitle.value || "").trim() || "New Session";
          const sp = (hubAddSpeaker.value || "").trim() || getDisplayName();
          const sf = hubAddFormat.value || "webinar";
          const r = await fetch(`/api/events/${encodeURIComponent(ev.id)}/sessions`, {
            method: "POST",
            headers: { "Content-Type": "application/json" },
            body: JSON.stringify({ title: st, speaker: sp, session_format: sf, starts_at: ev.starts_at })
          });
          if (r.ok) {
            const added = await r.json();
            if (added.host_key) localStorage.setItem(`vc_host_key_${added.meeting_id}`, added.host_key);
            hubAddTitle.value = ""; hubAddSpeaker.value = "";
            checkUrlForEvent(ev.id);
          }
        };
      } catch {
        eventHubTitle.textContent = "Could not load Event Hub";
      }
    }
    function showAuthNotice(msg, isError = false) {
      authErrorBox.classList.add("hidden");
      authInfoBox.classList.add("hidden");
      if (!msg) return;
      const box = isError ? authErrorBox : authInfoBox;
      box.textContent = msg;
      box.classList.remove("hidden");
    }

    let initialAuthError = new URLSearchParams(location.search).get("auth_error") || "";
    if (initialAuthError) {
      try { history.replaceState({}, "", location.pathname); } catch {}
    }

    function updateLobbyForAuth(customNotice = "") {
      const loggedIn = Boolean(currentUser && currentUser.email);
      lobbyView.classList.toggle("is-auth-view", !loggedIn);
      const navActionBtn = document.getElementById("nav-action-btn");
      if (navActionBtn) navActionBtn.textContent = loggedIn ? "⚡ Start Meeting" : "Sign In";
      lobbyHeader.classList.toggle("auth-centered", !loggedIn);
      authCard.classList.toggle("hidden", loggedIn);
      userEmailBadge.classList.toggle("hidden", !loggedIn);
      logoutBtn.classList.toggle("hidden", !loggedIn);
      profileSetupBox.classList.toggle("hidden", !loggedIn);

      if (!loggedIn) {
        if (initialAuthError) {
          showAuthNotice(initialAuthError, true);
          initialAuthError = "";
        } else {
          showAuthNotice("");
        }
        directRoomCard.classList.add("hidden");
        eventHubCard.classList.add("hidden");
        lobbyHomeSections.classList.add("hidden");
        pmiBox?.classList.add("hidden");
        const isInviteUrl = /^\/(room|event)\/([^/?#]+)\/?$/.test(location.pathname);
        if (!isInviteUrl) {
          try {
            sessionStorage.removeItem("vc_oauth_active");
            sessionStorage.removeItem("vc_oauth_next");
          } catch {}
        }
        const subMsg = customNotice || (isInviteUrl ? "Please sign in to enter this meeting or event." : "");
        authSubtitle.textContent = subMsg;
        authSubtitle.classList.toggle("hidden", !subMsg);
        return;
      }

      try {
        const pendingActive = sessionStorage.getItem("vc_oauth_active") === "1";
        const pendingNext = sessionStorage.getItem("vc_oauth_next") || "";
        if (pendingActive && !/^\/(room|event)\/([^/?#]+)\/?$/.test(location.pathname) && /^\/(room|event)\/([^/?#]+)\/?$/.test(pendingNext)) {
          history.replaceState({}, "", pendingNext);
        }
        sessionStorage.removeItem("vc_oauth_active");
        sessionStorage.removeItem("vc_oauth_next");
      } catch {}

      userEmailBadge.textContent = `📧 ${currentUser.email}`;
      const prevEmail = localStorage.getItem("vc_last_email") || "";
      if (prevEmail !== currentUser.email) {
        localStorage.removeItem("vc_display_name");
        localStorage.removeItem("vc_avatar");
        localStorage.setItem("vc_last_email", currentUser.email);
        localAvatar = "";
        const freshName = (currentUser.name || currentUser.email.split("@")[0] || ("User-" + clientId.slice(0, 4))).trim();
        nameInput.value = freshName;
        localStorage.setItem("vc_display_name", freshName);
        renderAvatarPreviews();
      } else if (!localStorage.getItem("vc_display_name") && currentUser.name) {
        nameInput.value = currentUser.name;
        localStorage.setItem("vc_display_name", currentUser.name);
        renderAvatarPreviews();
      }
      loadUserPmi();
      loadMyEvents();
      checkOwnerAccess();
      checkUrlRoute();
    }

    async function checkAuthStatus() {
      try {
        const res = await fetch("/api/auth/me");
        if (res.ok) {
          const data = await res.json();
          currentUser = data.authenticated ? { email: data.email, name: data.name } : null;
        } else {
          currentUser = null;
        }
      } catch {
        currentUser = null;
      }
      updateLobbyForAuth();
    }

    document.querySelectorAll(".oauth-btn[data-provider]").forEach((btn) => {
      btn.onclick = async () => {
        const provider = btn.dataset.provider.toLowerCase();
        const inviteMatch = location.pathname.match(/^\/(room|event)\/([^/?#]+)\/?$/);
        const nextUrl = inviteMatch ? `/${inviteMatch[1]}/${encodeURIComponent(decodeURIComponent(inviteMatch[2]))}` : "/";
        try {
          if (inviteMatch) {
            sessionStorage.setItem("vc_oauth_next", nextUrl);
            sessionStorage.setItem("vc_oauth_active", "1");
          } else {
            sessionStorage.removeItem("vc_oauth_next");
            sessionStorage.removeItem("vc_oauth_active");
          }
        } catch {}
        try {
          const res = await fetch("/api/auth/providers");
          if (res.ok) {
            const enabled = await res.json();
            if (!enabled[provider]) {
              showAuthNotice(`${btn.dataset.provider} sign-in is not configured on the server yet.`);
              return;
            }
          }
        } catch {}
        window.location.href = `/api/auth/oauth/${encodeURIComponent(provider)}?next=${encodeURIComponent(nextUrl)}`;
      };
    });

    logoutBtn.onclick = async () => {
      try { await fetch("/api/auth/logout", { method: "POST" }); } catch {}
      currentUser = null;
      userPmiCode = "";
      localStorage.removeItem("vc_display_name");
      localStorage.removeItem("vc_avatar");
      localStorage.removeItem("vc_last_email");
      localAvatar = "";
      nameInput.value = "";
      renderAvatarPreviews();
      updateLobbyForAuth("You have signed out. Sign in with your email to continue.");
    };
    instantBtn.onclick = async () => {
      if (!currentUser) { updateLobbyForAuth("Please sign in with your email before creating a meeting."); return; }
      const fmt = instantFormat?.value || "regular";
      const maxCap = Number(instantMaxUsers?.value || 100);
      const usePmi = Boolean(instantUsePmiChk?.checked);
      const customTitle = (instantTitle?.value || "").trim();
      const chosenTitle = customTitle || (usePmi ? `${getDisplayName()}'s Personal Room` : `${getDisplayName()}'s ${fmt === "webinar" ? "Webinar" : "Meeting"}`);
      const res = await fetch("/api/meetings", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({
          title: chosenTitle,
          host_name: getDisplayName(),
          scheduled_at: null,
          use_pmi: usePmi,
          session_format: fmt,
          max_participants: maxCap,
          num_rooms: Number(instantNumRooms.value || 1),
          duration_minutes: Number(instantDuration.value || 0),
          require_join_approval: instantJoinMode.value === "approval",
          require_screen_approval: instantApprovalChk.checked,
          allow_voice_changer: instantVoiceFxChk ? instantVoiceFxChk.checked : true,
          record_meeting: instantRecordChk.checked,
          chat_view_mode: instantChatMode.value,
          entry_bell_enabled: instantBellChk.checked,
          entry_bell_ringtone: instantBellRingtone.value
        })
      });
      if (res.status === 401) { currentUser = null; updateLobbyForAuth("Session expired. Please sign in with your email."); return; }
      if (!res.ok) { alert("Could not create meeting (rate limit or invalid input)."); return; }
      const meeting = await res.json();
      if (meeting.host_key) localStorage.setItem(`vc_host_key_${meeting.id}`, meeting.host_key);
      if (instantTitle) instantTitle.value = "";
      loadMeetings();
      history.pushState({}, "", `/room/${meeting.id}`);
      enterMeetingScreen(meeting.id, meeting.title);
    };
    function formatInviteDateTime(iso) {
      if (!iso) return "now"; const d = new Date(iso); if (isNaN(d)) return iso;
      return `${d.toLocaleDateString("en-US", { month: "long", day: "numeric", year: "numeric" })} ${d.toLocaleTimeString("en-US", { hour: "numeric", minute: "2-digit", hour12: true })}`;
    }
    function buildMeetingInviteText(title, scheduledAt, durationMinutes, url, numRooms = 1, fmt = "regular", recurrence = "none") {
      const rTxt = numRooms > 1 ? `\nRooms in link: ${numRooms} Rooms` : "";
      const fTxt = `\nFormat: ${FORMAT_LABELS[fmt] || "Regular Meeting"}`;
      const recTxt = (recurrence && recurrence !== "none") ? `\nRepeats: ${recurrence}` : "";
      return `Hello! I invite you to join my session online, this ${formatInviteDateTime(scheduledAt)}.\nTitle: ${title || "Meeting"}${fTxt}${recTxt}\nDuration: ${formatDurationLabel(durationMinutes)}${rTxt}\nLink: ${url}`;
    }
    schedBtn.onclick = async () => {
      if (!currentUser) { updateLobbyForAuth("Please sign in with your email before scheduling a meeting."); return; }
      const title = schedTitle.value.trim() || "Scheduled Meeting", dtVal = schedTime.value;
      if (!dtVal) return alert("Please pick a date and time to schedule.");
      const fmt = schedFormat?.value || "regular";
      const maxCap = Number(schedMaxUsers?.value || 100);
      const recurrence = schedRecurrence?.value || "none";
      const reqReg = Boolean(schedRegChk?.checked);
      const res = await fetch("/api/meetings", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({
          title,
          host_name: getDisplayName(),
          scheduled_at: new Date(dtVal).toISOString(),
          session_format: fmt,
          max_participants: maxCap,
          recurrence,
          require_registration: reqReg,
          num_rooms: Number(schedNumRooms.value || 1),
          duration_minutes: Number(schedDuration.value || 0),
          require_join_approval: schedJoinMode.value === "approval",
          require_screen_approval: schedApprovalChk.checked,
          allow_voice_changer: schedVoiceFxChk ? schedVoiceFxChk.checked : true,
          record_meeting: schedRecordChk.checked,
          chat_view_mode: schedChatMode.value,
          entry_bell_enabled: schedBellChk.checked,
          entry_bell_ringtone: schedBellRingtone.value
        })
      });
      if (res.status === 401) { currentUser = null; updateLobbyForAuth("Session expired. Please sign in with your email."); return; }
      if (!res.ok) { alert("Could not schedule meeting (rate limit or invalid input)."); return; }
      const meeting = await res.json();
      if (meeting.host_key) localStorage.setItem(`vc_host_key_${meeting.id}`, meeting.host_key);
      const meetingUrl = getMeetingUrl(meeting.id);
      schedLinkBox.textContent = `Scheduled (${FORMAT_LABELS[fmt] || "Meeting"}, Max ${maxCap}, ${formatDurationLabel(meeting.duration_minutes)})! Link: ${meetingUrl}`;
      schedInviteMsg.value = buildMeetingInviteText(meeting.title, meeting.scheduled_at, meeting.duration_minutes, meetingUrl, Number(meeting.num_rooms || 1), fmt, recurrence);
      schedStartBtn.onclick = () => { history.pushState({}, "", `/room/${encodeURIComponent(meeting.id)}`); enterMeetingScreen(meeting.id, meeting.title); };
      schedCopyInviteBtn.onclick = (e) => copyText(schedInviteMsg.value, e.currentTarget);
      schedCopyBtn.onclick = (e) => copyText(meetingUrl, e.currentTarget);
      if (schedIcsBtn) {
        schedIcsBtn.href = `/api/meetings/${encodeURIComponent(meeting.id)}/ics`;
        schedIcsBtn.download = `${meeting.id}.ics`;
      }
      schedResult.classList.remove("hidden"); schedTitle.value = "";
      loadMeetings();
    };
    refreshListBtn.onclick = loadMeetings; refreshRecBtn.onclick = loadRecordings;

    async function checkUrlRoute() {
      if (!currentUser) {
        directRoomCard.classList.add("hidden");
        eventHubCard.classList.add("hidden");
        lobbyHomeSections.classList.add("hidden");
        return;
      }
      const evMatch = location.pathname.match(/^\/event\/([^/?#]+)\/?$/);
      if (evMatch) {
        await checkUrlForEvent(decodeURIComponent(evMatch[1]));
        return;
      }
      eventHubCard.classList.add("hidden");
      await checkUrlForRoom();
    }

    if (directBackHomeBtn) {
      directBackHomeBtn.onclick = () => {
        history.pushState({}, "", "/");
        checkUrlRoute();
      };
    }

    async function checkUrlForRoom() {
      if (!currentUser) {
        directRoomCard.classList.add("hidden");
        lobbyHomeSections.classList.add("hidden");
        return;
      }
      const match = location.pathname.match(/^\/room\/([^/?#]+)\/?$/);
      if (!match) { directRoomCard.classList.add("hidden"); lobbyHomeSections.classList.remove("hidden"); return; }
      lobbyHomeSections.classList.add("hidden");
      const roomId = decodeURIComponent(match[1]);
      if (!/^[a-zA-Z0-9_.-]{3,64}$/.test(roomId) || roomId.includes("..")) { alert("Invalid meeting code."); return; }
      let meeting = { id: roomId, title: `Room ${roomId}`, scheduled_at: null, duration_minutes: 0, num_rooms: 1, require_join_approval: false, require_screen_approval: true, allow_voice_changer: true, chat_view_mode: "standard", session_format: "regular", max_participants: 100, recurrence: "none", require_registration: false, is_registered: true, is_pmi: false, is_expired: false, is_deleted: false, can_recover: false, status_label: "Active", expiration_reason: "" };
      try {
        const res = await fetch(`/api/meetings/${encodeURIComponent(roomId)}`);
        if (res.ok) meeting = await res.json();
      } catch {}
      directRoomCard.classList.remove("hidden");
      directRoomTitle.textContent = meeting.title || `Room ${roomId}`;
      const fmt = meeting.session_format || "regular";
      const cap = Number(meeting.max_participants || 100);
      const rCount = Number(meeting.num_rooms || 1);
      const invalidLink = Boolean(meeting.is_expired || meeting.is_deleted);
      const expCls = invalidLink ? "expired" : ((meeting.status_label || "").includes("Instant") ? "warn" : "valid");
      if (directRoomBadges) {
        directRoomBadges.innerHTML = `<span class="format-badge ${escapeHtml(fmt)}">${escapeHtml(FORMAT_LABELS[fmt] || "Regular")}</span><span class="format-badge">👥 Max ${cap}</span>${meeting.is_pmi ? `<span class="format-badge">🔑 PMI</span>` : ""}${meeting.recurrence && meeting.recurrence !== "none" ? `<span class="format-badge">🔁 ${escapeHtml(meeting.recurrence)}</span>` : ""}<span class="exp-badge ${expCls}">${escapeHtml(meeting.status_label || "Active")}</span>`;
      }
      const jt = meeting.require_join_approval ? "Waiting Room Enabled" : "Direct Join", dt = formatDurationLabel(meeting.duration_minutes), ct = meeting.chat_view_mode === "discord" ? " • 🎮 Discord Chat" : "";
      const rt = rCount > 1 ? ` • 🚪 ${rCount} Rooms` : "";
      directRoomTime.textContent = meeting.scheduled_at ? `Scheduled for: ${formatDateTime(meeting.scheduled_at)} • Duration: ${dt}${rt} • ${jt}${ct}` : `Meeting Code: ${roomId} • Duration: ${dt}${rt} • ${jt}${ct}`;
      if (directRoomPerms) {
        directRoomPerms.textContent = `Saved Permissions: ${buildSavedPermsSummary(meeting)}`;
      }
      directRoomLink.textContent = getMeetingUrl(roomId);
      if (directIcsBtn) {
        directIcsBtn.href = `/api/meetings/${encodeURIComponent(roomId)}/ics`;
        directIcsBtn.download = `${roomId}.ics`;
      }

      if (directExpNotice) {
        directExpNotice.classList.toggle("hidden", !invalidLink);
        directExpNotice.classList.toggle("recoverable", Boolean(meeting.is_deleted && meeting.can_recover));
        if (invalidLink && directExpMsg) {
          directExpMsg.textContent = meeting.expiration_reason || (meeting.is_deleted ? "This meeting link was deleted." : "This meeting link has expired.");
        }
        if (directRecoverBtn) {
          const showRec = Boolean(meeting.is_deleted && meeting.can_recover && meeting.is_host_owner);
          directRecoverBtn.classList.toggle("hidden", !showRec);
          directRecoverBtn.onclick = async () => {
            const r = await fetch(`/api/meetings/${encodeURIComponent(roomId)}/recover`, { method: "POST" });
            if (r.ok) {
              loadMeetings();
              await checkUrlForRoom();
            } else {
              alert("Could not recover this meeting.");
            }
          };
        }
      }
      if (directRoomActions) directRoomActions.classList.toggle("hidden", invalidLink);

      const needsReg = Boolean(!invalidLink && meeting.require_registration && !meeting.is_registered && !meeting.is_host_owner);
      if (directRegBox) {
        directRegBox.classList.toggle("hidden", !needsReg);
        if (needsReg && regNameInput && !regNameInput.value) regNameInput.value = getDisplayName();
      }
      directJoinBtn.classList.toggle("hidden", invalidLink || needsReg);
      if (directRegBtn) {
        directRegBtn.onclick = async () => {
          const rName = (regNameInput?.value || getDisplayName()).trim() || "Guest";
          const rNote = (regNoteInput?.value || "").trim();
          const r = await fetch(`/api/meetings/${encodeURIComponent(roomId)}/register`, {
            method: "POST",
            headers: { "Content-Type": "application/json" },
            body: JSON.stringify({ name: rName, note: rNote })
          });
          if (!r.ok) { alert("Registration failed."); return; }
          if (regNameInput.value.trim()) { nameInput.value = regNameInput.value.trim(); localStorage.setItem("vc_display_name", nameInput.value.trim()); renderAvatarPreviews(); }
          directRegBox.classList.add("hidden");
          directJoinBtn.classList.remove("hidden");
        };
      }
      directJoinBtn.onclick = () => {
        if (invalidLink) return;
        enterMeetingScreen(roomId, meeting.title);
      };
      directCopyBtn.onclick = (e) => copyText(getMeetingUrl(roomId), e.target);
    }
    joinBtn.onclick = async () => {
      if (!currentUser) { updateLobbyForAuth("Please sign in with your email before joining a room."); return; }
      const val = roomInput.value.trim(); if (!val) return alert("Enter a meeting code or room/event link.");
      const evMatch = val.match(/\/event\/([^/?#]+)/);
      if (evMatch) {
        const evId = decodeURIComponent(evMatch[1]);
        history.pushState({}, "", `/event/${encodeURIComponent(evId)}`);
        checkUrlRoute();
        return;
      }
      const match = val.match(/\/room\/([^/?#]+)/), roomId = decodeURIComponent(match ? match[1] : val);
      if (!/^[a-zA-Z0-9_.-]{3,64}$/.test(roomId) || roomId.includes("..")) return alert("Meeting code must be 3–64 characters (letters, numbers, -, _, . only).");
      let meeting = null;
      try {
        const r = await fetch(`/api/meetings/${encodeURIComponent(roomId)}`);
        if (r.ok) meeting = await r.json();
      } catch {}
      history.pushState({}, "", `/room/${encodeURIComponent(roomId)}`);
      if (meeting && (meeting.is_expired || meeting.is_deleted)) {
        await checkUrlForRoom();
        return;
      }
      enterMeetingScreen(roomId, meeting?.title || `Room ${roomId}`);
    };

    /* --- Q&A Drawer Logic --- */
    function updateQaBadge() {
      const total = qaItems.length;
      if (qaCountHdr) qaCountHdr.textContent = String(total);
      if (qaBadge) {
        const showUnread = unreadQa > 0 && qaPanel.classList.contains("hidden");
        qaBadge.textContent = String(unreadQa);
        qaBadge.classList.toggle("hidden", !showUnread);
      }
    }
    function renderQaList() {
      if (!qaList) return;
      updateQaBadge();
      if (qaPanel.classList.contains("hidden")) return;
      qaList.innerHTML = "";
      if (qaItems.length === 0) {
        qaList.innerHTML = `<div class="meeting-sub" style="text-align:center;padding:1.25rem 0.5rem;">No questions yet. Attendees and participants can ask questions here!</div>`;
        return;
      }
      const canAnswer = Boolean((isHost && currentHostId === clientId) || myWebinarRole === "panelist" || sessionFormat !== "webinar");
      const sorted = [...qaItems].sort((a, b) => (Number(a.answered) - Number(b.answered)) || ((b.upvotes?.length || 0) - (a.upvotes?.length || 0)));
      const frag = document.createDocumentFragment();
      for (const q of sorted) {
        const card = document.createElement("div");
        card.className = `qa-card${q.answered ? " answered" : ""}`;
        const upList = Array.isArray(q.upvotes) ? q.upvotes : [];
        const hasUp = upList.includes(clientId);
        card.innerHTML = `<div class="qa-meta"><span><b>${escapeHtml(q.sender_name || "Anonymous")}</b></span><span>${q.answered ? "✅ Answered" : "⏳ Open"}</span></div><div class="qa-text">${escapeHtml(q.text || "")}</div>${q.answer_text ? `<div class="qa-answer-box"><b>${escapeHtml(q.answer_by || "Host")}:</b> ${escapeHtml(q.answer_text)}</div>` : ""}<div class="qa-actions"><button type="button" class="qa-upvote-btn${hasUp ? " upvoted" : ""}">👍 ${upList.length}</button><div class="row" style="gap:4px;">${canAnswer ? `<button type="button" class="secondary qa-ans-btn" style="padding:0.22rem 0.55rem;font-size:0.74rem;">${q.answer_text ? "✏️ Edit" : "💬 Answer"}</button>` : ""}${isHost && currentHostId === clientId ? `<button type="button" class="danger qa-del-btn" style="padding:0.22rem 0.5rem;font-size:0.74rem;">🗑️</button>` : ""}</div></div>`;
        card.querySelector(".qa-upvote-btn").onclick = () => sendSignal({ type: "qa_upvote", qa_id: q.id });
        const ansBtn = card.querySelector(".qa-ans-btn");
        if (ansBtn) {
          ansBtn.onclick = () => {
            const ans = prompt("Enter your answer:", q.answer_text || "");
            if (ans !== null && ans.trim()) sendSignal({ type: "qa_answer", qa_id: q.id, answer_text: ans.trim().slice(0, 1000) });
          };
        }
        const delBtn = card.querySelector(".qa-del-btn");
        if (delBtn) delBtn.onclick = () => sendSignal({ type: "qa_delete", qa_id: q.id });
        frag.appendChild(card);
      }
      qaList.appendChild(frag);
    }
    toggleQaBtn?.addEventListener("click", () => {
      const opening = qaPanel.classList.contains("hidden");
      qaPanel.classList.toggle("hidden", !opening);
      if (opening) {
        participantsPanel.classList.add("hidden");
        chatPanel.classList.add("hidden");
        controlsDock.classList.remove("more-open");
        micPopover.classList.add("hidden");
        unreadQa = 0;
        renderQaList();
      }
      updateQaBadge();
    });
    closeQaBtn?.addEventListener("click", () => { qaPanel.classList.add("hidden"); updateQaBadge(); });
    sendQaBtn?.addEventListener("click", () => {
      const txt = (qaInput.value || "").trim();
      if (!txt) return;
      sendSignal({ type: "qa_submit", text: txt.slice(0, 800), anonymous: Boolean(qaAnonChk?.checked) });
      qaInput.value = "";
    });
    qaInput?.addEventListener("keydown", (e) => { if (e.key === "Enter" && !e.shiftKey) { e.preventDefault(); sendQaBtn.click(); } });

    function getTotalUnreadPrivate() {
      return Object.values(unreadDmByUser).reduce((sum, n) => sum + (Number(n) || 0), 0);
    }
    function clearDmUnreadFor(peerId) {
      if (!peerId || !unreadDmByUser[peerId]) return false;
      delete unreadDmByUser[peerId];
      return true;
    }
    function filterDiscordDmMessages() {
      const selectedId = dmTarget?.value || "";
      privateMessages.querySelectorAll(".discord-msg[data-dm-peer]").forEach((el) => {
        const show = chatViewMode !== "discord" || !selectedId || el.dataset.dmPeer === selectedId;
        el.classList.toggle("hidden", !show);
      });
    }
    function renderDmUnreadPills() {
      if (!dmUnreadPills) return;
      const entries = Object.entries(unreadDmByUser).filter(([, c]) => c > 0);
      dmUnreadPills.innerHTML = "";
      dmUnreadPills.classList.toggle("hidden", entries.length === 0);
      for (const [uid, cnt] of entries) {
        const uname = peerNames[uid] || allMeetingMembers[uid]?.name || `User ${uid.slice(0, 4)}`;
        const pill = document.createElement("button");
        pill.type = "button";
        pill.className = "dm-unread-pill";
        pill.textContent = `💬 ${uname} (${cnt})`;
        pill.title = `Open DM with ${uname}`;
        pill.onclick = () => {
          if (dmSearch) dmSearch.value = "";
          refreshDmDropdown();
          dmTarget.value = uid;
          clearDmUnreadFor(uid);
          switchChatTab("private");
          chatInput.focus();
        };
        dmUnreadPills.appendChild(pill);
      }
    }

    function refreshDmDropdown() {
      const prevSelected = dmTarget.value, query = (dmSearch?.value || "").trim().toLowerCase();
      dmTarget.innerHTML = "";
      const dmSourceMap = {};
      for (const [id, name] of Object.entries(peerNames)) dmSourceMap[id] = name;
      for (const m of Object.values(allMeetingMembers)) {
        if (m.id && m.id !== clientId && !dmSourceMap[m.id]) dmSourceMap[m.id] = m.name || `User ${m.id}`;
      }
      const entries = Object.entries(dmSourceMap);
      entries.sort((a, b) => (unreadDmByUser[b[0]] || 0) - (unreadDmByUser[a[0]] || 0));
      if (entries.length === 0) {
        const opt = document.createElement("option"); opt.value = ""; opt.textContent = "No other participants in meeting"; dmTarget.appendChild(opt);
      } else {
        const frag = document.createDocumentFragment(); let count = 0;
        for (const [id, name] of entries) {
          if (query && !name.toLowerCase().includes(query) && !id.toLowerCase().includes(query)) continue;
          if (count >= MAX_DM_OPTIONS) break;
          const mem = allMeetingMembers[id];
          const rTag = (numRoomsInMeeting > 1 && mem) ? ` • ${getSubRoomLabel(mem.sub_room)}` : "";
          const unreadCnt = unreadDmByUser[id] || 0;
          const uBadge = unreadCnt > 0 ? ` [🔴 ${unreadCnt}]` : "";
          const opt = document.createElement("option"); opt.value = id; opt.textContent = `${name} (${id.slice(0, 4)}${rTag})${uBadge}`; frag.appendChild(opt); count++;
        }
        if (count === 0) { const opt = document.createElement("option"); opt.value = ""; opt.textContent = "No matching participant"; frag.appendChild(opt); }
        else if (entries.length > MAX_DM_OPTIONS && !query) { const hint = document.createElement("option"); hint.disabled = true; hint.textContent = `— Type in filter above (${entries.length} total) —`; frag.appendChild(hint); }
        dmTarget.appendChild(frag);
        if (prevSelected && dmSourceMap[prevSelected] && Array.from(dmTarget.options).some(o => o.value === prevSelected)) dmTarget.value = prevSelected;
      }
      renderDmUnreadPills();
      renderDiscordDmSidebar();
      scheduleParticipantsRender();
    }
    if (dmSearch) dmSearch.addEventListener("input", refreshDmDropdown);
    if (discordDmSearch) discordDmSearch.addEventListener("input", renderDiscordDmSidebar);
    dmTarget.addEventListener("change", () => {
      if (activeChatTab === "private" && !chatPanel.classList.contains("hidden") && dmTarget.value) {
        clearDmUnreadFor(dmTarget.value);
      }
      updateDiscordHeaderAndInput();
      updateUnreadBadges();
    });

    function renderDiscordDmSidebar() {
      if (chatViewMode !== "discord") return;
      const query = (discordDmSearch?.value || "").trim().toLowerCase();
      discordDmList.innerHTML = "";
      const dmSourceMap = {};
      for (const [id, name] of Object.entries(peerNames)) dmSourceMap[id] = name;
      for (const m of Object.values(allMeetingMembers)) {
        if (m.id && m.id !== clientId && !dmSourceMap[m.id]) dmSourceMap[m.id] = m.name || `User ${m.id}`;
      }
      const entries = Object.entries(dmSourceMap);
      entries.sort((a, b) => (unreadDmByUser[b[0]] || 0) - (unreadDmByUser[a[0]] || 0));
      if (entries.length === 0) {
        discordDmList.innerHTML = `<div style="font-size:0.74rem;color:#949ba4;padding:0.35rem 0.45rem;">No other users yet</div>`;
        return;
      }
      const frag = document.createDocumentFragment();
      let shown = 0;
      for (const [id, name] of entries) {
        if (query && !name.toLowerCase().includes(query)) continue;
        if (shown++ >= MAX_DM_OPTIONS) break;
        const unreadCnt = unreadDmByUser[id] || 0;
        const btn = document.createElement("button");
        btn.type = "button";
        btn.className = `discord-dm-btn${activeChatTab === "private" && dmTarget.value === id ? " active-ch" : ""}${unreadCnt > 0 ? " has-unread" : ""}`;
        const wrap = document.createElement("span"); wrap.className = "discord-dm-user";
        const avWrap = document.createElement("span"); avWrap.className = "discord-av-wrap";
        const av = document.createElement("div"); av.className = "avatar-circle small"; av.style.cssText = "width:24px;height:24px;font-size:0.65rem;border:none;";
        renderAvatarCircle(av, getAvatarSrc(id), name);
        const dot = document.createElement("span"); dot.className = "discord-online-dot";
        avWrap.appendChild(av); avWrap.appendChild(dot);
        const nm = document.createElement("span"); nm.className = "discord-dm-name";
        nm.textContent = id === currentHostId ? `${name} ★` : name;
        wrap.appendChild(avWrap); wrap.appendChild(nm);
        btn.appendChild(wrap);
        if (unreadCnt > 0) {
          const badgeEl = document.createElement("span");
          badgeEl.className = "badge";
          badgeEl.textContent = String(unreadCnt);
          btn.appendChild(badgeEl);
        }
        btn.onclick = () => {
          dmTarget.value = id;
          clearDmUnreadFor(id);
          switchChatTab("private");
          chatPanel.classList.remove("channels-open");
          chatInput.focus();
        };
        frag.appendChild(btn);
      }
      discordDmList.appendChild(frag);
    }

    function ensureDiscordWelcome(container) {
      if (chatViewMode !== "discord") { container.querySelector(".discord-welcome")?.remove(); return; }
      let box = container.querySelector(".discord-welcome");
      const isPub = container === publicMessages;
      const targetName = (!isPub && dmTarget.value && (peerNames[dmTarget.value] || allMeetingMembers[dmTarget.value]?.name)) ? (peerNames[dmTarget.value] || allMeetingMembers[dmTarget.value].name) : "Direct Messages";
      const chSlug = numRoomsInMeeting > 1 ? getSubRoomLabel(currentSubRoom).toLowerCase().replace(/\s+/g, "-") : "general";
      const html = isPub
        ? `<div class="discord-welcome-ico">#</div><h3>Welcome to #${escapeHtml(chSlug)}!</h3><p>This is the start of the #${escapeHtml(chSlug)} channel for ${escapeHtml(currentMeetingTitle || "this meeting")}.</p>`
        : `<div class="discord-welcome-ico">@</div><h3>${escapeHtml(targetName)}</h3><p>This is the beginning of your private direct message history with ${escapeHtml(targetName)}.</p>`;
      if (!box) {
        box = document.createElement("div"); box.className = "discord-welcome";
        container.prepend(box);
      }
      box.innerHTML = html;
    }

    function updateDiscordHeaderAndInput() {
      const isDiscord = chatViewMode === "discord";
      const isPub = activeChatTab === "public";
      const chSlug = numRoomsInMeeting > 1 ? getSubRoomLabel(currentSubRoom).toLowerCase().replace(/\s+/g, "-") : "general";
      if (!isDiscord) {
        chatInput.placeholder = isPub ? `Message ${numRoomsInMeeting > 1 ? getSubRoomLabel(currentSubRoom) : "everyone"} (or Ctrl+V image)...` : "Private message (or Ctrl+V image)...";
        filterDiscordDmMessages();
        return;
      }
      discordServerName.textContent = currentMeetingTitle || "Meeting";
      discordSelfName.textContent = getDisplayName();
      renderAvatarCircle(discordSelfAvatar, getAvatarSrc("local"), getDisplayName());
      discordSelfStatus.textContent = micEnabled ? "🎤 Mic On" : (speakerMuted ? "🔇 Deafened" : "🔊 Listening");
      discordChGeneral.classList.toggle("active-ch", isPub);
      if (isPub) {
        discordChannelHash.textContent = "#";
        discordChannelTitle.textContent = chSlug;
        discordChannelTopic.textContent = `${getSubRoomLabel(currentSubRoom)} channel`;
        chatInput.placeholder = `Message #${chSlug} (or Ctrl+V image)...`;
      } else {
        const targetName = (dmTarget.value && (peerNames[dmTarget.value] || allMeetingMembers[dmTarget.value]?.name)) ? (peerNames[dmTarget.value] || allMeetingMembers[dmTarget.value].name) : "Select a user";
        discordChannelHash.textContent = "@";
        discordChannelTitle.textContent = targetName;
        discordChannelTopic.textContent = "Private direct message";
        chatInput.placeholder = dmTarget.value ? `Message @${targetName}...` : "Select a user from Direct Messages...";
      }
      ensureDiscordWelcome(isPub ? publicMessages : privateMessages);
      filterDiscordDmMessages();
      renderDiscordDmSidebar();
    }

    function applyChatViewMode(mode) {
      chatViewMode = mode === "discord" ? "discord" : "standard";
      const isDiscord = chatViewMode === "discord";
      chatPanel.classList.toggle("discord-mode", isDiscord);
      if (!isDiscord) chatPanel.classList.remove("discord-expanded", "channels-open");
      discordTopBar.classList.toggle("hidden", !isDiscord);
      discordSidebar.classList.toggle("hidden", !isDiscord);
      chatTabsBar.classList.toggle("hidden", isDiscord);
      dmBar.classList.toggle("hidden", isDiscord || activeChatTab === "public");
      ensureDiscordWelcome(publicMessages);
      ensureDiscordWelcome(privateMessages);
      updateDiscordHeaderAndInput();
      updateControlButtons();
    }

    function updateUnreadBadges() {
      unreadPrivate = getTotalUnreadPrivate();
      badgePublic.textContent = unreadPublic; badgePublic.classList.toggle("hidden", unreadPublic === 0);
      badgePrivate.textContent = unreadPrivate; badgePrivate.classList.toggle("hidden", unreadPrivate === 0);
      if (discordBadgePublic) { discordBadgePublic.textContent = unreadPublic; discordBadgePublic.classList.toggle("hidden", unreadPublic === 0); }
      if (discordBadgePrivate) { discordBadgePrivate.textContent = unreadPrivate; discordBadgePrivate.classList.toggle("hidden", unreadPrivate === 0); }
      const total = unreadPublic + unreadPrivate; chatTotalBadge.textContent = total; chatTotalBadge.classList.toggle("hidden", total === 0 || !chatPanel.classList.contains("hidden"));
      renderDmUnreadPills();
      renderDiscordDmSidebar();
    }
    function switchChatTab(tab) {
      activeChatTab = tab; const isPub = tab === "public";
      tabPublic.classList.toggle("active-tab", isPub); tabPrivate.classList.toggle("active-tab", !isPub);
      publicMessages.classList.toggle("hidden", !isPub); privateMessages.classList.toggle("hidden", isPub);
      dmBar.classList.toggle("hidden", isPub || chatViewMode === "discord");
      if (isPub) unreadPublic = 0;
      else {
        refreshDmDropdown();
        if (!chatPanel.classList.contains("hidden") && dmTarget.value) clearDmUnreadFor(dmTarget.value);
      }
      updateDiscordHeaderAndInput();
      updateUnreadBadges();
    }
    tabPublic.onclick = () => switchChatTab("public"); tabPrivate.onclick = () => switchChatTab("private");
    toggleChatBtn.onclick = () => {
      const opening = chatPanel.classList.contains("hidden"); chatPanel.classList.toggle("hidden", !opening);
      if (opening) {
        participantsPanel.classList.add("hidden"); qaPanel.classList.add("hidden"); controlsDock.classList.remove("more-open"); micPopover.classList.add("hidden"); syncPeersFromLiveKit();
        if (activeChatTab === "public") unreadPublic = 0;
        else {
          refreshDmDropdown();
          if (dmTarget.value) clearDmUnreadFor(dmTarget.value);
        }
        updateDiscordHeaderAndInput();
      } else emojiPicker.classList.add("hidden");
      updateUnreadBadges();
    };
    function formatFileSize(bytes) { const b = Number(bytes || 0); return b < 1024 ? `${b} B` : (b < 1024 * 1024 ? `${(b / 1024).toFixed(1)} KB` : `${(b / (1024 * 1024)).toFixed(2)} MB`); }
    function getFileIcon(mime, filename) {
      const m = (mime || "").toLowerCase(), n = (filename || "").toLowerCase();
      if (m.startsWith("image/")) return "🖼️"; if (m === "application/pdf" || n.endsWith(".pdf")) return "📄";
      if (m.startsWith("video/") || /\.(mp4|webm|mov|mkv)$/.test(n)) return "🎬"; if (m.startsWith("audio/") || /\.(mp3|wav|ogg|m4a)$/.test(n)) return "🎵";
      if (/\.(zip|rar|7z|tar|gz)$/.test(n)) return "🗜️"; if (/\.(xls|xlsx|csv)$/.test(n)) return "📊"; if (/\.(doc|docx|txt|md|rtf)$/.test(n)) return "📝";
      return "📎";
    }
    function buildEmojiPicker() {
      const grid = document.createElement("div"); grid.className = "emoji-grid";
      for (const em of CHAT_EMOJIS) {
        const btn = document.createElement("button"); btn.type = "button"; btn.className = "emoji-opt"; btn.textContent = em;
        btn.onclick = (e) => {
          e.stopPropagation();
          const start = chatInput.selectionStart ?? chatInput.value.length, end = chatInput.selectionEnd ?? chatInput.value.length;
          chatInput.value = chatInput.value.slice(0, start) + em + chatInput.value.slice(end);
          const pos = start + em.length; chatInput.focus(); try { chatInput.setSelectionRange(pos, pos); } catch {}
        };
        grid.appendChild(btn);
      }
      emojiPicker.appendChild(grid);
    }
    buildEmojiPicker();
    chatEmojiBtn.onclick = (e) => { e.stopPropagation(); emojiPicker.classList.toggle("hidden"); };
    document.addEventListener("click", (e) => { if (!emojiPicker.classList.contains("hidden") && !emojiPicker.contains(e.target) && e.target !== chatEmojiBtn) emojiPicker.classList.add("hidden"); });

    function renderPendingAttachments() {
      chatAttachPreview.innerHTML = ""; chatAttachPreview.classList.toggle("hidden", pendingChatFiles.length === 0);
      pendingChatFiles.forEach((item, idx) => {
        const chip = document.createElement("div"); chip.className = "attach-chip";
        if (item.previewUrl) { const img = document.createElement("img"); img.src = item.previewUrl; img.alt = item.file.name; chip.appendChild(img); }
        else { const ico = document.createElement("span"); ico.style.fontSize = "1.15rem"; ico.textContent = getFileIcon(item.file.type, item.file.name); chip.appendChild(ico); }
        const meta = document.createElement("div"); meta.className = "attach-chip-meta";
        meta.innerHTML = `<span class="attach-chip-name">${escapeHtml(item.file.name)}</span><span class="attach-chip-size">${formatFileSize(item.file.size)}</span>`;
        const rm = document.createElement("button"); rm.type = "button"; rm.className = "attach-chip-rm"; rm.textContent = "✕"; rm.title = "Remove";
        rm.onclick = () => { if (item.previewUrl) URL.revokeObjectURL(item.previewUrl); pendingChatFiles.splice(idx, 1); renderPendingAttachments(); };
        chip.appendChild(meta); chip.appendChild(rm); chatAttachPreview.appendChild(chip);
      });
    }
    function clearPendingAttachments() { pendingChatFiles.forEach(it => { if (it.previewUrl) URL.revokeObjectURL(it.previewUrl); }); pendingChatFiles = []; renderPendingAttachments(); }
    function addPendingFiles(fileList) {
      for (const file of Array.from(fileList || [])) {
        if (file.size > 25 * 1024 * 1024) { showNoticeBanner(`⚠️ "${file.name}" exceeds the 25 MB chat file limit.`, "denied", 4000); continue; }
        if (pendingChatFiles.length >= 6) { showNoticeBanner("⚠️ Max 6 attachments per message.", "denied", 3000); break; }
        pendingChatFiles.push({ file, previewUrl: (file.type || "").startsWith("image/") ? URL.createObjectURL(file) : null });
      }
      renderPendingAttachments();
    }
    chatAttachBtn.onclick = () => chatFileInput.click();
    chatFileInput.onchange = (e) => { addPendingFiles(e.target.files); chatFileInput.value = ""; chatInput.focus(); };
    function handleChatPaste(e) {
      const cd = e.clipboardData; if (!cd) return;
      const pastedFiles = [];
      if (cd.items) {
        for (const item of cd.items) {
          if (item.kind === "file") {
            const f = item.getAsFile();
            if (f) { const ext = (f.type && f.type.split("/")[1]) ? f.type.split("/")[1].replace(/[^a-z0-9]/gi, "") : "png"; pastedFiles.push((!f.name || f.name === "image.png") ? new File([f], `screenshot-${new Date().toISOString().replace(/[:.]/g, "-").slice(0, 19)}.${ext || "png"}`, { type: f.type || "image/png" }) : f); }
          }
        }
      } else if (cd.files?.length) { for (const f of cd.files) pastedFiles.push(f); }
      if (pastedFiles.length > 0) { e.preventDefault(); addPendingFiles(pastedFiles); showNoticeBanner(`📋 Pasted ${pastedFiles.length} image/file into chat — press Send!`, "approved", 2200); }
    }
    chatInput.addEventListener("paste", handleChatPaste);
    chatPanel.addEventListener("paste", (e) => { if (e.target !== chatInput) handleChatPaste(e); });
    chatPanel.addEventListener("dragover", (e) => { e.preventDefault(); chatPanel.classList.add("drag-over"); });
    chatPanel.addEventListener("dragleave", () => { chatPanel.classList.remove("drag-over"); });
    chatPanel.addEventListener("drop", (e) => { e.preventDefault(); chatPanel.classList.remove("drag-over"); if (e.dataTransfer?.files?.length) { addPendingFiles(e.dataTransfer.files); chatInput.focus(); } });

    async function uploadChatFile(file) {
      const resp = await fetch(`/api/chat-files/${encodeURIComponent(currentRoomId)}`, {
        method: "POST",
        headers: { "Content-Type": file.type || "application/octet-stream", "X-Client-Id": clientId, "X-Upload-Token": uploadToken, "X-File-Name": encodeURIComponent(file.name || "attachment"), "X-File-Type": file.type || "application/octet-stream" },
        body: file
      });
      if (!resp.ok) { let msg = "Upload failed"; try { msg = (await resp.json()).detail || msg; } catch {} throw new Error(msg); }
      return await resp.json();
    }
    function isSafeChatUrl(url) { return typeof url === "string" && url.startsWith(`/api/chat-files/${encodeURIComponent(currentRoomId)}/`) && !/[\r\n<>"]/.test(url); }
    function buildAttachmentsDom(attachments, hasText) {
      const safeAtts = Array.isArray(attachments) ? attachments.filter(a => a && isSafeChatUrl(a.url)) : [];
      if (safeAtts.length === 0) return null;
      const attWrap = document.createElement("div"); attWrap.className = `msg-attachments${hasText ? "" : " no-text"}`;
      for (const att of safeAtts) {
        const viewUrl = att.url, dlUrl = `${viewUrl}${viewUrl.includes("?") ? "&" : "?"}download=1`;
        const isImg = (att.mime_type || "").startsWith("image/"), isPdf = (att.mime_type || "") === "application/pdf" || (att.filename || "").toLowerCase().endsWith(".pdf");
        if (isImg) {
          const imgWrap = document.createElement("div"); imgWrap.className = "msg-img-wrap";
          const img = document.createElement("img"); img.className = "msg-img-thumb"; img.src = viewUrl; img.alt = att.filename || "Image"; img.loading = "lazy";
          img.onclick = (e) => { e.stopPropagation(); openImageLightbox(att.filename || "Image", viewUrl, dlUrl); };
          const sub = document.createElement("div"); sub.className = "row"; sub.style.justifyContent = "space-between";
          sub.innerHTML = `<span style="font-size:0.72rem;opacity:0.85;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;max-width:130px;">${escapeHtml(att.filename || "image")}</span><a class="btn-link secondary" style="padding:0.2rem 0.45rem;font-size:0.7rem;" href="${escapeHtml(dlUrl)}" download="${escapeHtml(att.filename || "image")}">⬇️</a>`;
          sub.querySelector("a").onclick = (e) => e.stopPropagation();
          imgWrap.appendChild(img); imgWrap.appendChild(sub); attWrap.appendChild(imgWrap);
        } else {
          const card = document.createElement("div"); card.className = "msg-file-card";
          card.innerHTML = `<span style="font-size:1.25rem;">${getFileIcon(att.mime_type, att.filename)}</span><div class="msg-file-info"><span class="msg-file-name" title="${escapeHtml(att.filename || "file")}">${escapeHtml(att.filename || "file")}</span><span class="msg-file-size">${formatFileSize(att.size)}</span></div><div class="msg-file-actions">${isPdf ? `<a class="btn-link" href="${escapeHtml(viewUrl)}" target="_blank" rel="noopener noreferrer">👁️ View</a>` : ""}<a class="btn-link secondary" href="${escapeHtml(dlUrl)}" download="${escapeHtml(att.filename || "file")}">⬇️</a></div>`;
          card.querySelectorAll("a").forEach(a => { a.onclick = (e) => e.stopPropagation(); });
          attWrap.appendChild(card);
        }
      }
      return attWrap;
    }

    function appendChatMessage({ container, senderId = null, senderName, text = "", attachments = [], isSelf, isDm = false, dmLabel = "", replyToId = null }) {
      while (container.children.length >= MAX_CHAT_DOM_MSGS) {
        const first = container.firstElementChild;
        if (first?.classList.contains("discord-welcome") && container.children[1]) container.children[1].remove();
        else first?.remove();
      }
      const timeStr = new Date().toLocaleTimeString([], { hour: "2-digit", minute: "2-digit" });
      const attWrap = buildAttachmentsDom(attachments, Boolean(text));
      const dmPeerId = isDm ? (isSelf ? dmTarget.value : (senderId || replyToId || "")) : "";

      if (chatViewMode === "discord") {
        ensureDiscordWelcome(container);
        const now = Date.now(), sKey = `${senderId || senderName}|${dmLabel}`;
        const isCompact = container.dataset.lastSender === sKey && (now - Number(container.dataset.lastTs || 0)) < 300000;
        container.dataset.lastSender = sKey; container.dataset.lastTs = String(now);

        const row = document.createElement("div");
        row.className = `discord-msg${isCompact ? " compact-msg" : ""}`;
        if (dmPeerId) {
          row.dataset.dmPeer = dmPeerId;
          if (dmTarget.value && dmPeerId !== dmTarget.value) row.classList.add("hidden");
        }
        const cleanAuthor = senderName.replace(/\s*\(You\)$/, "");
        const authorIsHost = isSelf ? Boolean(isHost && currentHostId === clientId) : Boolean(senderId && senderId === currentHostId);
        const jumpToDm = () => {
          const targetPeer = senderId || replyToId;
          if (!isSelf && targetPeer && (peerNames[targetPeer] || allMeetingMembers[targetPeer])) {
            dmTarget.value = targetPeer; clearDmUnreadFor(targetPeer); switchChatTab("private"); chatInput.focus();
          }
        };

        if (isCompact) {
          const gts = document.createElement("div"); gts.className = "discord-gutter-ts"; gts.textContent = timeStr;
          row.appendChild(gts);
        } else {
          const av = document.createElement("div"); av.className = "avatar-circle small discord-msg-avatar";
          renderAvatarCircle(av, getAvatarSrc(isSelf ? "local" : (senderId || replyToId || "")), cleanAuthor);
          if (!isSelf && (senderId || replyToId)) av.onclick = jumpToDm;
          row.appendChild(av);
        }

        const body = document.createElement("div"); body.className = "discord-msg-body";
        if (!isCompact) {
          const hdr = document.createElement("div"); hdr.className = "discord-msg-header";
          const authEl = document.createElement("span");
          authEl.className = `discord-author${authorIsHost ? " is-host" : (isSelf ? " is-self" : "")}`;
          authEl.textContent = cleanAuthor;
          if (!isSelf && (senderId || replyToId)) authEl.onclick = jumpToDm;
          hdr.appendChild(authEl);
          if (authorIsHost) {
            const rb = document.createElement("span"); rb.className = "discord-role-badge"; rb.textContent = "Host";
            hdr.appendChild(rb);
          }
          if (isDm && dmLabel) {
            const dt = document.createElement("span"); dt.className = "dm-tag"; dt.textContent = dmLabel;
            hdr.appendChild(dt);
          }
          const tsEl = document.createElement("span"); tsEl.className = "discord-ts"; tsEl.textContent = `Today at ${timeStr}`;
          hdr.appendChild(tsEl);
          body.appendChild(hdr);
        }
        if (text) { const textEl = document.createElement("div"); textEl.className = "discord-msg-text"; textEl.textContent = text; body.appendChild(textEl); }
        if (attWrap) body.appendChild(attWrap);
        row.appendChild(body);
        container.appendChild(row); container.scrollTop = container.scrollHeight;
        return;
      }

      const item = document.createElement("div"); item.className = `msg-item${isSelf ? " self" : ""}${isDm ? " dm" : ""}`;
      if (dmPeerId) item.dataset.dmPeer = dmPeerId;
      const metaEl = document.createElement("div"); metaEl.className = "msg-meta";
      metaEl.innerHTML = `${isDm ? `<span class="dm-tag">${escapeHtml(dmLabel)}</span>` : ""}${escapeHtml(senderName)} • ${timeStr}`;
      const bubble = document.createElement("div"); bubble.className = "msg-bubble";
      if (text) { const textEl = document.createElement("div"); textEl.textContent = text; bubble.appendChild(textEl); }
      if (attWrap) bubble.appendChild(attWrap);
      if (isDm && !isSelf && replyToId && (peerNames[replyToId] || allMeetingMembers[replyToId])) {
        const rName = peerNames[replyToId] || allMeetingMembers[replyToId]?.name || "User";
        item.title = "Click to reply privately";
        item.onclick = () => { dmSearch.value = rName; refreshDmDropdown(); dmTarget.value = replyToId; clearDmUnreadFor(replyToId); updateUnreadBadges(); chatInput.focus(); };
      }
      item.appendChild(metaEl); item.appendChild(bubble);
      container.appendChild(item); container.scrollTop = container.scrollHeight;
    }

    function handleIncomingRoomEvent(msg, fromDataChannel = false) {
      if (!msg || !msg.type || (msg.msgId && rememberMsgId(msg.msgId))) return;
      const senderId = msg.sender; if (senderId === clientId) return;
      const senderName = msg.sender_name || peerNames[senderId] || allMeetingMembers[senderId]?.name || "Participant";
      if (!fromDataChannel && msg.type === "screen_share_request") {
        if (isHost && currentHostId === clientId && senderId) { pendingScreenRequests[senderId] = { id: senderId, name: senderName }; playWaitingKnockSound(); showHostRequestBanner(senderId, senderName); scheduleParticipantsRender(); }
      } else if (!fromDataChannel && msg.type === "screen_share_approved") {
        if (!msg.target || msg.target === clientId) { screenRequestPending = false; screenShareApproved = true; updateControlButtons(); showApprovedBanner(); }
      } else if (!fromDataChannel && msg.type === "screen_share_denied") {
        if (!msg.target || msg.target === clientId) { screenRequestPending = false; screenShareApproved = false; updateControlButtons(); showNoticeBanner(msg.reason || "Screen share request was denied.", "denied", 4500); }
      } else if (msg.type === "host_request_unmute") {
        if ((!msg.target || msg.target === clientId) && (!currentHostId || senderId === currentHostId)) showUnmuteRequestBanner(senderName);
      } else if (msg.type === "caption") { displayCaption(senderName, msg.text); }
      else if (msg.type === "reaction") { showReaction(msg.emoji, senderName, senderId); }
      else if (msg.type === "chat_public") {
        appendChatMessage({ container: publicMessages, senderId, senderName, text: msg.text || "", attachments: msg.attachments || [], isSelf: false });
        playChatSound("receive");
        if (chatPanel.classList.contains("hidden") || activeChatTab !== "public") { unreadPublic++; updateUnreadBadges(); }
      } else if (msg.type === "chat_private") {
        if (msg.target && msg.target !== clientId) return;
        appendChatMessage({ container: privateMessages, senderId, senderName, text: msg.text || "", attachments: msg.attachments || [], isSelf: false, isDm: true, dmLabel: "Private", replyToId: senderId });
        playChatSound("receive");
        const viewingThisSender = !chatPanel.classList.contains("hidden") && activeChatTab === "private" && dmTarget.value === senderId;
        if (!viewingThisSender && senderId) {
          unreadDmByUser[senderId] = (unreadDmByUser[senderId] || 0) + 1;
          refreshDmDropdown();
          updateUnreadBadges();
        }
      }
    }

    function sendRoomData(payload, targetId = null) {
      const fullPayload = { ...payload, msgId: `${clientId}-${Date.now()}-${Math.random().toString(36).slice(2, 7)}`, sender: clientId, sender_name: getDisplayName() };
      if (targetId) fullPayload.target = targetId;
      const dcOnly = lkRoom && lkRoom.state === "connected" && ["caption", "reaction"].includes(payload.type);
      if (!dcOnly) sendSignal(fullPayload);
      if (lkRoom && lkRoom.state === "connected" && ["caption", "reaction", "chat_public", "chat_private"].includes(payload.type)) {
        try { const bytes = new TextEncoder().encode(JSON.stringify(fullPayload)), opts = { reliable: payload.type !== "caption" }; if (targetId) opts.destinationIdentities = [targetId]; lkRoom.localParticipant.publishData(bytes, opts).catch(() => {}); } catch {}
      }
    }
    async function sendChatMessage() {
      if (isSendingChat) return;
      const text = chatInput.value.trim(), filesToSend = [...pendingChatFiles];
      if (!text && filesToSend.length === 0) return;
      if (activeChatTab === "private" && (!dmTarget.value || (!peerNames[dmTarget.value] && !allMeetingMembers[dmTarget.value]))) return alert("Select a participant to send a personal message.");
      isSendingChat = true; sendChatBtn.disabled = true;
      let uploadedAttachments = [];
      try {
        if (filesToSend.length > 0) { sendChatBtn.textContent = "Uploading..."; for (const item of filesToSend) uploadedAttachments.push(await uploadChatFile(item.file)); }
        if (activeChatTab === "public") {
          sendRoomData({ type: "chat_public", text, attachments: uploadedAttachments });
          appendChatMessage({ container: publicMessages, senderId: clientId, senderName: `${getDisplayName()} (You)`, text, attachments: uploadedAttachments, isSelf: true });
        } else {
          const targetId = dmTarget.value;
          const targetLabelName = peerNames[targetId] || allMeetingMembers[targetId]?.name || "User";
          sendRoomData({ type: "chat_private", text, attachments: uploadedAttachments }, targetId);
          appendChatMessage({ container: privateMessages, senderId: clientId, senderName: "You", text, attachments: uploadedAttachments, isSelf: true, isDm: true, dmLabel: `To ${targetLabelName}` });
        }
        playChatSound("send");
        chatInput.value = ""; clearPendingAttachments(); emojiPicker.classList.add("hidden");
      } catch (err) {
        showNoticeBanner(`❌ Attachment upload failed: ${err?.message || err}`, "denied", 4000);
      } finally { isSendingChat = false; sendChatBtn.disabled = false; sendChatBtn.textContent = "Send"; }
    }
    sendChatBtn.onclick = sendChatMessage; chatInput.addEventListener("keydown", (e) => { if (e.key === "Enter" && !e.shiftKey) { e.preventDefault(); sendChatMessage(); } });
    function showReaction(emoji, senderName, tileId) {
      if (reactionLayer.children.length < 20) {
        const el = document.createElement("div"); el.className = "floating-reaction"; el.style.left = `${15 + Math.random() * 70}%`;
        el.innerHTML = `<span class="emoji">${escapeHtml(emoji)}</span><span class="who">${escapeHtml(senderName)}</span>`;
        el.addEventListener("animationend", () => el.remove()); reactionLayer.appendChild(el);
      }
      const tile = document.getElementById(`tile-${tileId}`);
      if (tile) { let b = tile.querySelector(".tile-reaction"); if (!b) { b = document.createElement("div"); b.className = "tile-reaction"; tile.appendChild(b); } b.textContent = emoji; clearTimeout(tileReactionTimers[tileId]); tileReactionTimers[tileId] = setTimeout(() => b.remove(), 3000); }
    }
    document.querySelectorAll(".react-btn").forEach(btn => { btn.onclick = () => { sendRoomData({ type: "reaction", emoji: btn.dataset.emoji }); showReaction(btn.dataset.emoji, getDisplayName(), "local"); }; });
    async function checkDeviceExists(kind) { if (!navigator.mediaDevices?.getUserMedia) return false; if (navigator.mediaDevices.enumerateDevices) return (await navigator.mediaDevices.enumerateDevices()).some(d => d.kind === kind); return true; }
    function handleMediaError(err, typeLabel) {
      if (err.name === "NotFoundError" || err.name === "DevicesNotFoundError" || err.name === "OverconstrainedError") showNoticeBanner(`❌ No ${typeLabel} found on this device.`, "denied", 5000);
      else if (err.name === "NotAllowedError" || err.name === "PermissionDeniedError") showNoticeBanner(`⚠️ ${typeLabel} permission denied in browser settings.`, "denied", 5000);
      else if (err.name === "NotReadableError" || err.name === "TrackStartError") showNoticeBanner(`⚠️ ${typeLabel} is already in use by another app.`, "denied", 5000);
      else showNoticeBanner(`❌ Could not enable ${typeLabel}: ${err.message}`, "denied", 5000);
    }
    /* --- HD Clear Voice, Anti-Feedback Engine & Live Voice FX --- */
    const VOICE_PRESET_INFO = {
      none: { label: "Normal (HD Clear Voice)", defaultPitch: 0 }, deep: { label: "Deep Bass (HD)", defaultPitch: -4.0 },
      anime: { label: "Cute / High (HD)", defaultPitch: 3.5 }, helium: { label: "Chipmunk (HD)", defaultPitch: 6.5 },
      robot: { label: "Robot (Clear)", defaultPitch: -1.0 }, monster: { label: "Monster (Clear)", defaultPitch: -6.0 },
      alien: { label: "Alien (Clear)", defaultPitch: 2.5 }, radio: { label: "Radio / Walkie-Talkie", defaultPitch: 0 },
      echo: { label: "Cavern Echo", defaultPitch: -0.5 }, phone: { label: "Old Phone", defaultPitch: 0 }
    };
    const VOICE_PITCH_WORKLET_CODE = `
      class AntiFeedbackGateProcessor extends AudioWorkletProcessor {
        static get parameterDescriptors() {
          return [
            { name: "antiFeedback", defaultValue: 1, minValue: 0, maxValue: 1, automationRate: "k-rate" },
            { name: "remoteLevel", defaultValue: 0, minValue: 0, maxValue: 1, automationRate: "k-rate" },
            { name: "noiseFloor", defaultValue: 0.011, minValue: 0.0, maxValue: 0.2, automationRate: "k-rate" }
          ];
        }
        constructor() {
          super();
          this.env = 0.0;
          this.gain = 1.0;
          this.holdSamples = 0;
          this.spikeGain = 1.0;
          this.sustainSamples = 0;
          this.howlDuck = 1.0;
        }
        process(inputs, outputs, parameters) {
          const input = inputs[0]?.[0], output = outputs[0]?.[0];
          if (!output) return true;
          if (!input) { output.fill(0); return true; }
          const antiFb = parameters.antiFeedback[0] >= 0.5;
          const remoteLvl = parameters.remoteLevel[0];
          const baseFloor = parameters.noiseFloor[0];
          const remoteActive = remoteLvl > 0.015;
          const dynamicThresh = antiFb
            ? (remoteActive ? Math.max(0.042, baseFloor + Math.min(0.22, remoteLvl * 0.55)) : baseFloor)
            : 0.0;
          const floorGain = (antiFb && remoteActive) ? 0.001 : (antiFb ? 0.018 : 1.0);

          for (let i = 0; i < input.length; i++) {
            const x = input[i];
            const ax = x < 0 ? -x : x;
            if (ax > this.env) this.env = this.env * 0.92 + ax * 0.08;
            else this.env = this.env * 0.9985 + ax * 0.0015;

            if (!antiFb) {
              output[i] = x;
              continue;
            }

            let targetGain = 1.0;
            if (this.env >= dynamicThresh) {
              this.holdSamples = Math.round(sampleRate * (remoteActive ? 0.14 : 0.22));
              targetGain = 1.0;
            } else if (this.holdSamples > 0) {
              this.holdSamples--;
              targetGain = 1.0;
            } else {
              targetGain = floorGain;
            }
            const coeff = targetGain > this.gain ? 0.018 : (remoteActive ? 0.006 : 0.0025);
            this.gain += (targetGain - this.gain) * coeff;

            if (ax > 0.45 || (remoteActive && this.env > 0.22)) {
              this.sustainSamples++;
              if (this.sustainSamples > Math.round(sampleRate * 0.09)) {
                this.howlDuck = Math.max(0.04, this.howlDuck * 0.996);
              }
            } else {
              this.sustainSamples = Math.max(0, this.sustainSamples - 2);
              this.howlDuck = Math.min(1.0, this.howlDuck + 0.0005);
            }

            const yRaw = x * this.gain * this.howlDuck;
            const ay = yRaw < 0 ? -yRaw : yRaw;
            if (ay > 0.68) this.spikeGain = Math.max(0.2, 0.68 / ay);
            else this.spikeGain = Math.min(1.0, this.spikeGain + 0.001);

            const y = yRaw * this.spikeGain;
            output[i] = y > 0.9 ? Math.tanh(y) : (y < -0.9 ? Math.tanh(y) : y);
          }
          return true;
        }
      }
      registerProcessor("hd-voice-gate-processor", AntiFeedbackGateProcessor);

      class PitchShifterProcessor extends AudioWorkletProcessor {
        static get parameterDescriptors() { return [{ name: "pitchRatio", defaultValue: 1, minValue: 0.25, maxValue: 4.0, automationRate: "k-rate" }]; }
        constructor() {
          super();
          this.bufSize = 8192; this.mask = 8191; this.grain = 1024; this.baseDelay = 48;
          this.buf = new Float32Array(this.bufSize);
          this.w = 0; this.p1 = 0.0; this.p2 = 0.5; this.off1 = 0; this.off2 = 0;
        }
        readCubic(pos) {
          const i = Math.floor(pos), t = pos - i, b = this.buf, m = this.mask;
          const y0 = b[(i - 1) & m], y1 = b[i & m], y2 = b[(i + 1) & m], y3 = b[(i + 2) & m];
          const c1 = 0.5 * (y2 - y0);
          const c2 = y0 - 2.5 * y1 + 2.0 * y2 - 0.5 * y3;
          const c3 = 0.5 * (y3 - y0) + 1.5 * (y1 - y2);
          return ((c3 * t + c2) * t + c1) * t + y1;
        }
        findBestOffset(w, refDelay, candBaseDelay) {
          const refIdx = Math.round(w - refDelay), b = this.buf, m = this.mask;
          let bestOff = 0, bestScore = -1e9;
          for (let off = 0; off <= 280; off += 8) {
            const cd = candBaseDelay + off; if (cd < 16 || cd > 4096) continue;
            const cIdx = Math.round(w - cd);
            let err = 0;
            for (let k = 0; k < 64; k += 4) { const d = b[(refIdx - k) & m] - b[(cIdx - k) & m]; err += d * d; }
            if (-err > bestScore) { bestScore = -err; bestOff = off; }
          }
          const lo = Math.max(0, bestOff - 6), hi = Math.min(280, bestOff + 6);
          for (let off = lo; off <= hi; off += 2) {
            const cd = candBaseDelay + off; if (cd < 16 || cd > 4096) continue;
            const cIdx = Math.round(w - cd);
            let err = 0;
            for (let k = 0; k < 64; k += 4) { const d = b[(refIdx - k) & m] - b[(cIdx - k) & m]; err += d * d; }
            if (-err > bestScore) { bestScore = -err; bestOff = off; }
          }
          return bestOff;
        }
        process(inputs, outputs, parameters) {
          const input = inputs[0]?.[0], output = outputs[0]?.[0];
          if (!output) return true;
          if (!input) { output.fill(0); return true; }
          const ratio = parameters.pitchRatio[0];
          if (Math.abs(ratio - 1.0) < 0.002) {
            for (let i = 0; i < output.length; i++) { this.buf[this.w & this.mask] = input[i]; this.w++; output[i] = input[i]; }
            return true;
          }
          const step = (1.0 - ratio) / this.grain, twoPi = 2.0 * Math.PI;
          for (let i = 0; i < input.length; i++) {
            this.buf[this.w & this.mask] = input[i];
            let np1 = this.p1 + step, np2 = this.p2 + step, w1Flag = false, w2Flag = false;
            if (np1 >= 1.0 || np1 < 0.0) { np1 -= Math.floor(np1); w1Flag = true; }
            if (np2 >= 1.0 || np2 < 0.0) { np2 -= Math.floor(np2); w2Flag = true; }
            if (w1Flag) this.off1 = this.findBestOffset(this.w, this.baseDelay + this.off2 + np2 * this.grain, this.baseDelay + np1 * this.grain);
            if (w2Flag) this.off2 = this.findBestOffset(this.w, this.baseDelay + this.off1 + np1 * this.grain, this.baseDelay + this.off2 * this.grain);
            this.p1 = np1; this.p2 = np2;
            const s1 = this.readCubic(this.w - (this.baseDelay + this.off1 + np1 * this.grain));
            const s2 = this.readCubic(this.w - (this.baseDelay + this.off2 + np2 * this.grain));
            const w1 = 0.5 * (1.0 - Math.cos(twoPi * np1));
            const y = s1 * w1 + s2 * (1.0 - w1);
            output[i] = y > 0.99 ? 0.99 : (y < -0.99 ? -0.99 : y);
            this.w++;
          }
          return true;
        }
      }
      registerProcessor("pitch-shifter-processor", PitchShifterProcessor);
    `;

    function canUseVoiceChanger() {
      return allowVoiceChanger || Boolean(isHost && currentHostId === clientId);
    }

    async function enforceVoiceChangerPolicy(showNotice = true) {
      if (!canUseVoiceChanger() && (voicePreset !== "none" || Math.abs(voicePitch) >= 0.1)) {
        voicePreset = "none";
        voicePitch = 0;
        await syncLiveMicOutput();
        if (showNotice) {
          showNoticeBanner("🔒 Host disabled Voice Changer — your voice was reset to Normal.", "denied", 4500);
        }
      } else {
        updateVoiceFxModalUI();
      }
    }

    function updateRemoteAudioMonitor() {
      if (!lkRoom || !micEnabled || !antiFeedbackEnabled || speakerMuted) {
        remoteAudioLevel = 0;
        if (voiceFxGateNode && voiceFxCtx) voiceFxGateNode.parameters.get("remoteLevel")?.setValueAtTime(0, voiceFxCtx.currentTime);
        return;
      }
      let peakLvl = 0;
      for (const p of lkRoom.remoteParticipants.values()) {
        if (typeof p.audioLevel === "number" && p.audioLevel > peakLvl) peakLvl = p.audioLevel;
        if (p.isSpeaking && peakLvl < 0.2) peakLvl = 0.2;
      }
      for (const id of lkSpeakingIds) {
        if (id !== "local" && peakLvl < 0.2) peakLvl = 0.2;
      }
      if (peakLvl > remoteAudioLevel) remoteAudioLevel = remoteAudioLevel * 0.3 + peakLvl * 0.7;
      else remoteAudioLevel = remoteAudioLevel * 0.85 + peakLvl * 0.15;

      if (voiceFxGateNode && voiceFxCtx) {
        voiceFxGateNode.parameters.get("remoteLevel")?.setValueAtTime(Math.min(1, remoteAudioLevel), voiceFxCtx.currentTime);
      }
    }
    function startRemoteAudioMonitor() {
      if (remoteMonitorTimer) return;
      remoteMonitorTimer = setInterval(updateRemoteAudioMonitor, 25);
    }
    function stopRemoteAudioMonitor() {
      if (remoteMonitorTimer) { clearInterval(remoteMonitorTimer); remoteMonitorTimer = null; }
      remoteMonitorSources.clear();
      if (remoteMonitorCtx) { remoteMonitorCtx.close().catch(() => {}); remoteMonitorCtx = null; }
      remoteAudioLevel = 0;
    }

    function needsVoiceFxPipeline() {
      const effectiveChanger = canUseVoiceChanger() && (voicePreset !== "none" || Math.abs(voicePitch) >= 0.1);
      return antiFeedbackEnabled || hdVoiceEnabled || effectiveChanger || voiceMonitorSelf;
    }
    function saveVoiceFxPrefs() {
      try {
        localStorage.setItem("vc_anti_feedback", antiFeedbackEnabled ? "1" : "0");
        localStorage.setItem("vc_hd_voice", hdVoiceEnabled ? "1" : "0");
        if (canUseVoiceChanger()) {
          localStorage.setItem("vc_voice_preset", voicePreset);
          localStorage.setItem("vc_voice_pitch", String(voicePitch));
        }
      } catch {}
    }
    function makeDistortionCurve(amount = 10) {
      const n = 256, curve = new Float32Array(n);
      for (let i = 0; i < n; i++) { const x = (i * 2) / n - 1; curve[i] = ((3 + amount) * x * 20 * (Math.PI / 180)) / (Math.PI + amount * Math.abs(x)); }
      return curve;
    }
    async function ensureVoiceWorklet(ctx) {
      if (voiceFxWorkletLoaded) return true; if (!ctx?.audioWorklet) return false;
      if (voiceFxWorkletLoading) return voiceFxWorkletLoading;
      voiceFxWorkletLoading = (async () => {
        try {
          const url = URL.createObjectURL(new Blob([VOICE_PITCH_WORKLET_CODE], { type: "application/javascript" }));
          await ctx.audioWorklet.addModule(url); URL.revokeObjectURL(url); voiceFxWorkletLoaded = true; return true;
        } catch { return false; } finally { voiceFxWorkletLoading = null; }
      })();
      return voiceFxWorkletLoading;
    }
    function clearVoiceFxGraph() {
      if (voiceFxOscNode) { try { voiceFxOscNode.stop(); } catch {} voiceFxOscNode = null; }
      for (const n of voiceFxActiveNodes) { try { n.disconnect(); } catch {} }
      voiceFxActiveNodes = []; voiceFxPitchNode = null; voiceFxGateNode = null;
      if (voiceFxSource) { try { voiceFxSource.disconnect(); } catch {} }
    }
    function stopVoiceFxMeter() { if (voiceFxMeterTimer) { clearInterval(voiceFxMeterTimer); voiceFxMeterTimer = null; } if (vfxMeterFill) vfxMeterFill.style.width = "0%"; }
    function startVoiceFxMeter() {
      if (voiceFxMeterTimer || !voiceFxDryAnalyser || voiceFxModal.classList.contains("hidden")) return;
      const buf = new Uint8Array(voiceFxDryAnalyser.frequencyBinCount);
      voiceFxMeterTimer = setInterval(() => {
        if (!voiceFxDryAnalyser || voiceFxModal.classList.contains("hidden") || !micEnabled) { vfxMeterFill.style.width = "0%"; return; }
        voiceFxDryAnalyser.getByteFrequencyData(buf); let sum = 0; for (let i = 0; i < buf.length; i++) sum += buf[i];
        vfxMeterFill.style.width = `${Math.min(100, Math.round((sum / buf.length) * 2.2))}%`;
      }, 60);
    }
    function stopVoiceFxPipeline() {
      stopRemoteAudioMonitor();
      stopVoiceFxMeter(); clearVoiceFxGraph();
      if (voiceFxMonitorGain) { try { voiceFxMonitorGain.disconnect(); } catch {} voiceFxMonitorGain = null; }
      if (voiceFxDryAnalyser) { try { voiceFxDryAnalyser.disconnect(); } catch {} voiceFxDryAnalyser = null; }
      if (voiceFxDest) { try { voiceFxDest.stream.getTracks().forEach(t => t.stop()); } catch {} voiceFxDest = null; }
      voiceFxSource = null; if (voiceFxCtx) { voiceFxCtx.close().catch(() => {}); voiceFxCtx = null; }
      voiceFxWorkletLoaded = false; voiceFxWorkletLoading = null;
    }
    function stopRawMicStream() { if (rawMicStream) { rawMicStream.getTracks().forEach(t => t.stop()); rawMicStream = null; } }
    async function rebuildVoiceFxGraph() {
      if (!rawMicStream || !rawMicStream.active) return null;
      if (!canUseVoiceChanger()) { voicePreset = "none"; voicePitch = 0; }
      const AudioCtx = window.AudioContext || window.webkitAudioContext;
      if (!voiceFxCtx || voiceFxCtx.state === "closed") { voiceFxCtx = new AudioCtx({ latencyHint: "interactive", sampleRate: 48000 }); voiceFxWorkletLoaded = false; }
      if (voiceFxCtx.state === "suspended") await voiceFxCtx.resume().catch(() => {});
      if (!voiceFxDest) voiceFxDest = voiceFxCtx.createMediaStreamDestination();
      if (!voiceFxMonitorGain) { voiceFxMonitorGain = voiceFxCtx.createGain(); voiceFxMonitorGain.connect(voiceFxCtx.destination); }
      const safeMonitorGain = (voiceMonitorSelf && !antiFeedbackEnabled) ? 0.85 : (voiceMonitorSelf ? 0.55 : 0.0);
      voiceFxMonitorGain.gain.setTargetAtTime(safeMonitorGain, voiceFxCtx.currentTime, 0.02);
      const micTrack = rawMicStream.getAudioTracks()[0]; if (!micTrack) return null;
      if (!voiceFxSource || voiceFxSource.mediaStream?.getAudioTracks()[0] !== micTrack) {
        if (voiceFxSource) { try { voiceFxSource.disconnect(); } catch {} }
        voiceFxSource = voiceFxCtx.createMediaStreamSource(new MediaStream([micTrack]));
      }
      if (!voiceFxDryAnalyser) { voiceFxDryAnalyser = voiceFxCtx.createAnalyser(); voiceFxDryAnalyser.fftSize = 128; }
      clearVoiceFxGraph();

      const trackNode = (n) => { voiceFxActiveNodes.push(n); return n; };
      const preHp = trackNode(voiceFxCtx.createBiquadFilter());
      preHp.type = "highpass"; preHp.frequency.value = antiFeedbackEnabled ? 110 : 80; preHp.Q.value = 0.75;
      voiceFxSource.connect(preHp);
      let head = preHp;

      const workletOk = await ensureVoiceWorklet(voiceFxCtx);
      if (workletOk && antiFeedbackEnabled) {
        const gateNode = trackNode(new AudioWorkletNode(voiceFxCtx, "hd-voice-gate-processor"));
        gateNode.parameters.get("antiFeedback").value = 1;
        gateNode.parameters.get("remoteLevel").value = remoteAudioLevel;
        gateNode.parameters.get("noiseFloor").value = 0.011;
        voiceFxGateNode = gateNode;
        head.connect(gateNode);
        head = gateNode;
        startRemoteAudioMonitor();
      } else {
        stopRemoteAudioMonitor();
      }

      if (antiFeedbackEnabled) {
        const deWhistle = trackNode(voiceFxCtx.createBiquadFilter());
        deWhistle.type = "peaking"; deWhistle.frequency.value = 4600; deWhistle.Q.value = 1.8; deWhistle.gain.value = -4.0;
        const antiSquealLp = trackNode(voiceFxCtx.createBiquadFilter());
        antiSquealLp.type = "lowpass"; antiSquealLp.frequency.value = 10500; antiSquealLp.Q.value = 0.7;
        head.connect(deWhistle); deWhistle.connect(antiSquealLp); head = antiSquealLp;
      }

      if (hdVoiceEnabled && voicePreset === "none") {
        const warmth = trackNode(voiceFxCtx.createBiquadFilter());
        warmth.type = "peaking"; warmth.frequency.value = 240; warmth.Q.value = 0.9; warmth.gain.value = 2.0;
        const clarity = trackNode(voiceFxCtx.createBiquadFilter());
        clarity.type = "peaking"; clarity.frequency.value = 2600; clarity.Q.value = 1.1; clarity.gain.value = 2.8;
        head.connect(warmth); warmth.connect(clarity); head = clarity;
      }

      if (workletOk && (voicePreset !== "none" || Math.abs(voicePitch) >= 0.1)) {
        const pitchNode = trackNode(new AudioWorkletNode(voiceFxCtx, "pitch-shifter-processor"));
        pitchNode.parameters.get("pitchRatio").value = Math.pow(2, voicePitch / 12);
        voiceFxPitchNode = pitchNode; head.connect(pitchNode); head = pitchNode;
      }
      if (voicePreset === "deep") {
        const low = trackNode(voiceFxCtx.createBiquadFilter()); low.type = "lowshelf"; low.frequency.value = 175; low.gain.value = 5.0;
        const pres = trackNode(voiceFxCtx.createBiquadFilter()); pres.type = "peaking"; pres.frequency.value = 2600; pres.Q.value = 1.2; pres.gain.value = 3.0;
        head.connect(low); low.connect(pres); head = pres;
      } else if (voicePreset === "anime") {
        const hp = trackNode(voiceFxCtx.createBiquadFilter()); hp.type = "highpass"; hp.frequency.value = 130;
        const bright = trackNode(voiceFxCtx.createBiquadFilter()); bright.type = "highshelf"; bright.frequency.value = 2500; bright.gain.value = 3.5;
        head.connect(hp); hp.connect(bright); head = bright;
      } else if (voicePreset === "helium") {
        const hp = trackNode(voiceFxCtx.createBiquadFilter()); hp.type = "highpass"; hp.frequency.value = 180;
        const bright = trackNode(voiceFxCtx.createBiquadFilter()); bright.type = "highshelf"; bright.frequency.value = 2800; bright.gain.value = 4.5;
        head.connect(hp); hp.connect(bright); head = bright;
      } else if (voicePreset === "robot") {
        const mix = trackNode(voiceFxCtx.createGain()); mix.gain.value = 1.0;
        const dry = trackNode(voiceFxCtx.createGain()); dry.gain.value = 0.45;
        const modGain = trackNode(voiceFxCtx.createGain()); modGain.gain.value = 0.55;
        const osc = voiceFxCtx.createOscillator(); osc.type = "sine"; osc.frequency.value = 60;
        const oscDepth = trackNode(voiceFxCtx.createGain()); oscDepth.gain.value = 0.45;
        osc.connect(oscDepth); oscDepth.connect(modGain.gain); osc.start(); voiceFxOscNode = osc;
        const peak = trackNode(voiceFxCtx.createBiquadFilter()); peak.type = "peaking"; peak.frequency.value = 1400; peak.Q.value = 1.8; peak.gain.value = 4.5;
        head.connect(dry); dry.connect(mix);
        head.connect(modGain); modGain.connect(peak); peak.connect(mix);
        head = mix;
      } else if (voicePreset === "monster") {
        const low = trackNode(voiceFxCtx.createBiquadFilter()); low.type = "lowshelf"; low.frequency.value = 150; low.gain.value = 6.5;
        const shaper = trackNode(voiceFxCtx.createWaveShaper()); shaper.curve = makeDistortionCurve(8);
        const mix = trackNode(voiceFxCtx.createGain()); mix.gain.value = 0.92;
        const delay = trackNode(voiceFxCtx.createDelay(0.2)); delay.delayTime.value = 0.025;
        const wet = trackNode(voiceFxCtx.createGain()); wet.gain.value = 0.25;
        head.connect(low); low.connect(shaper); shaper.connect(mix); shaper.connect(delay); delay.connect(wet); wet.connect(mix); head = mix;
      } else if (voicePreset === "alien") {
        const mix = trackNode(voiceFxCtx.createGain()); mix.gain.value = 1.0;
        const modGain = trackNode(voiceFxCtx.createGain()); modGain.gain.value = 0.72;
        const osc = voiceFxCtx.createOscillator(); osc.type = "sine"; osc.frequency.value = 22;
        const oscDepth = trackNode(voiceFxCtx.createGain()); oscDepth.gain.value = 0.35;
        osc.connect(oscDepth); oscDepth.connect(modGain.gain); osc.start(); voiceFxOscNode = osc;
        const delay = trackNode(voiceFxCtx.createDelay(0.2)); delay.delayTime.value = 0.045;
        const fb = trackNode(voiceFxCtx.createGain()); fb.gain.value = 0.3;
        head.connect(modGain); modGain.connect(mix); modGain.connect(delay); delay.connect(fb); fb.connect(delay); delay.connect(mix); head = mix;
      } else if (voicePreset === "radio") {
        const hp = trackNode(voiceFxCtx.createBiquadFilter()); hp.type = "highpass"; hp.frequency.value = 420;
        const lp = trackNode(voiceFxCtx.createBiquadFilter()); lp.type = "lowpass"; lp.frequency.value = 2800;
        const shaper = trackNode(voiceFxCtx.createWaveShaper()); shaper.curve = makeDistortionCurve(7);
        head.connect(hp); hp.connect(lp); lp.connect(shaper); head = shaper;
      } else if (voicePreset === "echo") {
        const mix = trackNode(voiceFxCtx.createGain()); mix.gain.value = 0.95;
        const delay = trackNode(voiceFxCtx.createDelay(1.0)); delay.delayTime.value = 0.26;
        const fb = trackNode(voiceFxCtx.createGain()); fb.gain.value = 0.36;
        const wet = trackNode(voiceFxCtx.createGain()); wet.gain.value = 0.42;
        head.connect(mix); head.connect(delay); delay.connect(fb); fb.connect(delay); delay.connect(wet); wet.connect(mix); head = mix;
      } else if (voicePreset === "phone") {
        const hp = trackNode(voiceFxCtx.createBiquadFilter()); hp.type = "highpass"; hp.frequency.value = 520;
        const lp = trackNode(voiceFxCtx.createBiquadFilter()); lp.type = "lowpass"; lp.frequency.value = 2400;
        const peak = trackNode(voiceFxCtx.createBiquadFilter()); peak.type = "peaking"; peak.frequency.value = 1400; peak.Q.value = 1.6; peak.gain.value = 4.5;
        head.connect(hp); hp.connect(lp); lp.connect(peak); head = peak;
      }
      const comp = trackNode(voiceFxCtx.createDynamicsCompressor());
      comp.threshold.value = -16; comp.knee.value = 10; comp.ratio.value = 2.2; comp.attack.value = 0.004; comp.release.value = 0.16;
      const outGain = trackNode(voiceFxCtx.createGain()); outGain.gain.value = 1.0;
      head.connect(comp); comp.connect(outGain);
      outGain.connect(voiceFxDryAnalyser); outGain.connect(voiceFxDest); outGain.connect(voiceFxMonitorGain);
      startVoiceFxMeter();
      return voiceFxDest.stream.getAudioTracks()[0] || null;
    }
    async function syncLiveMicOutput() {
      if (!canUseVoiceChanger()) { voicePreset = "none"; voicePitch = 0; }
      updateVoiceFxModalUI();
      if (!micEnabled || !rawMicStream) return;
      const rawTrack = rawMicStream.getAudioTracks()[0]; if (!rawTrack) return;
      let nextTrack = rawTrack;
      if (needsVoiceFxPipeline()) { const processed = await rebuildVoiceFxGraph(); if (processed) nextTrack = processed; }
      else stopVoiceFxPipeline();
      startLocalVoiceMonitor(nextTrack);
      const micPublishOpts = {
        source: LivekitClient.Track.Source.Microphone,
        audioPreset: { maxBitrate: 96_000, priority: "high" },
        dtx: true,
        red: true
      };
      if (lkRoom && lkRoom.state === "connected") {
        const pub = lkRoom.localParticipant.getTrackPublication(LivekitClient.Track.Source.Microphone);
        if (pub?.track) {
          if (pub.track.mediaStreamTrack !== nextTrack) {
            const wasRaw = pub.track.mediaStreamTrack === rawTrack;
            try { await lkRoom.localParticipant.unpublishTrack(pub.track, !wasRaw); } catch {}
            await lkRoom.localParticipant.publishTrack(nextTrack, micPublishOpts);
          }
        } else {
          await lkRoom.localParticipant.publishTrack(nextTrack, micPublishOpts);
        }
        syncAllAudioToRecorder(); if (captionsEnabled) { startSpeechRecognition(); syncWhisperAudioTracks(); }
      }
      updateControlButtons();
    }
    function updateVoiceFxModalUI() {
      const lockedByHost = !canUseVoiceChanger();
      const effectivePreset = lockedByHost ? "none" : voicePreset;
      const effectivePitch = lockedByHost ? 0 : voicePitch;
      const fxActive = effectivePreset !== "none" || Math.abs(effectivePitch) >= 0.1 || voiceMonitorSelf;
      const info = VOICE_PRESET_INFO[effectivePreset] || VOICE_PRESET_INFO.none;
      if (vfxHostLockedBanner) vfxHostLockedBanner.classList.toggle("hidden", !lockedByHost);
      document.querySelectorAll("#vfx-preset-grid .fx-chip").forEach(b => {
        b.classList.toggle("active-fx", b.dataset.vfx === effectivePreset);
        b.disabled = lockedByHost;
      });
      if (vfxAntiFbChk) vfxAntiFbChk.checked = antiFeedbackEnabled;
      if (vfxHdVoiceChk) vfxHdVoiceChk.checked = hdVoiceEnabled;
      if (popoverAntiFbBtn) {
        popoverAntiFbBtn.textContent = antiFeedbackEnabled ? "🛡️ Anti-Feedback: ON" : "🛡️ Anti-Feedback: OFF";
        popoverAntiFbBtn.classList.toggle("selected-mic", antiFeedbackEnabled);
      }
      vfxPitchSlider.value = String(effectivePitch);
      vfxPitchSlider.disabled = lockedByHost;
      vfxPitchLabel.textContent = `${effectivePitch > 0 ? "+" : ""}${effectivePitch} st`;
      vfxMonitorChk.checked = voiceMonitorSelf;
      const strictHostNote = (!allowVoiceChanger && isHost && currentHostId === clientId) ? " • 🔒 Participants Locked" : "";
      vfxStatusPill.textContent = lockedByHost
        ? "Preset: Normal (Disabled by Host)"
        : `Preset: ${info.label}${antiFeedbackEnabled ? " • 🛡️ Anti-FB" : ""}${strictHostNote}`;
      vfxMicState.textContent = micEnabled ? (fxActive ? "🎙️ FX Live" : (hdVoiceEnabled || antiFeedbackEnabled ? "✨ HD Mic Live" : "🎤 Mic Live")) : "🔇 Mic Off";
      vfxEnableMicBtn.classList.toggle("hidden", micEnabled || (sessionFormat === "webinar" && myWebinarRole === "attendee"));
      if (voiceFxBtn) {
        voiceFxBtn.classList.toggle("active", fxActive || antiFeedbackEnabled);
        voiceFxBtn.textContent = lockedByHost ? "🔒 Voice FX (Off)" : "🎙️ Voice FX";
      }
      if (modalVfxBtn) {
        modalVfxBtn.classList.toggle("active", fxActive);
        modalVfxBtn.textContent = lockedByHost ? "🔒 Voice FX" : "🎙️ Voice FX";
      }
      if (popoverVfxBtn) popoverVfxBtn.classList.toggle("selected-mic", fxActive);
    }
    function openVoiceFxModal() { controlsDock.classList.remove("more-open"); micPopover.classList.add("hidden"); voiceFxModal.classList.remove("hidden"); updateVoiceFxModalUI(); if (micEnabled) startVoiceFxMeter(); }
    if (voiceFxBtn) voiceFxBtn.onclick = openVoiceFxModal; if (modalVfxBtn) modalVfxBtn.onclick = openVoiceFxModal; if (popoverVfxBtn) popoverVfxBtn.onclick = openVoiceFxModal;
    vfxCloseBtn.onclick = () => {
      voiceFxModal.classList.add("hidden"); stopVoiceFxMeter();
      if (voiceMonitorSelf) { voiceMonitorSelf = false; if (voiceFxMonitorGain && voiceFxCtx) voiceFxMonitorGain.gain.setTargetAtTime(0, voiceFxCtx.currentTime, 0.02); updateVoiceFxModalUI(); }
    };
    voiceFxModal.onclick = (e) => { if (e.target === voiceFxModal) vfxCloseBtn.click(); };
    vfxEnableMicBtn.onclick = async () => { await enableMicrophone(); };
    if (vfxAntiFbChk) vfxAntiFbChk.onchange = async () => { antiFeedbackEnabled = vfxAntiFbChk.checked; saveVoiceFxPrefs(); await syncLiveMicOutput(); };
    if (vfxHdVoiceChk) vfxHdVoiceChk.onchange = async () => { hdVoiceEnabled = vfxHdVoiceChk.checked; saveVoiceFxPrefs(); await syncLiveMicOutput(); };
    if (popoverAntiFbBtn) {
      popoverAntiFbBtn.onclick = async () => {
        antiFeedbackEnabled = !antiFeedbackEnabled;
        saveVoiceFxPrefs();
        await syncLiveMicOutput();
        showNoticeBanner(antiFeedbackEnabled ? "🛡️ Anti-Feedback ON — safe for mic + speaker with HD voice." : "⚠️ Anti-Feedback OFF (recommended only with headphones).", antiFeedbackEnabled ? "approved" : "", 3000);
      };
    }
    document.querySelectorAll("#vfx-preset-grid .fx-chip[data-vfx]").forEach(btn => {
      btn.onclick = async () => {
        if (!canUseVoiceChanger()) {
          showNoticeBanner("🔒 Voice changer has been disabled by the meeting host.", "denied", 3000);
          updateVoiceFxModalUI();
          return;
        }
        voicePreset = btn.dataset.vfx;
        voicePitch = (VOICE_PRESET_INFO[voicePreset] || VOICE_PRESET_INFO.none).defaultPitch;
        saveVoiceFxPrefs();
        await syncLiveMicOutput();
      };
    });
    vfxPitchSlider.oninput = async () => {
      if (!canUseVoiceChanger()) {
        vfxPitchSlider.value = "0";
        showNoticeBanner("🔒 Voice changer has been disabled by the meeting host.", "denied", 3000);
        updateVoiceFxModalUI();
        return;
      }
      voicePitch = Number(vfxPitchSlider.value || 0); saveVoiceFxPrefs();
      if (voiceFxPitchNode && voiceFxCtx) { voiceFxPitchNode.parameters.get("pitchRatio").setTargetAtTime(Math.pow(2, voicePitch / 12), voiceFxCtx.currentTime, 0.02); updateVoiceFxModalUI(); }
      else await syncLiveMicOutput();
    };
    vfxMonitorChk.onchange = async () => {
      voiceMonitorSelf = vfxMonitorChk.checked;
      if (voiceMonitorSelf && !micEnabled) await enableMicrophone();
      else if (voiceFxMonitorGain && voiceFxCtx) {
        const g = (voiceMonitorSelf && !antiFeedbackEnabled) ? 0.85 : (voiceMonitorSelf ? 0.55 : 0.0);
        voiceFxMonitorGain.gain.setTargetAtTime(g, voiceFxCtx.currentTime, 0.02); updateVoiceFxModalUI();
      } else await syncLiveMicOutput();
    };
    vfxResetBtn.onclick = async () => { voicePreset = "none"; voicePitch = 0; voiceMonitorSelf = false; antiFeedbackEnabled = true; hdVoiceEnabled = true; saveVoiceFxPrefs(); await syncLiveMicOutput(); };

    async function enableMicrophone() {
      if (sessionFormat === "webinar" && myWebinarRole === "attendee") {
        showNoticeBanner("👁️ You are a Webinar Attendee (listen-only). Ask the host to promote you to Panelist to speak.", "", 3500);
        return false;
      }
      if (!navigator.mediaDevices?.getUserMedia) { showNoticeBanner("❌ Microphone is not supported in this browser. Using Computer Speaker Only.", "denied"); return false; }
      try {
        if (!rawMicStream || !rawMicStream.active || rawMicStream.getAudioTracks()[0]?.readyState === "ended") {
          stopRawMicStream(); rawMicStream = await navigator.mediaDevices.getUserMedia({ audio: MIC_CONSTRAINTS });
        }
        if (!canUseVoiceChanger()) { voicePreset = "none"; voicePitch = 0; }
        wantMicOnJoin = true; micEnabled = true;
        document.getElementById("unmute-request-banner")?.remove();
        unmuteRequestModal?.classList.add("hidden");
        await syncLiveMicOutput();
        updateControlButtons(); updateMediaSession(); return true;
      } catch (err) {
        handleMediaError(err, "microphone"); micEnabled = false; wantMicOnJoin = false;
        stopVoiceFxPipeline(); stopRawMicStream(); updateVoiceFxModalUI(); updateControlButtons(); return false;
      }
    }
    async function useSpeakerOnly() {
      wantMicOnJoin = false; micEnabled = false; stopLocalVoiceMonitor(); stopSpeechRecognition();
      if (lkRoom) {
        const pub = lkRoom.localParticipant.getTrackPublication(LivekitClient.Track.Source.Microphone);
        if (pub?.track) { try { await lkRoom.localParticipant.unpublishTrack(pub.track, true); } catch {} }
        try { await lkRoom.localParticipant.setMicrophoneEnabled(false); } catch {}
      }
      stopVoiceFxPipeline(); stopRawMicStream();
      if (captionsEnabled) startWhisperCaptions(); syncWhisperAudioTracks(); updateVoiceFxModalUI(); updateControlButtons(); updateMediaSession();
    }

    function needsFxPipeline() { return camBgMode !== "none" || camStyle !== "none" || camEffect !== "none" || camMirror; }
    function needsSegmentation() { return camBgMode !== "none"; }
    function saveCamFxPrefs() {
      try { localStorage.setItem("vc_cam_bg_mode", camBgMode); localStorage.setItem("vc_cam_bg_color", camBgColor); localStorage.setItem("vc_cam_style", camStyle); localStorage.setItem("vc_cam_effect", camEffect); localStorage.setItem("vc_cam_mirror", camMirror ? "1" : "0"); } catch {}
    }
    function loadCustomBgImage(dataUrl) { if (!dataUrl) { customBgImg = null; return; } const img = new Image(); img.onload = () => { customBgImg = img; }; img.src = dataUrl; }
    if (camBgCustomUrl) loadCustomBgImage(camBgCustomUrl);
    function getStyleCssFilter(style) {
      switch (style) {
        case "beauty": return "brightness(1.07) contrast(0.96) saturate(1.1) sepia(0.05)";
        case "warm": return "sepia(0.18) saturate(1.2) brightness(1.04)";
        case "cool": return "hue-rotate(10deg) saturate(1.06) brightness(1.02) contrast(1.06)";
        case "vivid": return "saturate(1.42) contrast(1.12) brightness(1.03)";
        case "bw": return "grayscale(1) contrast(1.18) brightness(1.03)";
        case "sepia": return "sepia(0.85) contrast(1.06) brightness(0.98)";
        case "contrast": return "contrast(1.3) saturate(1.12)";
        default: return "none";
      }
    }
    function getPresetBgCanvas(name, w, h) {
      const key = `${name}:${w}x${h}`; if (presetBgCache[key]) return presetBgCache[key];
      const c = document.createElement("canvas"); c.width = w; c.height = h; const ctx = c.getContext("2d");
      if (name === "office") {
        const g = ctx.createLinearGradient(0, 0, w, h); g.addColorStop(0, "#1e293b"); g.addColorStop(0.55, "#334155"); g.addColorStop(1, "#0f172a");
        ctx.fillStyle = g; ctx.fillRect(0, 0, w, h);
        ctx.fillStyle = "rgba(255, 255, 255, 0.06)"; ctx.fillRect(w * 0.08, h * 0.1, w * 0.28, h * 0.65);
        ctx.fillStyle = "rgba(147, 197, 253, 0.12)"; ctx.fillRect(w * 0.1, h * 0.12, w * 0.24, h * 0.61);
        ctx.fillStyle = "rgba(255, 255, 255, 0.04)"; ctx.fillRect(w * 0.65, h * 0.18, w * 0.28, h * 0.04); ctx.fillRect(w * 0.65, h * 0.42, w * 0.28, h * 0.04);
        ctx.fillStyle = "rgba(180, 120, 70, 0.28)"; ctx.fillRect(0, h * 0.82, w, h * 0.18);
      } else if (name === "neon") {
        const g = ctx.createLinearGradient(0, 0, 0, h); g.addColorStop(0, "#090218"); g.addColorStop(0.55, "#1e0b36"); g.addColorStop(1, "#06112b");
        ctx.fillStyle = g; ctx.fillRect(0, 0, w, h);
        for (let i = 0; i < 10; i++) { ctx.beginPath(); ctx.arc(((i * 173) % w), ((i * 97) % (h * 0.7)), 30 + (i % 4) * 28, 0, Math.PI * 2); ctx.fillStyle = i % 2 === 0 ? "rgba(236, 72, 153, 0.16)" : "rgba(34, 211, 238, 0.16)"; ctx.fill(); }
        ctx.strokeStyle = "rgba(34, 211, 238, 0.28)"; ctx.lineWidth = 2;
        for (let y = h * 0.62; y < h; y += 28) { ctx.beginPath(); ctx.moveTo(0, y); ctx.lineTo(w, y); ctx.stroke(); }
        for (let x = -w; x < w * 2; x += 90) { ctx.beginPath(); ctx.moveTo(w / 2, h * 0.62); ctx.lineTo(x, h); ctx.stroke(); }
      } else if (name === "sunset") {
        const g = ctx.createLinearGradient(0, 0, 0, h); g.addColorStop(0, "#311042"); g.addColorStop(0.4, "#be185d"); g.addColorStop(0.68, "#f97316"); g.addColorStop(0.7, "#1e1b4b"); g.addColorStop(1, "#0f172a");
        ctx.fillStyle = g; ctx.fillRect(0, 0, w, h);
        ctx.beginPath(); ctx.arc(w * 0.72, h * 0.45, Math.min(w, h) * 0.14, 0, Math.PI * 2); ctx.fillStyle = "rgba(254, 240, 138, 0.85)"; ctx.fill();
      } else {
        const g = ctx.createLinearGradient(0, 0, 0, h); g.addColorStop(0, "#020617"); g.addColorStop(0.6, "#0f172a"); g.addColorStop(1, "#022c22");
        ctx.fillStyle = g; ctx.fillRect(0, 0, w, h);
        const a1 = ctx.createRadialGradient(w * 0.3, h * 0.3, 10, w * 0.35, h * 0.35, w * 0.5);
        a1.addColorStop(0, "rgba(52, 211, 153, 0.45)"); a1.addColorStop(0.5, "rgba(167, 139, 250, 0.25)"); a1.addColorStop(1, "rgba(0,0,0,0)");
        ctx.fillStyle = a1; ctx.fillRect(0, 0, w, h);
        ctx.fillStyle = "rgba(255,255,255,0.75)"; for (let i = 0; i < 55; i++) ctx.fillRect((i * 199) % w, (i * 83) % (h * 0.75), (i % 3) + 1, (i % 3) + 1);
      }
      presetBgCache[key] = c; return c;
    }
    function ensureSelfieSegmentation() {
      if (selfieSeg) return Promise.resolve(selfieSeg);
      if (segInitPromise) return segInitPromise;
      if (typeof SelfieSegmentation === "undefined") { updateFxModalUI(); return Promise.resolve(null); }
      segInitPromise = (async () => {
        try {
          const seg = new SelfieSegmentation({ locateFile: (file) => `https://cdn.jsdelivr.net/npm/@mediapipe/selfie_segmentation/${file}` });
          seg.setOptions({ modelSelection: 1 });
          seg.onResults((results) => {
            segBusy = false; if (!results?.segmentationMask) return;
            if (!segMaskCanvas) { segMaskCanvas = document.createElement("canvas"); segMaskCtx = segMaskCanvas.getContext("2d"); }
            const mw = results.segmentationMask.width || 256, mh = results.segmentationMask.height || 144;
            if (segMaskCanvas.width !== mw || segMaskCanvas.height !== mh) { segMaskCanvas.width = mw; segMaskCanvas.height = mh; }
            segMaskCtx.clearRect(0, 0, mw, mh); segMaskCtx.drawImage(results.segmentationMask, 0, 0, mw, mh);
            if (!segReady) { segReady = true; updateFxModalUI(); }
          });
          selfieSeg = seg; updateFxModalUI(); return seg;
        } catch { segBusy = false; updateFxModalUI(); return null; }
      })();
      return segInitPromise;
    }
    function initFxParticles(w, h) {
      fxParticles.length = 0;
      const colors = ["#f43f5e", "#3b82f6", "#22c55e", "#eab308", "#a855f7", "#06b6d4"];
      for (let i = 0; i < 28; i++) fxParticles.push({ x: Math.random() * w, y: Math.random() * h, vx: (Math.random() - 0.5) * 1.4, vy: 1 + Math.random() * 2.2, size: 4 + Math.random() * 7, phase: Math.random() * Math.PI * 2, color: colors[i % colors.length] });
    }
    function drawCamEffectOverlay(ctx, w, h, effect, nowMs) {
      if (!effect || effect === "none") return;
      if (fxParticles.length === 0) initFxParticles(w, h);
      ctx.save();
      if (effect === "vignette") {
        const g = ctx.createRadialGradient(w / 2, h / 2, Math.min(w, h) * 0.22, w / 2, h / 2, Math.max(w, h) * 0.58);
        g.addColorStop(0, "rgba(0,0,0,0)"); g.addColorStop(0.55, "rgba(0,0,0,0.28)"); g.addColorStop(1, "rgba(0,0,0,0.88)");
        ctx.fillStyle = g; ctx.fillRect(0, 0, w, h);
      } else if (effect === "cinema-bars") {
        const barH = Math.round(h * 0.13); ctx.fillStyle = "#000000"; ctx.fillRect(0, 0, w, barH); ctx.fillRect(0, h - barH, w, barH);
        ctx.fillStyle = "rgba(255,255,255,0.14)"; ctx.fillRect(0, barH, w, 1); ctx.fillRect(0, h - barH - 1, w, 1);
      } else if (effect === "neon-frame") {
        ctx.lineWidth = 8; ctx.shadowBlur = 16; ctx.strokeStyle = "#22d3ee"; ctx.shadowColor = "#22d3ee"; ctx.strokeRect(8, 8, w - 16, h - 16);
        ctx.lineWidth = 3; ctx.strokeStyle = "#ec4899"; ctx.shadowColor = "#ec4899"; ctx.strokeRect(16, 16, w - 32, h - 32);
      } else if (effect === "sparkles") {
        for (const p of fxParticles) {
          const alpha = 0.25 + 0.75 * Math.abs(Math.sin(nowMs * 0.004 + p.phase));
          ctx.fillStyle = `rgba(253, 224, 71, ${alpha.toFixed(2)})`;
          ctx.beginPath(); ctx.arc(p.x % w, p.y % h, p.size * 0.35, 0, Math.PI * 2); ctx.fill();
          ctx.fillRect((p.x % w) - p.size * 0.8, (p.y % h) - 1, p.size * 1.6, 2); ctx.fillRect((p.x % w) - 1, (p.y % h) - p.size * 0.8, 2, p.size * 1.6);
        }
      } else if (effect === "snow") {
        ctx.fillStyle = "rgba(255, 255, 255, 0.88)";
        for (const p of fxParticles) { p.y = (p.y + p.vy) % h; p.x = (p.x + Math.sin(nowMs * 0.002 + p.phase) * 0.8 + w) % w; ctx.beginPath(); ctx.arc(p.x, p.y, p.size * 0.42, 0, Math.PI * 2); ctx.fill(); }
      } else if (effect === "confetti") {
        for (const p of fxParticles) { p.y = (p.y + p.vy * 1.35) % h; p.x = (p.x + p.vx + w) % w; ctx.save(); ctx.translate(p.x, p.y); ctx.rotate(nowMs * 0.005 + p.phase); ctx.fillStyle = p.color; ctx.fillRect(-p.size * 0.5, -p.size * 0.25, p.size, p.size * 0.5); ctx.restore(); }
      } else if (effect === "hearts") {
        ctx.textAlign = "center"; ctx.textBaseline = "middle";
        for (const p of fxParticles) { p.y = (p.y - p.vy * 0.85 + h) % h; p.x = (p.x + Math.sin(nowMs * 0.003 + p.phase) * 0.7 + w) % w; ctx.font = `${Math.round(p.size * 2)}px system-ui, sans-serif`; ctx.fillText("❤️", p.x, p.y); }
      }
      ctx.restore();
    }
    function drawFastBlurredBg(targetCtx, w, h, strong) {
      const bw = strong ? 40 : 88, bh = strong ? 22 : 50;
      if (!blurBgCanvas) { blurBgCanvas = document.createElement("canvas"); blurBgCtx = blurBgCanvas.getContext("2d"); }
      if (blurBgCanvas.width !== bw || blurBgCanvas.height !== bh) { blurBgCanvas.width = bw; blurBgCanvas.height = bh; }
      blurBgCtx.save(); blurBgCtx.imageSmoothingEnabled = true; blurBgCtx.clearRect(0, 0, bw, bh);
      if (camMirror) { blurBgCtx.translate(bw, 0); blurBgCtx.scale(-1, 1); }
      drawCovered(blurBgCtx, rawCamVideo, 0, 0, bw, bh); blurBgCtx.restore();
      targetCtx.save(); targetCtx.imageSmoothingEnabled = true; targetCtx.imageSmoothingQuality = "high";
      targetCtx.drawImage(blurBgCanvas, 0, 0, w, h); targetCtx.restore();
    }
    function renderCamFxFrame() {
      if (!fxCanvas || !fxCtx || !rawCamVideo || rawCamVideo.readyState < 2 || rawCamVideo.videoWidth === 0) return;
      const w = 854, h = 480;
      if (fxCanvas.width !== w || fxCanvas.height !== h) { fxCanvas.width = w; fxCanvas.height = h; initFxParticles(w, h); }
      if (!personCanvas) { personCanvas = document.createElement("canvas"); personCtx = personCanvas.getContext("2d"); }
      if (personCanvas.width !== w || personCanvas.height !== h) { personCanvas.width = w; personCanvas.height = h; }
      const nowMs = performance.now(), styleFilter = getStyleCssFilter(camStyle);
      if (needsSegmentation()) {
        if (selfieSeg && !segBusy && (nowMs - lastSegSentAt >= 42)) {
          lastSegSentAt = nowMs; segBusy = true;
          if (!segInputCanvas) { segInputCanvas = document.createElement("canvas"); segInputCanvas.width = 256; segInputCanvas.height = 144; segInputCtx = segInputCanvas.getContext("2d"); }
          drawCovered(segInputCtx, rawCamVideo, 0, 0, 256, 144);
          Promise.resolve(selfieSeg.send({ image: segInputCanvas })).catch(() => { segBusy = false; });
        }
        if (camBgMode === "blur-soft" || camBgMode === "blur-strong") drawFastBlurredBg(fxCtx, w, h, camBgMode === "blur-strong");
        else if (camBgMode === "color") { fxCtx.fillStyle = camBgColor || "#1e3a8a"; fxCtx.fillRect(0, 0, w, h); }
        else if (camBgMode === "custom" && customBgImg && customBgImg.complete && customBgImg.naturalWidth > 0) drawCovered(fxCtx, customBgImg, 0, 0, w, h);
        else fxCtx.drawImage(getPresetBgCanvas(["office", "neon", "sunset", "aurora"].includes(camBgMode) ? camBgMode : "office", w, h), 0, 0, w, h);
        if (segReady && segMaskCanvas) {
          personCtx.save(); personCtx.clearRect(0, 0, w, h); personCtx.globalCompositeOperation = "source-over";
          personCtx.imageSmoothingEnabled = true; personCtx.imageSmoothingQuality = "high";
          if (camMirror) { personCtx.translate(w, 0); personCtx.scale(-1, 1); }
          personCtx.drawImage(segMaskCanvas, 0, 0, w, h); personCtx.globalCompositeOperation = "source-in";
          if (styleFilter !== "none") personCtx.filter = styleFilter;
          drawCovered(personCtx, rawCamVideo, 0, 0, w, h); personCtx.restore(); fxCtx.drawImage(personCanvas, 0, 0, w, h);
        } else {
          fxCtx.save(); if (styleFilter !== "none") fxCtx.filter = styleFilter; if (camMirror) { fxCtx.translate(w, 0); fxCtx.scale(-1, 1); }
          drawCovered(fxCtx, rawCamVideo, 0, 0, w, h); fxCtx.restore();
        }
      } else {
        fxCtx.save(); if (styleFilter !== "none") fxCtx.filter = styleFilter; if (camMirror) { fxCtx.translate(w, 0); fxCtx.scale(-1, 1); }
        drawCovered(fxCtx, rawCamVideo, 0, 0, w, h); fxCtx.restore();
      }
      drawCamEffectOverlay(fxCtx, w, h, camEffect, nowMs);
    }
    function runFxRafLoop(ts) {
      if (!fxStream) { fxRafId = null; return; }
      if (!document.hidden && (ts - lastFxFrameAt >= 30)) { lastFxFrameAt = ts; renderCamFxFrame(); }
      fxRafId = requestAnimationFrame(runFxRafLoop);
    }
    function startFxPipeline() {
      if (!fxCanvas) { fxCanvas = document.createElement("canvas"); fxCanvas.width = 854; fxCanvas.height = 480; fxCtx = fxCanvas.getContext("2d", { alpha: false }); }
      if (needsSegmentation()) ensureSelfieSegmentation();
      renderCamFxFrame();
      if (!fxStream) fxStream = fxCanvas.captureStream(30);
      if (!fxRafId) fxRafId = requestAnimationFrame(runFxRafLoop);
      if (!fxWorker && !fxLoopTimer) {
        try {
          const code = `let t=null; self.onmessage=(e)=>{ if(e.data==="start"){clearInterval(t);t=setInterval(()=>self.postMessage(0),50);} else if(e.data==="stop"){clearInterval(t);t=null;} };`;
          fxWorkerUrl = URL.createObjectURL(new Blob([code], { type: "application/javascript" }));
          fxWorker = new Worker(fxWorkerUrl); fxWorker.onmessage = () => { if (document.hidden) renderCamFxFrame(); }; fxWorker.postMessage("start");
        } catch { fxLoopTimer = setInterval(() => { if (document.hidden) renderCamFxFrame(); }, 50); }
      }
      return fxStream;
    }
    function stopFxPipeline() {
      if (fxRafId) { cancelAnimationFrame(fxRafId); fxRafId = null; }
      if (fxWorker) { fxWorker.postMessage("stop"); fxWorker.terminate(); fxWorker = null; }
      if (fxWorkerUrl) { URL.revokeObjectURL(fxWorkerUrl); fxWorkerUrl = null; }
      if (fxLoopTimer) { clearInterval(fxLoopTimer); fxLoopTimer = null; }
      if (fxStream) { fxStream.getTracks().forEach(t => t.stop()); fxStream = null; }
      segBusy = false;
    }
    function stopRawCamStream() {
      if (rawCamVideo) { try { rawCamVideo.pause(); rawCamVideo.srcObject = null; } catch {} rawCamVideo = null; }
      if (rawCamStream) { rawCamStream.getTracks().forEach(t => t.stop()); rawCamStream = null; }
    }
    function getDesiredLocalVideoTrack() {
      const rawTrack = rawCamStream?.getVideoTracks?.()[0]; if (!rawTrack || rawTrack.readyState === "ended") return null;
      if (needsFxPipeline()) { const t = startFxPipeline().getVideoTracks()[0]; if (t) t.contentHint = "motion"; return t; }
      stopFxPipeline(); rawTrack.contentHint = "motion"; return rawTrack;
    }
    async function syncLiveCameraOutput() {
      updateFxModalUI();
      if (!camEnabled || !rawCamStream) {
        setTilePlaceholder("local", false, "Camera Disabled");
        return;
      }
      const nextTrack = getDesiredLocalVideoTrack();
      if (!nextTrack || !camEnabled) {
        setTilePlaceholder("local", false, "Camera Disabled");
        return;
      }
      const previewStream = new MediaStream([nextTrack]), lv = ensureVideoTile("local")?.querySelector("video");
      if (lkRoom && lkRoom.state === "connected") {
        const pub = lkRoom.localParticipant.getTrackPublication(LivekitClient.Track.Source.Camera);
        if (pub?.track) {
          if (pub.track.mediaStreamTrack !== nextTrack) {
            const wasFx = Boolean(fxStream && fxStream.getVideoTracks().includes(pub.track.mediaStreamTrack));
            try { await lkRoom.localParticipant.unpublishTrack(pub.track, wasFx); } catch {}
            if (!camEnabled) return;
            await lkRoom.localParticipant.publishTrack(nextTrack, { source: LivekitClient.Track.Source.Camera, ...CAM_PUBLISH_DEFAULTS });
          } else if (lv && camEnabled) pub.track.attach(lv);
        } else if (camEnabled) {
          await lkRoom.localParticipant.publishTrack(nextTrack, { source: LivekitClient.Track.Source.Camera, ...CAM_PUBLISH_DEFAULTS });
        }
        if (lv && camEnabled) { lv.classList.remove("hidden"); lv.play().catch(() => {}); }
      } else if (lv && camEnabled) {
        lv.classList.remove("hidden"); lv.srcObject = previewStream; lv.play().catch(() => {});
        if (hasJoinedRoom) showNoticeBanner("⚠️ Video server (LiveKit) is not connected — others cannot see your camera yet.", "denied", 4000);
      }
      if (!camFxModal.classList.contains("hidden") && camEnabled) { fxPreviewVideo.srcObject = previewStream; fxPreviewVideo.play().catch(() => {}); }
    }
    function updateFxModalUI() {
      document.querySelectorAll("#fx-bg-grid .fx-chip").forEach(b => b.classList.toggle("active-fx", b.dataset.bg === camBgMode));
      document.querySelectorAll("#fx-style-grid .fx-chip").forEach(b => b.classList.toggle("active-fx", b.dataset.style === camStyle));
      document.querySelectorAll("#fx-effect-grid .fx-chip").forEach(b => b.classList.toggle("active-fx", b.dataset.effect === camEffect));
      fxBgColorInput.value = camBgColor; fxMirrorChk.checked = camMirror;
      camFxBtn.classList.toggle("active", needsFxPipeline()); modalFxBtn.classList.toggle("active", needsFxPipeline());
      fxPreviewOff.classList.toggle("hidden", camEnabled && Boolean(rawCamStream));
      if (needsSegmentation() && typeof SelfieSegmentation === "undefined") { fxStatusPill.textContent = "⚠️ AI BG offline"; fxStatusPill.classList.remove("hidden"); }
      else if (needsSegmentation() && !segReady) { fxStatusPill.textContent = "⏳ Loading AI BG..."; fxStatusPill.classList.remove("hidden"); }
      else if (needsFxPipeline()) { fxStatusPill.textContent = "✅ FX Active (30fps)"; fxStatusPill.classList.remove("hidden"); }
      else fxStatusPill.classList.add("hidden");
    }
    camFxBtn.onclick = () => { controlsDock.classList.remove("more-open"); camFxModal.classList.remove("hidden"); updateFxModalUI(); if (camEnabled) syncLiveCameraOutput(); };
    modalFxBtn.onclick = () => { camFxModal.classList.remove("hidden"); updateFxModalUI(); if (camEnabled) syncLiveCameraOutput(); };
    fxCloseBtn.onclick = () => { camFxModal.classList.add("hidden"); if (!camEnabled) fxPreviewVideo.srcObject = null; };
    camFxModal.onclick = (e) => { if (e.target === camFxModal) fxCloseBtn.click(); };
    fxToggleCamBtn.onclick = async () => { await enableCamera(); };
    document.querySelectorAll("#fx-bg-grid .fx-chip[data-bg]").forEach(btn => {
      btn.onclick = () => { const bg = btn.dataset.bg; if (bg === "custom") { fxBgFileInput.click(); return; } camBgMode = bg; saveCamFxPrefs(); syncLiveCameraOutput(); };
    });
    fxBgColorInput.oninput = () => { camBgColor = fxBgColorInput.value; camBgMode = "color"; saveCamFxPrefs(); syncLiveCameraOutput(); };
    fxBgFileInput.onchange = (e) => {
      const f = e.target.files?.[0]; if (!f) return;
      const r = new FileReader();
      r.onload = (ev) => {
        const img = new Image();
        img.onload = () => {
          const c = document.createElement("canvas"), scale = Math.min(1, 1280 / img.width);
          c.width = Math.round(img.width * scale); c.height = Math.round(img.height * scale);
          c.getContext("2d").drawImage(img, 0, 0, c.width, c.height);
          camBgCustomUrl = c.toDataURL("image/jpeg", 0.85);
          try { localStorage.setItem("vc_cam_bg_custom", camBgCustomUrl); } catch {}
          customBgImg = img; camBgMode = "custom"; saveCamFxPrefs(); syncLiveCameraOutput();
        };
        img.src = ev.target.result;
      };
      r.readAsDataURL(f); fxBgFileInput.value = "";
    };
    document.querySelectorAll("#fx-style-grid .fx-chip[data-style]").forEach(btn => { btn.onclick = () => { camStyle = btn.dataset.style; saveCamFxPrefs(); syncLiveCameraOutput(); }; });
    document.querySelectorAll("#fx-effect-grid .fx-chip[data-effect]").forEach(btn => { btn.onclick = () => { camEffect = btn.dataset.effect; saveCamFxPrefs(); syncLiveCameraOutput(); }; });
    fxMirrorChk.onchange = () => { camMirror = fxMirrorChk.checked; saveCamFxPrefs(); syncLiveCameraOutput(); };
    fxResetBtn.onclick = () => { camBgMode = "none"; camStyle = "none"; camEffect = "none"; camMirror = false; saveCamFxPrefs(); syncLiveCameraOutput(); };
    async function enableCamera() {
      if (sessionFormat === "webinar" && myWebinarRole === "attendee") {
        showNoticeBanner("👁️ You are a Webinar Attendee (view-only). Ask the host to promote you to Panelist to share video.", "", 3500);
        return false;
      }
      if (!(await checkDeviceExists("videoinput"))) { showNoticeBanner("❌ No camera found on this device.", "denied", 5000); return false; }
      wantCamOnJoin = true; camEnabled = true;
      try {
        if (!rawCamStream || !rawCamStream.active || rawCamStream.getVideoTracks()[0]?.readyState === "ended") {
          stopRawCamStream();
          const stream = await navigator.mediaDevices.getUserMedia({ video: { width: { ideal: 1280 }, height: { ideal: 720 }, frameRate: { ideal: 30 }, facingMode: "user" } });
          if (!camEnabled) {
            stream.getTracks().forEach(t => t.stop());
            return false;
          }
          rawCamStream = stream;
          const camTrack = rawCamStream.getVideoTracks()[0];
          if (camTrack) camTrack.onended = () => { if (camEnabled) disableCamera(); };
          rawCamVideo = document.createElement("video"); rawCamVideo.muted = true; rawCamVideo.autoplay = true; rawCamVideo.playsInline = true;
          rawCamVideo.srcObject = rawCamStream; await rawCamVideo.play().catch(() => {});
        }
        if (!camEnabled) { stopRawCamStream(); return false; }
        setTilePlaceholder("local", true, "Camera Disabled");
        await syncLiveCameraOutput(); updateControlButtons(); return true;
      } catch (err) {
        handleMediaError(err, "camera"); camEnabled = false; wantCamOnJoin = false;
        stopFxPipeline(); stopRawCamStream(); setTilePlaceholder("local", false, "Camera Disabled"); updateFxModalUI(); updateControlButtons(); return false;
      }
    }
    async function disableCamera() {
      wantCamOnJoin = false; camEnabled = false;
      const lv = document.getElementById("tile-local")?.querySelector("video");
      if (lkRoom) {
        const pub = lkRoom.localParticipant.getTrackPublication(LivekitClient.Track.Source.Camera);
        if (pub?.track) { if (lv) pub.track.detach(lv); try { await lkRoom.localParticipant.unpublishTrack(pub.track, true); } catch {} }
      }
      if (lv) { try { lv.pause(); } catch {} lv.srcObject = null; }
      fxPreviewVideo.srcObject = null; stopFxPipeline(); stopRawCamStream();
      setTilePlaceholder("local", false, "Camera Disabled"); updateFxModalUI(); updateControlButtons();
    }
    function attachLocalScreenMirror(mediaStreamTrack) {
      if (!mediaStreamTrack) return;
      if (localScreenMirrorVideo) {
        try { localScreenMirrorVideo.pause(); localScreenMirrorVideo.srcObject = null; localScreenMirrorVideo.remove(); } catch {}
        localScreenMirrorVideo = null;
      }
      const v = document.createElement("video");
      v.muted = true;
      v.autoplay = true;
      v.playsInline = true;
      v.style.cssText = "position:fixed;width:2px;height:2px;opacity:0.001;pointer-events:none;left:-9999px;";
      v.srcObject = new MediaStream([mediaStreamTrack]);
      audioContainer.appendChild(v);
      v.play().catch(() => {});
      localScreenMirrorVideo = v;
    }
    function updateRemoteScreenAudioLabel(participant, presenterName) {
      if (!participant || screenStage.classList.contains("hidden")) return;
      const audioPub = participant.getTrackPublication(LivekitClient.Track.Source.ScreenShareAudio);
      const hasAudio = Boolean(audioPub && !audioPub.isMuted);
      screenStageLabel.textContent = hasAudio ? `🖥️ ${presenterName} is presenting (1080p HD + 🔊 Audio)` : `🖥️ ${presenterName} is presenting (1080p HD • 🔇 No screen audio shared)`;
    }
    function showRemoteScreenStage(presenterName, track, publication) {
      activeScreenPublication = publication || null; tuneLowLatencyTrack(track);
      document.getElementById("stage")?.classList.add("has-screen-share");
      screenStage.classList.remove("hidden"); screenStageVideo.classList.remove("hidden"); screenFullscreenBtn.classList.remove("hidden");
      resetScreenZoom();
      onFullscreenChange();
      const sharerParticipant = publication?.participant || (activeSharer ? lkRoom?.remoteParticipants?.get(activeSharer) : null);
      if (sharerParticipant) updateRemoteScreenAudioLabel(sharerParticipant, presenterName);
      else screenStageLabel.textContent = `🖥️ ${presenterName} is presenting (1080p HD)`;
      screenStageVideo.muted = true; screenStageVideo.playsInline = true;
      track.attach(screenStageVideo); screenStageVideo.play().catch(() => {});
      applyHighQualityScreenShare();
      requestAnimationFrame(() => { syncScreenStageSize(); updateGridCols(lastVisibleTileCount); });
    }
    async function hideScreenStage() {
      activeScreenPublication = null;
      await exitScreenFullscreenIfActive();
      clearTimeout(screenWarningTimer); screenWarningPopup.classList.add("hidden");
      document.getElementById("stage")?.classList.remove("has-screen-share");
      screenStage.classList.add("hidden"); screenFullscreenBtn.classList.add("hidden"); screenStageVideo.classList.remove("hidden"); screenStageVideo.srcObject = null;
      resetScreenZoom();
      screenZoomStage.style.width = ""; screenZoomStage.style.height = "";
      if (localScreenMirrorVideo) {
        try { localScreenMirrorVideo.pause(); localScreenMirrorVideo.srcObject = null; localScreenMirrorVideo.remove(); } catch {}
        localScreenMirrorVideo = null;
      }
      requestAnimationFrame(() => updateGridCols(lastVisibleTileCount));
    }
    async function stopScreenShare(notifyServer = true) {
      if (lkRoom) { try { await lkRoom.localParticipant.setScreenShareEnabled(false); } catch {} }
      isSharingScreen = false; if (notifyServer) sendSignal({ type: "screen_share_stopped" });
      await hideScreenStage(); updateControlButtons();
    }
    async function launchDisplayMedia() {
      if (sessionFormat === "webinar" && myWebinarRole === "attendee") {
        showNoticeBanner("👁️ Only Host & Panelists can share screens in a Webinar.", "", 3500);
        return;
      }
      if (!lkRoom) return;
      if (lkRoom.state !== "connected") { showNoticeBanner("⚠️ Video server (LiveKit) is not connected yet — cannot share screen.", "denied", 4000); return; }
      const isSafari = /^((?!chrome|android).)*safari/i.test(navigator.userAgent);
      const videoOpts = { selfBrowserSurface: "exclude", surfaceSwitching: "include", systemAudio: "include", contentHint: "detail", ...(isSafari ? {} : { resolution: LivekitClient.ScreenSharePresets.h1080fps30.resolution }) };
      const pubOpts = { screenShareEncoding: { maxBitrate: 6_000_000, maxFramerate: 30, priority: "high" }, simulcast: false, degradationPreference: "maintain-resolution" };
      let started = false;
      for (const audioOpt of [{ echoCancellation: false, noiseSuppression: false, autoGainControl: false }, true, false]) {
        try { await lkRoom.localParticipant.setScreenShareEnabled(true, { audio: audioOpt, ...videoOpts }, pubOpts); started = true; break; }
        catch (err) { if (err?.name === "NotAllowedError" || err?.name === "AbortError") return; }
      }
      if (!started) return;
      isSharingScreen = true; screenShareApproved = false; screenRequestPending = false;
      sendSignal({ type: "screen_share_started" });
      const pub = lkRoom.localParticipant.getTrackPublication(LivekitClient.Track.Source.ScreenShare);
      if (pub?.track?.mediaStreamTrack) attachLocalScreenMirror(pub.track.mediaStreamTrack);
      syncAllAudioToRecorder();
      const hasScreenAudio = Boolean(lkRoom.localParticipant.getTrackPublication(LivekitClient.Track.Source.ScreenShareAudio)?.track);
      document.getElementById("stage")?.classList.remove("has-screen-share");
      screenStage.classList.remove("hidden"); screenStageVideo.classList.add("hidden"); screenFullscreenBtn.classList.add("hidden");
      resetScreenZoom();
      screenStageLabel.textContent = hasScreenAudio ? "🖥️ You are sharing your screen (1080p HD + Audio)" : "🖥️ You are sharing your screen in 1080p HD (No Audio)";
      if (!hasScreenAudio) showNoticeBanner("ℹ️ No screen sound was shared — choose a Browser Tab and check 'Share tab audio' (or 'Share system audio').", "", 5000);
      requestAnimationFrame(() => updateGridCols(lastVisibleTileCount)); updateControlButtons();
    }
    function applySpeakerMuteState() { audioContainer.querySelectorAll("audio").forEach((el) => { el.muted = speakerMuted; }); }
    function showUnlockAudioBanner() {
      if (document.getElementById("unlock-audio-banner")) return;
      const card = document.createElement("div"); card.id = "unlock-audio-banner"; card.className = "banner-card waiting-req";
      card.innerHTML = `<span class="banner-text">🔇 Phone blocked screen/meeting audio autoplay.</span><button class="active" type="button" style="padding:0.4rem 0.75rem;">🔊 Tap to Enable Sound</button>`;
      card.querySelector("button").onclick = async () => {
        unlockUiAudio(); if (lkRoom) { try { await lkRoom.startAudio(); } catch {} }
        audioContainer.querySelectorAll("audio").forEach((a) => { a.muted = speakerMuted; if (!speakerMuted) a.play().catch(() => {}); });
        card.remove();
      };
      bannerContainer.appendChild(card);
    }
    function attachRemoteAudio(track) {
      if (!track || track.kind !== LivekitClient.Track.Kind.Audio) return;
      tuneLowLatencyTrack(track);
      const elId = `audio-${track.sid}`; if (document.getElementById(elId)) return;
      const audioEl = track.attach(); audioEl.id = elId; audioEl.autoplay = true; audioEl.playsInline = true; audioEl.volume = 1.0; audioEl.muted = speakerMuted;
      audioContainer.appendChild(audioEl);
      if (!speakerMuted) audioEl.play().catch(() => showUnlockAudioBanner());
      if (track.mediaStreamTrack) attachAudioTrackToRecorder(track.mediaStreamTrack);
      syncWhisperAudioTracks();
      updateRemoteAudioMonitor();
    }
    async function connectLiveKit(url, token) {
      if (typeof LivekitClient === "undefined") { showNoticeBanner("❌ LiveKit client script failed to load.", "denied", 0); return; }
      if (lkRoom) { try { await lkRoom.disconnect(); } catch {} lkRoom = null; }
      audioContainer.innerHTML = "";
      appliedTrackQuality.clear();
      clearInterval(realtimeSyncTimer); realtimeSyncTimer = null;

      lkRoom = new LivekitClient.Room({
        adaptiveStream: true,
        dynacast: true,
        audioCaptureDefaults: MIC_CONSTRAINTS,
        videoCaptureDefaults: { resolution: LivekitClient.VideoPresets.h1080.resolution, frameRate: 30, facingMode: "user" },
        publishDefaults: {
          audioPreset: { maxBitrate: 96_000, priority: "high" },
          dtx: true, red: true, ...CAM_PUBLISH_DEFAULTS,
          screenShareEncoding: { maxBitrate: 6_000_000, maxFramerate: 30, priority: "high" }
        }
      });

      lkRoom.on(LivekitClient.RoomEvent.AudioPlaybackStatusChanged, () => {
        if (!lkRoom.canPlaybackAudio && !speakerMuted) showUnlockAudioBanner();
        else document.getElementById("unlock-audio-banner")?.remove();
      });
      lkRoom.on(LivekitClient.RoomEvent.ConnectionStateChanged, (state) => {
        if (state === LivekitClient.ConnectionState.Disconnected && !isLeavingCall) showNoticeBanner("⚠️ LiveKit media disconnected — camera & screen share won't show until reconnected.", "denied", 5000);
      });
      lkRoom.on(LivekitClient.RoomEvent.Reconnecting, () => { if (!isLeavingCall) showNoticeBanner("🔄 Reconnecting media...", "waiting-req", 2500); });
      lkRoom.on(LivekitClient.RoomEvent.Reconnected, () => {
        showNoticeBanner("✅ Reconnected!", "approved", 2000);
        if (wantMicOnJoin && !(sessionFormat === "webinar" && myWebinarRole === "attendee") && !lkRoom.localParticipant.getTrackPublication(LivekitClient.Track.Source.Microphone)?.track) enableMicrophone();
        if (wantCamOnJoin && !(sessionFormat === "webinar" && myWebinarRole === "attendee") && !lkRoom.localParticipant.isCameraEnabled) enableCamera();
        scheduleSubscriptionSync(true);
      });
      lkRoom.on(LivekitClient.RoomEvent.TrackSubscriptionFailed, (trackSid, participant, reason) => {
        showNoticeBanner(`❌ Failed to receive media from ${participant?.name || participant?.identity}: ${reason || "WebRTC blocked"}`, "denied", 6000);
      });
      lkRoom.on(LivekitClient.RoomEvent.ParticipantConnected, (p) => {
        if (!p.identity || p.identity === clientId) return;
        peerNames[p.identity] = p.name || peerNames[p.identity] || `User ${p.identity}`;
        ensureVideoTile(p.identity);
        scheduleDmRefresh();
      });
      lkRoom.on(LivekitClient.RoomEvent.ParticipantDisconnected, async (p) => {
        const pid = p.identity;
        for (const pub of p.trackPublications.values()) {
          if (pub.trackSid) appliedTrackQuality.delete(pub.trackSid);
          if (activeScreenPublication && pub.trackSid === activeScreenPublication.trackSid) { try { pub.track?.detach(screenStageVideo); } catch {} await hideScreenStage(); }
        }
        delete peerNames[pid]; delete peerAvatarVers[pid]; delete pendingScreenRequests[pid]; lkSpeakingIds.delete(pid); audioLastSpokeAt.delete(pid);
        document.getElementById(`req-${pid}`)?.remove(); removeVideoTile(pid); scheduleDmRefresh(); syncWhisperAudioTracks(); updateRemoteAudioMonitor();
      });
      lkRoom.on(LivekitClient.RoomEvent.DataReceived, (payload, participant) => {
        if (!participant?.identity || participant.identity === clientId) return;
        try {
          const msg = JSON.parse(new TextDecoder().decode(payload));
          if (!msg || typeof msg !== "object") return;
          msg.sender = participant.identity;
          msg.sender_name = participant.name || peerNames[participant.identity] || "Participant";
          handleIncomingRoomEvent(msg, true);
        } catch {}
      });
      lkRoom.on(LivekitClient.RoomEvent.ActiveSpeakersChanged, (speakers) => {
        lkSpeakingIds.clear();
        for (const sp of speakers) lkSpeakingIds.add(sp.identity === clientId ? "local" : sp.identity);
        updateRemoteAudioMonitor();
        updateSpeakingUI();
        scheduleSubscriptionSync();
      });
      lkRoom.on(LivekitClient.RoomEvent.TrackSubscribed, (track, publication, participant) => {
        if (!participant?.identity || participant.identity === clientId) return;
        const pid = participant.identity, pName = participant.name || peerNames[pid] || `User ${pid}`;
        if (!peerNames[pid]) { peerNames[pid] = pName; scheduleDmRefresh(); }
        tuneLowLatencyTrack(track);
        if (track.kind === LivekitClient.Track.Kind.Audio) {
          attachRemoteAudio(track);
          if (publication.source === LivekitClient.Track.Source.ScreenShareAudio) updateRemoteScreenAudioLabel(participant, pName);
        } else if (publication.source === LivekitClient.Track.Source.ScreenShare) {
          showRemoteScreenStage(pName, track, publication);
          updateRemoteScreenAudioLabel(participant, pName);
        } else if (publication.source === LivekitClient.Track.Source.Camera) {
          attachRemoteCameraToTile(pid, pName, track, publication);
        }
        scheduleParticipantsRender();
      });
      lkRoom.on(LivekitClient.RoomEvent.TrackUnsubscribed, async (track, publication, participant) => {
        if (publication?.trackSid) appliedTrackQuality.delete(pub.trackSid);
        if (track.kind === LivekitClient.Track.Kind.Audio) {
          track.detach().forEach(el => el.remove()); document.getElementById(`audio-${track.sid}`)?.remove(); syncWhisperAudioTracks(); updateRemoteAudioMonitor();
          if (publication?.source === LivekitClient.Track.Source.ScreenShareAudio && participant) updateRemoteScreenAudioLabel(participant, participant.name || peerNames[participant.identity] || "Presenter");
        } else if (publication.source === LivekitClient.Track.Source.ScreenShare) { track.detach(screenStageVideo); await hideScreenStage(); }
        else if (publication.source === LivekitClient.Track.Source.Camera && participant) {
          const tile = document.getElementById(`tile-${participant.identity}`);
          if (tile) { try { track.detach(tile.querySelector("video")); } catch {} setTilePlaceholder(participant.identity, false, "Camera Off"); }
        }
        scheduleParticipantsRender();
      });
      lkRoom.on(LivekitClient.RoomEvent.TrackPublished, () => { scheduleSubscriptionSync(); scheduleParticipantsRender(); });
      lkRoom.on(LivekitClient.RoomEvent.TrackUnpublished, async (pub, participant) => {
        if (pub?.trackSid) appliedTrackQuality.delete(pub.trackSid);
        if (pub?.source === LivekitClient.Track.Source.Camera && participant && participant.identity !== clientId) {
          const vid = document.getElementById(`tile-${participant.identity}`)?.querySelector("video");
          if (vid && pub.track) { try { pub.track.detach(vid); } catch {} }
          setTilePlaceholder(participant.identity, false, "Camera Off");
        } else if (pub?.source === LivekitClient.Track.Source.ScreenShare && (!activeScreenPublication || activeScreenPublication.trackSid === pub.trackSid)) {
          try { pub.track?.detach(screenStageVideo); } catch {}
          await hideScreenStage();
        }
        scheduleSubscriptionSync(); scheduleParticipantsRender();
      });
      lkRoom.on(LivekitClient.RoomEvent.TrackMuted, (pub, p) => {
        if (pub.source === LivekitClient.Track.Source.Camera && p.identity !== clientId) {
          const vid = document.getElementById(`tile-${p.identity}`)?.querySelector("video");
          if (vid && pub.track) { try { pub.track.detach(vid); } catch {} }
          setTilePlaceholder(p.identity, false, "Camera Off");
        }
        if (pub.source === LivekitClient.Track.Source.ScreenShareAudio && p.identity !== clientId) updateRemoteScreenAudioLabel(p, p.name || peerNames[p.identity] || "Presenter");
        scheduleSubscriptionSync(); scheduleParticipantsRender();
      });
      lkRoom.on(LivekitClient.RoomEvent.TrackUnmuted, (pub, p) => {
        if (pub.track) tuneLowLatencyTrack(pub.track);
        if (pub.source === LivekitClient.Track.Source.Camera && p.identity !== clientId && pub.isSubscribed && pub.track) {
          attachRemoteCameraToTile(p.identity, p.name || peerNames[p.identity] || `User ${p.identity}`, pub.track, pub);
        }
        if (pub.source === LivekitClient.Track.Source.ScreenShareAudio && p.identity !== clientId) updateRemoteScreenAudioLabel(p, p.name || peerNames[p.identity] || "Presenter");
        scheduleSubscriptionSync(); scheduleParticipantsRender();
      });
      lkRoom.on(LivekitClient.RoomEvent.LocalTrackPublished, (pub) => {
        if (pub.source === LivekitClient.Track.Source.Camera && pub.track) {
          if (!camEnabled) {
            try { lkRoom.localParticipant.unpublishTrack(pub.track, true); } catch {}
            setTilePlaceholder("local", false, "Camera Disabled");
            return;
          }
          if (pub.track.mediaStreamTrack) pub.track.mediaStreamTrack.contentHint = "motion";
          const lv = ensureVideoTile("local")?.querySelector("video");
          if (lv) { lv.classList.remove("hidden"); pub.track.attach(lv); lv.play().catch(() => {}); }
          setTilePlaceholder("local", true, "Camera Disabled");
        }
        else if (pub.source === LivekitClient.Track.Source.Microphone && pub.track?.mediaStreamTrack) { startLocalVoiceMonitor(pub.track.mediaStreamTrack); attachAudioTrackToRecorder(pub.track.mediaStreamTrack); syncWhisperAudioTracks(); }
        else if (pub.source === LivekitClient.Track.Source.ScreenShare && pub.track?.mediaStreamTrack) {
          pub.track.mediaStreamTrack.contentHint = "detail";
          if (!localScreenMirrorVideo) attachLocalScreenMirror(pub.track.mediaStreamTrack);
        }
        else if (pub.source === LivekitClient.Track.Source.ScreenShareAudio && pub.track?.mediaStreamTrack) { attachAudioTrackToRecorder(pub.track.mediaStreamTrack); syncWhisperAudioTracks(); }
        scheduleParticipantsRender();
      });
      lkRoom.on(LivekitClient.RoomEvent.LocalTrackUnpublished, async (pub) => {
        if (pub.source === LivekitClient.Track.Source.Camera && !camEnabled) {
          const lv = document.getElementById("tile-local")?.querySelector("video");
          if (lv && pub.track) { try { pub.track.detach(lv); } catch {} }
          setTilePlaceholder("local", false, "Camera Disabled");
        }
        if (pub.source === LivekitClient.Track.Source.ScreenShare && isSharingScreen) { isSharingScreen = false; sendSignal({ type: "screen_share_stopped" }); await hideScreenStage(); updateControlButtons(); }
        scheduleParticipantsRender();
      });

      try { await lkRoom.connect(url, token, { autoSubscribe: false }); }
      catch (err) { showNoticeBanner(`❌ LiveKit error (${url}): ${err?.message || err}`, "denied", 0); return; }

      try { await lkRoom.startAudio(); } catch {}
      if (!lkRoom.canPlaybackAudio && !speakerMuted) showUnlockAudioBanner();

      const lv = document.getElementById("tile-local")?.querySelector("video");
      if (lv?.srcObject) {
        if (lv.srcObject !== fxStream && !rawCamStream?.getVideoTracks().includes(lv.srcObject.getVideoTracks()[0])) lv.srcObject.getTracks().forEach(t => t.stop());
        lv.srcObject = null;
      }
      if (wantMicOnJoin && !(sessionFormat === "webinar" && myWebinarRole === "attendee")) await enableMicrophone();
      if (wantCamOnJoin && !(sessionFormat === "webinar" && myWebinarRole === "attendee")) await enableCamera();

      for (const participant of lkRoom.remoteParticipants.values()) {
        const pid = participant.identity;
        if (!peerNames[pid]) peerNames[pid] = participant.name || `User ${pid}`;
        if (!tileOrder.includes(pid)) tileOrder.push(pid);
      }
      pruneGhostTiles(); renderVisibleTiles(); scheduleSubscriptionSync(true); refreshDmDropdown(); renderParticipantsList();
      realtimeSyncTimer = setInterval(enforceRealtimeMediaSync, 3000);
      if (keepAwakeEnabled) requestWakeLock();
      if (isHost && currentHostId === clientId && autoRecordOnJoin && !isRecordingLocally) setTimeout(() => { if (hasJoinedRoom && isHost && currentHostId === clientId && !isRecordingLocally) startHostRecording(); }, 400);
    }
    function updateControlButtons() {
      const strictHost = Boolean(isHost && currentHostId === clientId);
      const isWebinarAttendee = sessionFormat === "webinar" && myWebinarRole === "attendee" && !strictHost;

      if (formatBadgePill) {
        formatBadgePill.classList.toggle("hidden", sessionFormat === "regular");
        formatBadgePill.className = `role-pill ${sessionFormat === "webinar" ? "webinar" : "large"}${sessionFormat === "regular" ? " hidden" : ""}`;
        formatBadgePill.textContent = sessionFormat === "webinar" ? "🎙️ Webinar" : `🏟️ Large (${maxUsersInRoom})`;
      }
      if (webinarRolePill) {
        const showRole = sessionFormat === "webinar" && !strictHost;
        webinarRolePill.classList.toggle("hidden", !showRole);
        webinarRolePill.className = `role-pill ${myWebinarRole === "panelist" ? "panelist" : "attendee"}${!showRole ? " hidden" : ""}`;
        webinarRolePill.textContent = myWebinarRole === "panelist" ? "🎙️ Panelist" : "👁️ Attendee";
      }

      useMicBtn.classList.toggle("selected-mic", micEnabled); useSpeakerBtn.classList.toggle("selected-speaker", !micEnabled);
      micMainBtn.disabled = isWebinarAttendee;
      micMainBtn.innerHTML = isWebinarAttendee
        ? '👁️ <span class="hide-sm">Listen</span>'
        : (micEnabled
            ? ((canUseVoiceChanger() && (voicePreset !== "none" || Math.abs(voicePitch) >= 0.1))
                ? '🎙️ <span class="hide-sm">Mic FX</span> ▾'
                : (antiFeedbackEnabled ? '🎤 <span class="hide-sm">HD Mic</span> ▾' : '🎤 <span class="hide-sm">Mic</span> ▾'))
            : '🔇 <span class="hide-sm">Speaker</span> ▾');
      micMainBtn.classList.toggle("active", micEnabled && !isWebinarAttendee);
      micMainBtn.classList.toggle("meet-blue", !micEnabled && !isWebinarAttendee);
      micMainBtn.title = isWebinarAttendee ? "Webinar Attendee (View-Only — ask host to promote you to Panelist)" : (micEnabled ? "HD Anti-Feedback Microphone On (tap for options)" : "Speaker Only / Mic Off (tap to enable Microphone)");
      muteSpeakerBtn.textContent = speakerMuted ? "🔇" : "🔊"; muteSpeakerBtn.title = speakerMuted ? "Speaker Muted (tap to unmute)" : "Mute Speaker Audio";
      muteSpeakerBtn.classList.toggle("danger", speakerMuted);
      wakeLockBtn.textContent = keepAwakeEnabled ? "🔆 Awake: On" : "🌙 Awake: Off"; wakeLockBtn.classList.toggle("active", keepAwakeEnabled); wakeLockBtn.classList.toggle("secondary", !keepAwakeEnabled);
      pipBtn.textContent = isPipActive ? "🪟 Exit Float" : "🪟 Float Screen"; pipBtn.classList.toggle("active", isPipActive); pipBtn.classList.toggle("secondary", !isPipActive);
      camBtn.disabled = isWebinarAttendee; camBtn.textContent = "📷"; camBtn.title = isWebinarAttendee ? "Webinar Attendee (Video disabled — host/panelists only)" : (camEnabled ? "Turn Off Camera" : "Turn On Camera"); camBtn.classList.toggle("active", camEnabled && !isWebinarAttendee);
      modalCamBtn.textContent = camEnabled ? "📷 Disable Camera" : "📷 Enable Camera"; modalCamBtn.classList.toggle("active", camEnabled); modalCamBtn.classList.toggle("secondary", !camEnabled);
      ccBtn.textContent = captionsEnabled ? "💬 CC: On" : "💬 CC: Off"; ccBtn.classList.toggle("active", captionsEnabled); ccBtn.classList.toggle("secondary", !captionsEnabled);
      hostBadge.classList.toggle("hidden", !strictHost);
      roomBadgePill.classList.toggle("hidden", numRoomsInMeeting <= 1 && !strictHost);
      roomBadgePill.textContent = currentSubRoom === 0 ? `🏠 Main${numRoomsInMeeting > 1 ? ` / ${numRoomsInMeeting}` : ""}` : `🚪 Room ${currentSubRoom}`;
      hostRecordBtn.classList.toggle("hidden", !strictHost);
      extendTimeBtn.classList.toggle("hidden", !(strictHost && meetingEndsAtMs));
      if (strictHost) { hostRecordBtn.textContent = isRecordingLocally ? "⏹ Stop Recording" : "🔴 Record"; hostRecordBtn.classList.toggle("danger", isRecordingLocally); hostRecordBtn.classList.toggle("secondary", !isRecordingLocally); }
      hostLockRoomBtn.classList.toggle("hidden", !strictHost);
      if (strictHost) { hostLockRoomBtn.textContent = roomLocked ? "🔒 Room Locked" : "🔓 Room Open"; hostLockRoomBtn.classList.toggle("danger", roomLocked); hostLockRoomBtn.classList.toggle("active", !roomLocked); }
      hostJoinPolicyBtn.classList.toggle("hidden", !strictHost);
      if (strictHost) { hostJoinPolicyBtn.textContent = requireJoinApproval ? "Entry: Owner Approval" : "Entry: Direct Join"; hostJoinPolicyBtn.classList.toggle("warning", requireJoinApproval); hostJoinPolicyBtn.classList.toggle("active", !requireJoinApproval); }
      hostPolicyBtn.classList.toggle("hidden", !strictHost);
      if (strictHost) { hostPolicyBtn.textContent = requireScreenApproval ? "Screen: Approval Req." : "Screen: Anyone"; hostPolicyBtn.classList.toggle("warning", requireScreenApproval); hostPolicyBtn.classList.toggle("active", !requireScreenApproval); }
      if (hostVoiceFxBtn) {
        hostVoiceFxBtn.classList.toggle("hidden", !strictHost);
        if (strictHost) {
          hostVoiceFxBtn.textContent = allowVoiceChanger ? "🎙️ Voice FX: Allowed" : "🚫 Voice FX: Disabled";
          hostVoiceFxBtn.classList.toggle("danger", !allowVoiceChanger);
          hostVoiceFxBtn.classList.toggle("active", allowVoiceChanger);
          hostVoiceFxBtn.classList.remove("secondary");
        }
      }
      hostChatModeBtn.classList.toggle("hidden", !strictHost);
      if (strictHost) { hostChatModeBtn.textContent = chatViewMode === "discord" ? "🎮 Chat: Discord" : "💬 Chat: Standard"; hostChatModeBtn.classList.toggle("active", chatViewMode === "discord"); hostChatModeBtn.classList.toggle("secondary", chatViewMode !== "discord"); }
      hostRoomsSwitchBtn.classList.toggle("hidden", !(strictHost && numRoomsInMeeting > 1));
      if (strictHost && numRoomsInMeeting > 1) {
        hostRoomsSwitchBtn.textContent = roomsAllowSelfSwitch ? "🚪 Rooms: Free Switch" : "🚪 Rooms: Host Moves";
        hostRoomsSwitchBtn.classList.toggle("active", roomsAllowSelfSwitch);
        hostRoomsSwitchBtn.classList.toggle("secondary", !roomsAllowSelfSwitch);
      }
      hostAddRoomBtn.classList.toggle("hidden", !(strictHost && numRoomsInMeeting < 20));
      hostBellBtn.classList.toggle("hidden", !strictHost);
      if (strictHost) {
        hostBellBtn.textContent = entryBellEnabled ? "🔔 Entry Bell: On" : "🔕 Entry Bell: Off";
        hostBellBtn.classList.toggle("active", entryBellEnabled);
        hostBellBtn.classList.toggle("secondary", !entryBellEnabled);
      }
      if (bellRingtoneSelect) {
        bellRingtoneSelect.value = BELL_RINGTONES[entryBellRingtone] ? entryBellRingtone : "classic";
        bellRingtoneSelect.disabled = !entryBellEnabled && !strictHost;
        bellRingtoneSelect.title = entryBellEnabled ? "Select Entry Bell Ringtone" : "Entry Bell is turned off by host";
      }
      if (chatViewMode === "discord") discordSelfStatus.textContent = micEnabled ? "🎤 Mic On" : (speakerMuted ? "🔇 Deafened" : "🔊 Listening");
      const someoneElseSharing = Boolean(activeSharer && activeSharer !== clientId);
      hostStopShareBtn.classList.toggle("hidden", !(strictHost && someoneElseSharing));
      if (hostEndMeetingBtn) hostEndMeetingBtn.classList.toggle("hidden", !strictHost);

      screenBtn.classList.remove("active", "warning", "meet-blue", "hidden"); screenBtn.classList.add("icon-only");
      if (!navigator.mediaDevices?.getDisplayMedia) screenBtn.classList.add("hidden");
      else if (isWebinarAttendee) { screenBtn.disabled = true; screenBtn.textContent = "🔒"; screenBtn.title = "Only Host & Panelists can share screens in a Webinar"; }
      else if (isSharingScreen) { screenBtn.disabled = false; screenBtn.classList.remove("icon-only"); screenBtn.textContent = "🖥️ Stop"; screenBtn.title = "Stop Sharing Screen"; screenBtn.classList.add("active"); }
      else if (someoneElseSharing) { screenBtn.disabled = true; screenBtn.textContent = "🔒"; screenBtn.title = `${activeSharerName || "Someone"} is sharing`; document.getElementById("approved-banner")?.remove(); }
      else if (screenRequestPending) { screenBtn.disabled = true; screenBtn.textContent = "⏳"; screenBtn.title = "Waiting for Host approval..."; }
      else if (requireScreenApproval && !strictHost && !screenShareApproved) { screenBtn.disabled = false; screenBtn.textContent = "🖥️"; screenBtn.title = "Request Screen Share"; screenBtn.classList.add("warning"); }
      else if (screenShareApproved) { screenBtn.disabled = false; screenBtn.classList.remove("icon-only"); screenBtn.textContent = "🖥️ Share"; screenBtn.title = "Approved — Share Screen Now"; screenBtn.classList.add("active"); }
      else { screenBtn.disabled = false; screenBtn.textContent = "🖥️"; screenBtn.title = "Present / Share Screen"; }
      updateWhiteboardUI(); updateFxModalUI(); updateVoiceFxModalUI(); updateChatSoundUI(); updateQaBadge(); scheduleParticipantsRender();
    }
    hostRecordBtn.onclick = async () => { if (!isHost || currentHostId !== clientId) return; controlsDock.classList.remove("more-open"); if (isRecordingLocally) await stopHostRecording(true); else await startHostRecording(); };
    hostLockRoomBtn.onclick = () => { if (isHost && currentHostId === clientId) sendSignal({ type: "set_room_locked", locked: !roomLocked }); };
    hostJoinPolicyBtn.onclick = () => { if (isHost) sendSignal({ type: "set_join_policy", require_approval: !requireJoinApproval }); };
    useMicBtn.onclick = async () => { micPopover.classList.add("hidden"); await enableMicrophone(); };
    useSpeakerBtn.onclick = async () => { micPopover.classList.add("hidden"); await useSpeakerOnly(); showNoticeBanner("🔊 Switched to Computer Speaker Only (microphone off).", "", 2500); };
    muteSpeakerBtn.onclick = async () => {
      speakerMuted = !speakerMuted; applySpeakerMuteState();
      if (!speakerMuted) { unlockUiAudio(); if (lkRoom) { try { await lkRoom.startAudio(); } catch {} } audioContainer.querySelectorAll("audio").forEach((a) => a.play().catch(() => {})); document.getElementById("unlock-audio-banner")?.remove(); }
      updateControlButtons(); showNoticeBanner(speakerMuted ? "🔇 Speaker muted (incoming audio silenced)." : "🔊 Speaker unmuted.", "", 2500);
    };
    camBtn.onclick = async () => { if (camEnabled) await disableCamera(); else await enableCamera(); };
    modalCamBtn.onclick = async () => { if (camEnabled) await disableCamera(); else await enableCamera(); };
    modalMicBtn.onclick = async () => { pushMeetingBackGuard(); startBackgroundKeepalive(); ensurePipStreamStarted(); await enableMicrophone(); joinOptionsOverlay.classList.add("hidden"); connectToRoomSocket(false); requestWakeLock(); };
    modalSpeakerBtn.onclick = async () => { pushMeetingBackGuard(); startBackgroundKeepalive(); ensurePipStreamStarted(); await useSpeakerOnly(); joinOptionsOverlay.classList.add("hidden"); connectToRoomSocket(false); requestWakeLock(); };
    modalAttendeeBtn?.addEventListener("click", async () => { pushMeetingBackGuard(); startBackgroundKeepalive(); ensurePipStreamStarted(); await useSpeakerOnly(); joinOptionsOverlay.classList.add("hidden"); connectToRoomSocket(false); requestWakeLock(); });
    cancelWaitingBtn.onclick = () => { performLeaveMeeting(); };
    hostPolicyBtn.onclick = () => { if (isHost) sendSignal({ type: "set_screen_policy", require_approval: !requireScreenApproval }); };
    if (hostVoiceFxBtn) {
      hostVoiceFxBtn.onclick = () => {
        if (!isHost || currentHostId !== clientId) return;
        sendSignal({ type: "set_voice_changer_policy", allow: !allowVoiceChanger });
        controlsDock.classList.remove("more-open");
      };
    }
    hostChatModeBtn.onclick = () => { if (isHost) sendSignal({ type: "set_chat_view_mode", chat_view_mode: chatViewMode === "discord" ? "standard" : "discord" }); };
    hostRoomsSwitchBtn.onclick = () => { if (isHost && currentHostId === clientId) sendSignal({ type: "set_rooms_allow_switch", allow: !roomsAllowSelfSwitch }); };
    hostAddRoomBtn.onclick = () => {
      if (isHost && currentHostId === clientId && numRoomsInMeeting < 20) {
        sendSignal({ type: "set_num_rooms", num_rooms: numRoomsInMeeting + 1 });
        showNoticeBanner(`🚪 Added Room ${numRoomsInMeeting}! Open 👥 Participants to transfer members.`, "approved", 3200);
      }
      controlsDock.classList.remove("more-open");
    };
    hostBellBtn.onclick = () => {
      if (!isHost || currentHostId !== clientId) return;
      sendSignal({ type: "set_bell_policy", enabled: !entryBellEnabled });
    };
    bellRingtoneSelect.onchange = () => {
      const chosen = bellRingtoneSelect.value;
      entryBellRingtone = chosen;
      try { localStorage.setItem("vc_bell_ringtone", chosen); } catch {}
      playBellTone(chosen, true);
      if (isHost && currentHostId === clientId) {
        sendSignal({ type: "set_bell_policy", ringtone: chosen });
      } else if (!entryBellEnabled) {
        showNoticeBanner("🔕 Entry bell is currently turned off by the host.", "", 2500);
      }
      controlsDock.classList.remove("more-open");
    };
    instantBellRingtone.onchange = () => playBellTone(instantBellRingtone.value, true);
    schedBellRingtone.onchange = () => playBellTone(schedBellRingtone.value, true);
    hostStopShareBtn.onclick = () => { if (isHost) sendSignal({ type: "host_stop_share" }); controlsDock.classList.remove("more-open"); };
    hostEndMeetingBtn?.addEventListener("click", () => {
      controlsDock.classList.remove("more-open");
      openLeaveConfirmModal();
    });

    screenBtn.onclick = async () => {
      controlsDock.classList.remove("more-open");
      if (sessionFormat === "webinar" && myWebinarRole === "attendee") { showNoticeBanner("👁️ Only Host & Panelists can share screens in a Webinar.", "", 3500); return; }
      if (isSharingScreen) { await stopScreenShare(true); return; }
      if (activeSharer && activeSharer !== clientId) { showNoticeBanner(`${activeSharerName || "Another user"} is currently sharing.`, "denied"); return; }
      if (requireScreenApproval && !isHost && !screenShareApproved) {
        screenRequestPending = true; updateControlButtons();
        if (!ws || ws.readyState !== WebSocket.OPEN) connectToRoomSocket(true);
        sendRoomData({ type: "screen_share_request" }, currentHostId || null);
        showNoticeBanner("Screen share request sent to the host...", "", 3000);
        return;
      }
      document.getElementById("approved-banner")?.remove();
      await launchDisplayMedia();
    };

    function sendSignal(payload) { if (ws?.readyState === WebSocket.OPEN) ws.send(JSON.stringify(payload)); }

    function dismissUnmuteRequestUI() {
      document.getElementById("unmute-request-banner")?.remove();
      if (unmuteRequestModal) {
        unmuteRequestModal.classList.add("hidden");
        if (unmuteRequestModal.parentElement !== document.body) document.body.appendChild(unmuteRequestModal);
      }
      screenWarningPopup?.classList.add("hidden");
    }
    if (unmuteRequestNo) unmuteRequestNo.onclick = dismissUnmuteRequestUI;
    if (unmuteRequestModal) unmuteRequestModal.onclick = (e) => { if (e.target === unmuteRequestModal) dismissUnmuteRequestUI(); };
    if (unmuteRequestYes) unmuteRequestYes.onclick = async () => { dismissUnmuteRequestUI(); await enableMicrophone(); };

    function showUnmuteRequestBanner(byHost) {
      if (micEnabled) return;
      const safeHost = byHost || "Host";
      if (unmuteRequestModal && unmuteRequestModalMsg) {
        const fsEl = document.fullscreenElement || document.webkitFullscreenElement;
        const targetParent = (fsEl && fsEl !== document.documentElement) ? fsEl : document.body;
        if (unmuteRequestModal.parentElement !== targetParent) targetParent.appendChild(unmuteRequestModal);
        unmuteRequestModalMsg.innerHTML = `<b>${escapeHtml(safeHost)}</b> is asking you to turn on your microphone.`;
        unmuteRequestModal.classList.remove("hidden");
      }
      playChime([[523.25, 0.12], [659.25, 0.2]]);
      try { navigator.vibrate?.([120, 60, 120]); } catch {}
    }

    function enterMeetingScreen(roomId, title) {
      if (!currentUser) { updateLobbyForAuth("Please sign in with your email to enter this meeting."); return; }
      currentRoomId = roomId; currentMeetingTitle = title || `Room ${roomId}`;
      sessionFormat = "regular"; myWebinarRole = "host"; panelistIds = new Set(); qaItems = []; unreadQa = 0; requireRegistration = false; meetingRecurrence = "none";
      numRoomsInMeeting = 1; currentSubRoom = 0; roomsAllowSelfSwitch = false; allMeetingMembers = {}; totalMeetingMembers = 1; subRoomCounts = {}; isLargeMemberCap = false; allowVoiceChanger = true;
      isLeavingCall = false; wantMicOnJoin = false; wantCamOnJoin = false; micEnabled = false; camEnabled = false; speakerMuted = false; hasJoinedRoom = false; rejoinToken = ""; uploadToken = ""; roomLocked = false;
      waitingUsers = {}; pendingScreenRequests = {}; waitingCount = 0; currentHostId = null; appliedTrackQuality.clear(); audioLastSpokeAt.clear();
      clearPendingAttachments(); emojiPicker.classList.add("hidden"); micPopover.classList.add("hidden"); camFxModal.classList.add("hidden"); voiceFxModal.classList.add("hidden"); voiceMonitorSelf = false; leaveConfirmModal.classList.add("hidden"); kickConfirmModal.classList.add("hidden"); kickedModal.classList.add("hidden"); dismissUnmuteRequestUI(); pendingKickTarget = null; fxPreviewVideo.srcObject = null;
      delete publicMessages.dataset.lastSender; delete privateMessages.dataset.lastSender;
      applyChatViewMode("standard");
      clearTimeout(screenWarningTimer); screenWarningPopup.classList.add("hidden"); resetScreenZoom();
      syncMeetingCountdown(null, null);
      pinnedTileId = null; lastActiveSpeakerTileId = null; lastSpeakingKey = ""; lkSpeakingIds.clear(); seenMsgIds.clear();
      wbOpen = false; wbLocked = false; wbHistory = []; redrawWhiteboard();
      videoGrid.innerHTML = ""; tileOrder = ["local"]; currentPage = 1; currentVisibleTileIds = new Set(["local"]);
      renderAvatarPreviews(); lobbyView.classList.add("hidden"); callView.classList.remove("hidden");
      callTitleText.textContent = currentMeetingTitle; callSub.textContent = `Code: ${roomId} • Link: ${getMeetingUrl(roomId)}`;
      joinModalTitle.textContent = `Join "${currentMeetingTitle}"`;
      if (joinModalDesc) joinModalDesc.textContent = "Select how you want to join this meeting. HD Anti-Feedback is enabled so you can safely use mic + speaker.";
      modalMicBtn.classList.remove("hidden"); modalSpeakerBtn.classList.remove("hidden"); modalAttendeeBtn?.classList.add("hidden"); modalMediaHr?.classList.remove("hidden"); modalMediaRow?.classList.remove("hidden");
      refreshDmDropdown(); ensureVideoTile("local");
      setTilePlaceholder("local", false, "Camera Disabled"); applyViewMode(currentViewMode); updateControlButtons();
      joinOptionsOverlay.classList.remove("hidden");
      pushMeetingBackGuard();
    }
    function pruneLocalMemberCache() {
      if (!isLargeMemberCap) return;
      const keys = Object.keys(allMeetingMembers);
      if (keys.length <= 160) return;
      let toDrop = keys.length - 140;
      for (const k of keys) {
        if (toDrop <= 0) break;
        if (k === clientId || k === currentHostId || panelistIds.has(k) || peerNames[k]) continue;
        delete allMeetingMembers[k];
        toDrop--;
      }
    }

    function connectToRoomSocket(isReconnect = false) {
      if (hasJoinedRoom && !isReconnect) return;
      hasJoinedRoom = true; clearTimeout(wsReconnectTimer); clearInterval(wsPingTimer);
      if (keepAwakeEnabled) requestWakeLock();
      updateMediaSession();
      const hostKey = localStorage.getItem(`vc_host_key_${currentRoomId}`) || sessionStorage.getItem(`vc_host_key_${currentRoomId}`) || "";
      const protocol = location.protocol === "https:" ? "wss:" : "ws:";
      const wsUrl = `${protocol}//${location.host}/ws/${encodeURIComponent(currentRoomId)}/${clientId}?name=${encodeURIComponent(getDisplayName())}&host_key=${encodeURIComponent(hostKey)}`;
      const sock = new WebSocket(wsUrl); ws = sock;

      sock.onopen = () => {
        clearInterval(wsPingTimer);
        wsPingTimer = setInterval(() => { if (ws === sock && sock.readyState === WebSocket.OPEN) sock.send(JSON.stringify({ type: "ping" })); }, 20000);
        sock.send(JSON.stringify({ type: "join_room", name: getDisplayName(), avatar: localAvatar, rejoin_token: isReconnect ? rejoinToken : "" }));
      };
      sock.onclose = () => {
        if (ws === sock) {
          clearInterval(wsPingTimer); wsPingTimer = null;
          if (hasJoinedRoom && !isLeavingCall) wsReconnectTimer = setTimeout(() => connectToRoomSocket(true), 1500);
        }
      };

      sock.onmessage = async (event) => {
        const msg = JSON.parse(event.data);
        if (msg.type === "pong") return;
        if (msg.type === "auth_required") {
          isLeavingCall = true;
          currentUser = null;
          await performLeaveMeeting();
          updateLobbyForAuth(msg.reason || "Please sign in with your email to enter this room.");
          return;
        }
        if (msg.type === "room_full") { isLeavingCall = true; alert(msg.reason || "Room is full."); await performLeaveMeeting(); return; }
        if (msg.type === "waiting_room") { waitingRoomOverlay.classList.remove("hidden"); waitingRoomStatus.textContent = msg.host_present ? "Waiting for the meeting owner to let you in..." : "Waiting for the meeting owner to join and let you in..."; return; }
        if (msg.type === "kicked_by_host") {
          isLeavingCall = true;
          const kickReason = msg.reason || `You have been kicked out of this meeting by the host${msg.by ? ` (${msg.by})` : ""}.`;
          playChime([[329.63, 0.16], [261.63, 0.28]]);
          await performLeaveMeeting();
          kickedModalMsg.textContent = kickReason;
          kickedModal.classList.remove("hidden");
          return;
        }
        if (msg.type === "member_kicked") {
          if (msg.target !== clientId) showNoticeBanner(`🚫 ${msg.name || "A member"} was kicked out by ${msg.by || "the host"}.`, "denied", 3500);
          return;
        }
        if (msg.type === "join_denied") { isLeavingCall = true; const r = msg.reason || "The meeting owner declined your request to join."; await performLeaveMeeting(); showNoticeBanner(`❌ ${r}`, "denied", 5000); alert(r); return; }
        if (msg.type === "meeting_ended") { isLeavingCall = true; const r = msg.reason || "The meeting has ended."; await performLeaveMeeting(); showNoticeBanner(`⏰ ${r}`, "denied", 6000); alert(`⏰ ${r}`); return; }
        if (msg.type === "meeting_time_warning") { showTimeWarningBanner(msg.minutes_left || 1); return; }
        if (msg.type === "meeting_extended") { screenWarningPopup.classList.add("hidden"); showNoticeBanner(`⏱️ ${msg.by || "Host"} extended the meeting by ${msg.minutes || 15} minutes.`, "approved", 4000); return; }
        if (msg.type === "unmute_requested_by_host") {
          showUnmuteRequestBanner(msg.by || "Host");
          return;
        }
        if (msg.type === "muted_by_host") {
          const byHost = msg.by || "Host";
          if (micEnabled || wantMicOnJoin) await useSpeakerOnly();
          const muteText = `🔇 You were muted by the host (${byHost}).`;
          showNoticeBanner(muteText, "denied", 7000); playChime([[392, 0.14], [329.63, 0.22]]);
          if (!screenStage.classList.contains("hidden")) {
            screenWarningPopup.innerHTML = `<span class="banner-text">${escapeHtml(muteText)}</span><button class="secondary close-sw-btn" type="button" style="padding:0.25rem 0.5rem;font-size:0.75rem;">✕</button>`;
            screenWarningPopup.querySelector(".close-sw-btn").onclick = () => screenWarningPopup.classList.add("hidden");
            screenWarningPopup.classList.remove("hidden"); clearTimeout(screenWarningTimer);
            screenWarningTimer = setTimeout(() => screenWarningPopup.classList.add("hidden"), 7000);
          }
          return;
        }

        if (msg.type === "role_updated") {
          const newRole = msg.role || "attendee";
          myWebinarRole = newRole;
          if (Array.isArray(msg.panelists)) panelistIds = new Set(msg.panelists);
          if (newRole === "attendee") {
            if (micEnabled || wantMicOnJoin) await useSpeakerOnly();
            if (camEnabled || wantCamOnJoin) await disableCamera();
            if (isSharingScreen) await stopScreenShare(false);
            showNoticeBanner("👁️ You are now a view-only Webinar Attendee.", "", 4000);
          } else if (newRole === "panelist") {
            showNoticeBanner("🎙️ Host promoted you to Webinar Panelist! You can now use Mic, Camera & Screen Share.", "approved", 5000);
          }
          renderVisibleTiles(); updateControlButtons(); scheduleParticipantsRender();
          if (msg.livekit_url && msg.livekit_token) await connectLiveKit(msg.livekit_url, msg.livekit_token);
          return;
        }
        if (msg.type === "qa_added" && msg.item) {
          qaItems.push(msg.item);
          if (qaPanel.classList.contains("hidden") && msg.item.sender !== clientId) unreadQa++;
          renderQaList(); updateQaBadge(); return;
        }
        if (msg.type === "qa_updated" && msg.item) {
          const idx = qaItems.findIndex(q => q.id === msg.item.id);
          if (idx >= 0) qaItems[idx] = msg.item; else qaItems.push(msg.item);
          renderQaList(); updateQaBadge(); return;
        }
        if (msg.type === "qa_deleted" && msg.qa_id) {
          qaItems = qaItems.filter(q => q.id !== msg.qa_id);
          renderQaList(); updateQaBadge(); return;
        }

        if (msg.type === "waiting_user_joined") {
          if (isHost) { waitingUsers[msg.user.id] = msg.user; waitingCount = Object.keys(waitingUsers).length; playWaitingKnockSound(); showWaitingUserBanner(msg.user); scheduleParticipantsRender(); }
        } else if (msg.type === "waiting_list") {
          if (isHost && msg.users?.length) { msg.users.forEach(u => { waitingUsers[u.id] = u; showWaitingUserBanner(u); }); waitingCount = Object.keys(waitingUsers).length; playWaitingKnockSound(); scheduleParticipantsRender(); }
        } else if (msg.type === "waiting_user_left") {
          delete waitingUsers[msg.sender]; waitingCount = Object.keys(waitingUsers).length; document.getElementById(`wait-${msg.sender}`)?.remove(); scheduleParticipantsRender();
        } else if (msg.type === "waiting_count_update") {
          waitingCount = msg.waiting_count || 0; scheduleParticipantsRender();
        } else if (msg.type === "member_delta") {
          if (typeof msg.total_members === "number") totalMeetingMembers = Math.max(1, msg.total_members);
          if (msg.sub_room_counts && typeof msg.sub_room_counts === "object") subRoomCounts = msg.sub_room_counts;
          if (typeof msg.members_capped === "boolean") isLargeMemberCap = msg.members_capped;
          if ((msg.action === "join" || msg.action === "move") && msg.member?.id) {
            allMeetingMembers[msg.member.id] = msg.member;
            if (msg.member.avatar_v && msg.member.id !== clientId) peerAvatarVers[msg.member.id] = msg.member.avatar_v;
            pruneLocalMemberCache();
          } else if (msg.action === "leave" && msg.id) {
            delete allMeetingMembers[msg.id];
          }
          scheduleDmRefresh();
          scheduleParticipantsRender();
        } else if (msg.type === "member_batch_update") {
          if (typeof msg.total_members === "number") totalMeetingMembers = Math.max(1, msg.total_members);
          if (msg.sub_room_counts && typeof msg.sub_room_counts === "object") subRoomCounts = msg.sub_room_counts;
          if (typeof msg.members_capped === "boolean") isLargeMemberCap = msg.members_capped;
          let tilesChanged = false;
          if (Array.isArray(msg.joins)) {
            for (const m of msg.joins) {
              if (!m || !m.id) continue;
              allMeetingMembers[m.id] = m;
              if (m.avatar_v && m.id !== clientId) peerAvatarVers[m.id] = m.avatar_v;
              if (m.id !== clientId && Number(m.sub_room || 0) === currentSubRoom) {
                if (sessionFormat !== "webinar" || m.id === currentHostId || panelistIds.has(m.id)) {
                  if (!peerNames[m.id]) { peerNames[m.id] = m.name || `User ${m.id}`; tilesChanged = true; }
                  if (!tileOrder.includes(m.id)) { tileOrder.push(m.id); tilesChanged = true; }
                }
              }
            }
          }
          if (Array.isArray(msg.leaves)) {
            for (const lid of msg.leaves) {
              if (!lid) continue;
              delete allMeetingMembers[lid];
              if (peerNames[lid]) { delete peerNames[lid]; tilesChanged = true; }
              delete unreadDmByUser[lid]; delete pendingScreenRequests[lid];
              lkSpeakingIds.delete(lid); audioLastSpokeAt.delete(lid);
              document.getElementById(`req-${lid}`)?.remove();
              if (tileOrder.includes(lid)) {
                if (pinnedTileId === lid) pinnedTileId = null;
                if (lastActiveSpeakerTileId === lid) lastActiveSpeakerTileId = null;
                const tEl = document.getElementById(`tile-${lid}`);
                if (tEl) { detachTileVideoElement(tEl); tEl.remove(); }
                tileOrder = tileOrder.filter(x => x !== lid);
                tilesChanged = true;
              }
            }
          }
          pruneLocalMemberCache();
          if (tilesChanged) renderVisibleTiles();
          scheduleDmRefresh();
          scheduleParticipantsRender();
        } else if (msg.type === "all_members_update") {
          if (typeof msg.total_members === "number") totalMeetingMembers = Math.max(1, msg.total_members);
          if (msg.sub_room_counts && typeof msg.sub_room_counts === "object") subRoomCounts = msg.sub_room_counts;
          if (typeof msg.members_capped === "boolean") isLargeMemberCap = msg.members_capped;
          if (Array.isArray(msg.all_members)) {
            allMeetingMembers = {};
            for (const m of msg.all_members) {
              allMeetingMembers[m.id] = m;
              if (m.avatar_v && m.id !== clientId) peerAvatarVers[m.id] = m.avatar_v;
            }
            if (typeof msg.total_members !== "number") totalMeetingMembers = Math.max(1, msg.all_members.length);
          }
          refreshDmDropdown();
          scheduleParticipantsRender();
        } else if (msg.type === "room_switched") {
          if (isSharingScreen) await stopScreenShare(false);
          else await hideScreenStage();
          currentSubRoom = Number(msg.sub_room || 0);
          numRoomsInMeeting = Math.max(1, Number(msg.num_rooms || numRoomsInMeeting));
          roomsAllowSelfSwitch = Boolean(msg.rooms_allow_switch);
          activeSharer = msg.active_sharer || null;
          activeSharerName = msg.active_sharer_name || null;
          screenRequestPending = false; screenShareApproved = false;
          wbOpen = Boolean(msg.whiteboard_open); wbLocked = Boolean(msg.whiteboard_locked);
          wbHistory = Array.isArray(msg.whiteboard_strokes) ? msg.whiteboard_strokes : [];
          redrawWhiteboard();

          if (typeof msg.total_members === "number") totalMeetingMembers = Math.max(1, msg.total_members);
          if (msg.sub_room_counts && typeof msg.sub_room_counts === "object") subRoomCounts = msg.sub_room_counts;
          if (typeof msg.members_capped === "boolean") isLargeMemberCap = msg.members_capped;
          if (Array.isArray(msg.all_members)) {
            allMeetingMembers = {};
            for (const m of msg.all_members) {
              allMeetingMembers[m.id] = m;
              if (m.avatar_v && m.id !== clientId) peerAvatarVers[m.id] = m.avatar_v;
            }
          }

          peerNames = {}; tileOrder = ["local"]; pinnedTileId = null; lastActiveSpeakerTileId = null; lkSpeakingIds.clear();
          for (const u of (msg.users || [])) {
            peerNames[u.id] = u.name;
            peerAvatarVers[u.id] = u.avatar_v || peerAvatarVers[u.id] || "";
            if (!tileOrder.includes(u.id)) tileOrder.push(u.id);
          }
          for (const child of Array.from(videoGrid.children)) {
            const tid = child.id.replace("tile-", "");
            if (tid !== "local") { detachTileVideoElement(child); child.remove(); }
          }
          renderVisibleTiles();
          refreshDmDropdown();
          updateControlButtons();
          updateDiscordHeaderAndInput();

          const destLabel = getSubRoomLabel(currentSubRoom);
          playChime([[523.25, 0.1], [659.25, 0.18]]);
          if (msg.transferred_by) {
            showNoticeBanner(`🔀 ${msg.transferred_by} transferred you to ${destLabel}.`, "approved", 4500);
          } else {
            showNoticeBanner(`🚪 Switched to ${destLabel}.`, "approved", 3000);
          }
          if (msg.livekit_url && msg.livekit_token) {
            await connectLiveKit(msg.livekit_url, msg.livekit_token);
          }
        } else if (msg.type === "all_users") {
          waitingRoomOverlay.classList.add("hidden");
          if (msg.rejoin_token) rejoinToken = msg.rejoin_token;
          if (msg.upload_token) uploadToken = msg.upload_token;
          isHost = Boolean(msg.is_host); currentHostId = msg.host_id || null;
          if (isHost && msg.host_secret) { try { sessionStorage.setItem(`vc_host_key_${currentRoomId}`, msg.host_secret); } catch {} }
          sessionFormat = msg.session_format || "regular";
          myWebinarRole = msg.my_role || (isHost ? "host" : (sessionFormat === "webinar" ? "attendee" : "host"));
          panelistIds = new Set(Array.isArray(msg.panelists) ? msg.panelists : []);
          requireRegistration = Boolean(msg.require_registration);
          meetingRecurrence = msg.recurrence || "none";
          if (Array.isArray(msg.qa_items)) qaItems = msg.qa_items;
          if (sessionFormat === "webinar" && myWebinarRole === "attendee" && !isHost) {
            if (micEnabled || wantMicOnJoin) await useSpeakerOnly();
            if (camEnabled || wantCamOnJoin) await disableCamera();
            if (!isReconnect) showNoticeBanner("🎙️ Joined Webinar as View-Only Attendee. Use 💬 Chat or ❓ Q&A to interact!", "", 5000);
          }
          numRoomsInMeeting = Math.max(1, Number(msg.num_rooms || 1));
          currentSubRoom = Number(msg.sub_room || 0);
          if (!isReconnect && currentSubRoom > 0) {
            showNoticeBanner(`🚪 Host placed you in ${getSubRoomLabel(currentSubRoom)}.`, "approved", 4500);
          }
          roomsAllowSelfSwitch = Boolean(msg.rooms_allow_switch);
          requireScreenApproval = Boolean(msg.require_screen_approval); requireJoinApproval = Boolean(msg.require_join_approval); roomLocked = Boolean(msg.room_locked); autoRecordOnJoin = Boolean(msg.auto_record);
          allowVoiceChanger = msg.allow_voice_changer !== false;
          await enforceVoiceChangerPolicy(!isReconnect);
          activeSharer = msg.active_sharer || null; activeSharerName = msg.active_sharer_name || null; waitingCount = msg.waiting_count || 0; maxUsersInRoom = msg.max_users || 100;
          syncMeetingCountdown(msg.ends_at || null, msg.server_now || null);
          wbOpen = Boolean(msg.whiteboard_open); wbLocked = Boolean(msg.whiteboard_locked); wbHistory = Array.isArray(msg.whiteboard_strokes) ? msg.whiteboard_strokes : []; redrawWhiteboard();
          updateRecordingUI(Boolean(msg.is_recording), msg.recording_by || "Host");
          if (msg.is_recording && !isReconnect) showNoticeBanner("🔴 Notice: This meeting is currently being recorded by the host.", "denied", 6000);

          entryBellEnabled = msg.entry_bell_enabled !== false;
          if (msg.entry_bell_ringtone && BELL_RINGTONES[msg.entry_bell_ringtone]) entryBellRingtone = msg.entry_bell_ringtone;
          applyChatViewMode(msg.chat_view_mode || "standard");
          if (!isReconnect && chatViewMode === "discord" && window.innerWidth > 900) {
            chatPanel.classList.remove("hidden"); participantsPanel.classList.add("hidden"); qaPanel.classList.add("hidden");
            unreadPublic = 0; unreadPrivate = 0; updateUnreadBadges();
          }

          totalMeetingMembers = Math.max(1, Number(msg.total_members || (Array.isArray(msg.all_members) ? msg.all_members.length : 1)));
          subRoomCounts = (msg.sub_room_counts && typeof msg.sub_room_counts === "object") ? msg.sub_room_counts : {};
          isLargeMemberCap = Boolean(msg.members_capped);
          allMeetingMembers = {};
          if (Array.isArray(msg.all_members)) {
            for (const m of msg.all_members) {
              allMeetingMembers[m.id] = m;
              if (m.avatar_v && m.id !== clientId) peerAvatarVers[m.id] = m.avatar_v;
            }
          }

          peerNames = {}; peerAvatarVers = peerAvatarVers || {}; tileOrder = ["local"];
          for (const user of msg.users) {
            peerNames[user.id] = user.name; peerAvatarVers[user.id] = user.avatar_v || peerAvatarVers[user.id] || "";
            if (!tileOrder.includes(user.id)) tileOrder.push(user.id);
          }
          renderVisibleTiles(); renderQaList(); scheduleDmRefresh(); updateControlButtons(); updateDiscordHeaderAndInput();
          if (msg.livekit_url && msg.livekit_token && (!lkRoom || lkRoom.state === "disconnected")) await connectLiveKit(msg.livekit_url, msg.livekit_token);
        } else if (msg.type === "room_policy") {
          const prevSharer = activeSharer;
          const prevAllowVfx = allowVoiceChanger;
          isHost = msg.host_id === clientId; currentHostId = msg.host_id || null;
          if (msg.session_format) sessionFormat = msg.session_format;
          if (Array.isArray(msg.panelists)) panelistIds = new Set(msg.panelists);
          if (sessionFormat === "webinar") {
            myWebinarRole = (isHost && currentHostId === clientId) ? "host" : (panelistIds.has(clientId) ? "panelist" : "attendee");
          }
          if (typeof msg.max_users === "number") maxUsersInRoom = msg.max_users;
          if (typeof msg.num_rooms === "number") numRoomsInMeeting = Math.max(1, msg.num_rooms);
          if (typeof msg.rooms_allow_switch === "boolean") roomsAllowSelfSwitch = msg.rooms_allow_switch;
          requireScreenApproval = Boolean(msg.require_screen_approval); requireJoinApproval = Boolean(msg.require_join_approval); roomLocked = Boolean(msg.room_locked);
          if (typeof msg.allow_voice_changer === "boolean") allowVoiceChanger = msg.allow_voice_changer;
          if (prevAllowVfx !== allowVoiceChanger) {
            const wasUsingFx = !canUseVoiceChanger() && (voicePreset !== "none" || Math.abs(voicePitch) >= 0.1);
            await enforceVoiceChangerPolicy(true);
            if (!wasUsingFx) {
              if (isHost && currentHostId === clientId) {
                showNoticeBanner(allowVoiceChanger ? "🎙️ Voice Changer enabled for participants." : "🚫 Voice Changer disabled for participants.", allowVoiceChanger ? "approved" : "denied", 3200);
              } else {
                showNoticeBanner(allowVoiceChanger ? "🎙️ Host enabled Voice Changer for participants." : "🔒 Host disabled Voice Changer for participants.", allowVoiceChanger ? "approved" : "denied", 3500);
              }
            }
          }
          activeSharer = msg.active_sharer || null; activeSharerName = msg.active_sharer_name || null; waitingCount = msg.waiting_count ?? waitingCount;
          if (prevSharer && !activeSharer && !isSharingScreen) { try { activeScreenPublication?.track?.detach(screenStageVideo); } catch {} hideScreenStage(); }
          if ("ends_at" in msg) syncMeetingCountdown(msg.ends_at || null, msg.server_now || null);
          if (typeof msg.whiteboard_open === "boolean") wbOpen = msg.whiteboard_open;
          if (typeof msg.whiteboard_locked === "boolean") wbLocked = msg.whiteboard_locked;
          if (msg.chat_view_mode && msg.chat_view_mode !== chatViewMode) applyChatViewMode(msg.chat_view_mode);
          if (typeof msg.entry_bell_enabled === "boolean") entryBellEnabled = msg.entry_bell_enabled;
          if (msg.entry_bell_ringtone && BELL_RINGTONES[msg.entry_bell_ringtone]) entryBellRingtone = msg.entry_bell_ringtone;
          updateRecordingUI(Boolean(msg.is_recording), msg.recording_by || "Host");
          if (!requireScreenApproval) { screenRequestPending = false; screenShareApproved = false; pendingScreenRequests = {}; }
          renderVisibleTiles(); updateControlButtons();
        } else if (msg.type === "wb_toggle") { wbOpen = Boolean(msg.open); updateWhiteboardUI(); if (wbOpen) { redrawWhiteboard(); showNoticeBanner(`🎨 ${msg.by || "Someone"} opened the whiteboard.`, "", 2500); } }
        else if (msg.type === "wb_lock") { wbLocked = Boolean(msg.locked); updateWhiteboardUI(); }
        else if (msg.type === "wb_live") { drawSingleStroke(wbCtx, { tool: msg.tool, color: msg.color, size: msg.size, points: [[msg.x1, msg.y1], [msg.x2, msg.y2]] }); }
        else if (msg.type === "wb_commit") { if (msg.stroke) { wbHistory.push(msg.stroke); redrawWhiteboard(); } }
        else if (msg.type === "wb_undo") { wbHistory = wbHistory.filter(s => s.id !== msg.stroke_id); redrawWhiteboard(); }
        else if (msg.type === "wb_clear") { wbHistory = []; redrawWhiteboard(); showNoticeBanner(`🗑️ ${msg.by || "Someone"} cleared the whiteboard.`, "", 2200); }
        else if (msg.type === "recording_status") {
          updateRecordingUI(Boolean(msg.is_recording), msg.by || "Host");
          showNoticeBanner(msg.is_recording ? `🔴 Notice: ${msg.by || "The host"} started recording this meeting.` : "⏹ The host stopped recording this meeting.", msg.is_recording ? "denied" : "", msg.is_recording ? 6000 : 4000);
        } else if (msg.type === "screen_share_revoked") {
          if (isSharingScreen) await stopScreenShare(false);
          screenRequestPending = false; screenShareApproved = false; updateControlButtons();
          showNoticeBanner(msg.reason || "Screen share stopped.", "denied", 4500);
        } else if (["screen_share_request", "screen_share_approved", "screen_share_denied", "caption", "reaction", "chat_public", "chat_private"].includes(msg.type)) {
          handleIncomingRoomEvent(msg, false);
        } else if (msg.type === "user_joined") {
          const isNew = !peerNames[msg.user.id];
          peerNames[msg.user.id] = msg.user.name; peerAvatarVers[msg.user.id] = msg.user.avatar_v || "";
          allMeetingMembers[msg.user.id] = { id: msg.user.id, name: msg.user.name, avatar_v: msg.user.avatar_v || "", sub_room: currentSubRoom };
          ensureVideoTile(msg.user.id); scheduleDmRefresh();
          if (isNew && totalMeetingMembers < 60 && Object.keys(peerNames).length < 60 && sessionFormat !== "webinar") { playJoinSound(); showNoticeBanner(`👋 ${msg.user.name} joined ${numRoomsInMeeting > 1 ? getSubRoomLabel(currentSubRoom) : "the meeting"}.`, "", 2600); }
        } else if (msg.type === "users_joined_batch") {
          const users = Array.isArray(msg.users) ? msg.users : [];
          for (const u of users) {
            peerNames[u.id] = u.name; peerAvatarVers[u.id] = u.avatar_v || "";
            allMeetingMembers[u.id] = { id: u.id, name: u.name, avatar_v: u.avatar_v || "", sub_room: currentSubRoom };
            if (!tileOrder.includes(u.id)) tileOrder.push(u.id);
          }
          pruneLocalMemberCache();
          renderVisibleTiles(); scheduleDmRefresh(); scheduleParticipantsRender();
          if (users.length > 0 && totalMeetingMembers < 100 && sessionFormat !== "webinar") { playJoinSound(); showNoticeBanner(`👋 ${users.length} participant(s) joined.`, "", 3000); }
        } else if (msg.type === "user_left") {
          delete peerNames[msg.sender]; delete allMeetingMembers[msg.sender]; delete unreadDmByUser[msg.sender]; delete pendingScreenRequests[msg.sender]; lkSpeakingIds.delete(msg.sender); audioLastSpokeAt.delete(msg.sender);
          document.getElementById(`req-${msg.sender}`)?.remove();
          removeVideoTile(msg.sender); scheduleDmRefresh(); updateUnreadBadges();
        }
      };
      updateControlButtons();
    }

    copyCallLinkBtn.onclick = () => copyText(getMeetingUrl(currentRoomId), copyCallLinkBtn);
    async function performLeaveMeeting() {
      isLeavingCall = true; clearTimeout(wsReconnectTimer); clearInterval(wsPingTimer); wsPingTimer = null;
      clearInterval(realtimeSyncTimer); realtimeSyncTimer = null; clearTimeout(subSyncTimer); subSyncTimer = null; appliedTrackQuality.clear();
      clearPendingAttachments(); emojiPicker.classList.add("hidden"); micPopover.classList.add("hidden"); imgLightboxClose.click();
      camFxModal.classList.add("hidden"); voiceFxModal.classList.add("hidden"); voiceMonitorSelf = false; leaveConfirmModal.classList.add("hidden"); kickConfirmModal.classList.add("hidden"); dismissUnmuteRequestUI(); pendingKickTarget = null; fxPreviewVideo.srcObject = null;
      delete publicMessages.dataset.lastSender; delete privateMessages.dataset.lastSender;
      applyChatViewMode("standard");
      clearTimeout(screenWarningTimer); screenWarningPopup.classList.add("hidden"); resetScreenZoom();
      syncMeetingCountdown(null, null);
      await exitFloatingPip(); stopPipStream(); stopBackgroundKeepalive(); await releaseWakeLock();
      clearTimeout(participantsRenderTimer); participantsRenderTimer = null; clearTimeout(dmRefreshTimer); dmRefreshTimer = null;
      if (isRecordingLocally) await stopHostRecording(true);
      stopLocalVoiceMonitor(); stopSpeechRecognition(); stopWhisperCaptions(); captionsEnabled = false; clearTimeout(captionClearTimer); captionBar.classList.add("hidden");
      await exitScreenFullscreenIfActive();
      if (document.fullscreenElement === whiteboardStage || document.webkitFullscreenElement === whiteboardStage) { try { if (document.exitFullscreen) await document.exitFullscreen(); else if (document.webkitExitFullscreen) await document.webkitExitFullscreen(); } catch {} }
      if (ws) try { ws.close(); } catch {} ws = null;
      if (lkRoom) { try { await lkRoom.disconnect(); } catch {} lkRoom = null; }
      stopFxPipeline(); stopRawCamStream(); stopVoiceFxPipeline(); stopRawMicStream();
      const lv = document.getElementById("tile-local")?.querySelector("video");
      if (lv?.srcObject) { lv.srcObject.getTracks().forEach(t => t.stop()); lv.srcObject = null; }
      sessionFormat = "regular"; myWebinarRole = "host"; panelistIds = new Set(); qaItems = []; unreadQa = 0; requireRegistration = false; meetingRecurrence = "none";
      numRoomsInMeeting = 1; currentSubRoom = 0; roomsAllowSelfSwitch = false; allMeetingMembers = {}; totalMeetingMembers = 1; subRoomCounts = {}; isLargeMemberCap = false; allowVoiceChanger = true;
      peerNames = {}; peerAvatarVers = {}; waitingUsers = {}; pendingScreenRequests = {}; waitingCount = 0; currentHostId = null; rejoinToken = ""; uploadToken = ""; roomLocked = false; audioLastSpokeAt.clear();
      pinnedTileId = null; lastActiveSpeakerTileId = null; lastSpeakingKey = ""; lkSpeakingIds.clear(); seenMsgIds.clear();
      wbOpen = false; wbLocked = false; wbHistory = []; redrawWhiteboard(); tileOrder = ["local"]; currentPage = 1; currentVisibleTileIds = new Set(["local"]);
      wantMicOnJoin = false; wantCamOnJoin = false; micEnabled = false; camEnabled = false; speakerMuted = false; isSharingScreen = false; hasJoinedRoom = false;
      isHost = false; autoRecordOnJoin = false; isMeetingRecording = false; requireJoinApproval = false; entryBellEnabled = true; activeSharer = null; activeSharerName = null; screenRequestPending = false; screenShareApproved = false;
      audioContainer.innerHTML = ""; await hideScreenStage(); whiteboardStage.classList.add("hidden"); videoGrid.innerHTML = ""; reactionLayer.innerHTML = ""; bannerContainer.innerHTML = ""; publicMessages.innerHTML = ""; privateMessages.innerHTML = ""; qaList.innerHTML = ""; participantSearch.value = "";
      if (dmSearch) dmSearch.value = "";
      controlsDock.classList.remove("more-open"); participantsPanel.classList.add("hidden"); chatPanel.classList.add("hidden"); qaPanel.classList.add("hidden");
      if (window.innerWidth <= 900) { reactionBar.classList.add("hidden"); toggleReactionsBtn.classList.remove("meet-blue"); }
      else { reactionBar.classList.remove("hidden"); toggleReactionsBtn.classList.add("meet-blue"); }
      joinOptionsOverlay.classList.add("hidden"); waitingRoomOverlay.classList.add("hidden"); recordingPill.classList.add("hidden");
      unreadPublic = 0; unreadPrivate = 0; unreadDmByUser = {}; updateUnreadBadges(); updateQaBadge(); switchChatTab("public");
      callView.classList.add("hidden"); lobbyView.classList.remove("hidden");
      try { if (history.state?.inMeetingGuard) history.replaceState({}, "", location.pathname); } catch {}
      checkUrlRoute(); if (currentUser) loadMeetings(); if (isMainHostServer) loadRecordings();
    }

    function isInActiveMeeting() { return !isLeavingCall && !callView.classList.contains("hidden"); }
    function pushMeetingBackGuard() {
      if (!currentRoomId) return;
      try { if (!history.state || !history.state.inMeetingGuard) history.pushState({ inMeetingGuard: true, roomId: currentRoomId }, "", getMeetingUrl(currentRoomId)); } catch {}
    }
    function openLeaveConfirmModal() {
      const strictHost = Boolean(isHost && currentHostId === clientId);
      leaveEndAllBtn?.classList.toggle("hidden", !strictHost);
      leaveConfirmMsg.textContent = isRecordingLocally ? "Are you sure you want to leave this meeting? Your active recording will stop and save first." : "Are you sure you want to leave this meeting?";
      leaveConfirmModal.classList.remove("hidden");
    }
    leaveBtn.onclick = () => { openLeaveConfirmModal(); };
    leaveConfirmNo.onclick = () => { leaveConfirmModal.classList.add("hidden"); if (isInActiveMeeting()) pushMeetingBackGuard(); };
    leaveConfirmModal.onclick = (e) => { if (e.target === leaveConfirmModal) leaveConfirmNo.click(); };
    leaveConfirmYes.onclick = async () => { await performLeaveMeeting(); };
    leaveEndAllBtn?.addEventListener("click", async () => {
      leaveConfirmModal.classList.add("hidden");
      if (isRecordingLocally) await stopHostRecording(true);
      sendSignal({ type: "host_end_meeting" });
      await performLeaveMeeting();
    });

    function handlePageExit() {
      isLeavingCall = true; clearTimeout(wsReconnectTimer); clearInterval(wsPingTimer); clearInterval(realtimeSyncTimer); clearTimeout(subSyncTimer);
      releaseWakeLock(); stopBackgroundKeepalive(); stopPipStream(); stopFxPipeline(); stopRawCamStream(); stopVoiceFxPipeline(); stopRawMicStream();
      if (ws) try { ws.close(); } catch {}
      if (lkRoom) try { lkRoom.disconnect(); } catch {}
    }
    window.addEventListener("beforeunload", (e) => { if (isInActiveMeeting()) { e.preventDefault(); e.returnValue = ""; return ""; } });
    window.addEventListener("pagehide", handlePageExit);
    window.addEventListener("popstate", () => {
      if (isInActiveMeeting()) {
        try { history.pushState({ inMeetingGuard: true, roomId: currentRoomId }, "", getMeetingUrl(currentRoomId)); } catch {}
        openLeaveConfirmModal(); return;
      }
      checkUrlRoute();
    });

    function pulseElement(el) {
      if (!el) return;
      el.classList.remove("pulse-cyan");
      void el.offsetWidth;
      el.classList.add("pulse-cyan");
      setTimeout(() => el.classList.remove("pulse-cyan"), 1600);
    }

    /* Smooth Scroll Engine + Scroll-Spy + Scroll-Reveal */
    const siteNavEl = document.getElementById("site-nav");
    const navHamburgerBtn = document.getElementById("nav-hamburger-btn");
    const navLinksMenu = document.getElementById("nav-links-menu");
    function closeMobileNavMenu() {
      navLinksMenu?.classList.remove("open");
      if (navHamburgerBtn) {
        navHamburgerBtn.setAttribute("aria-expanded", "false");
        navHamburgerBtn.textContent = "☰";
      }
    }
    navHamburgerBtn?.addEventListener("click", (e) => {
      e.stopPropagation();
      const isOpen = navLinksMenu?.classList.toggle("open");
      navHamburgerBtn.setAttribute("aria-expanded", isOpen ? "true" : "false");
      navHamburgerBtn.textContent = isOpen ? "✕" : "☰";
    });
    document.addEventListener("click", (e) => {
      if (navLinksMenu?.classList.contains("open") && !siteNavEl?.contains(e.target)) {
        closeMobileNavMenu();
      }
    });

    let smoothScrollTargetY = window.scrollY || 0;
    let smoothScrollCurrentY = window.scrollY || 0;
    let smoothScrollRafId = null;
    let smoothScrollLastTs = 0;
    let isWheelAnimating = false;

    function isInsideScrollableChild(el) {
      let cur = el;
      while (cur && cur !== document.body && cur !== document.documentElement) {
        if (cur.matches?.("textarea, select, input[type='range'], #player-modal, #img-lightbox, #cam-fx-modal, #voice-fx-modal")) return true;
        const st = getComputedStyle(cur);
        if ((st.overflowY === "auto" || st.overflowY === "scroll") && cur.scrollHeight > cur.clientHeight + 2) return true;
        cur = cur.parentElement;
      }
      return false;
    }

    function stopSmoothWheelLoop() {
      isWheelAnimating = false;
      if (smoothScrollRafId) { cancelAnimationFrame(smoothScrollRafId); smoothScrollRafId = null; }
      document.documentElement.style.scrollBehavior = "";
    }

    function stepSmoothWheelScroll(ts) {
      if (!isWheelAnimating || lobbyView.classList.contains("hidden")) {
        stopSmoothWheelLoop();
        return;
      }
      const dt = smoothScrollLastTs ? Math.min(48, ts - smoothScrollLastTs) : 16.667;
      smoothScrollLastTs = ts;
      const maxY = Math.max(0, document.documentElement.scrollHeight - window.innerHeight);
      smoothScrollTargetY = Math.max(0, Math.min(maxY, smoothScrollTargetY));
      const factor = 1 - Math.pow(1 - 0.14, dt / 16.667);
      const diff = smoothScrollTargetY - smoothScrollCurrentY;
      if (Math.abs(diff) < 0.45) {
        smoothScrollCurrentY = smoothScrollTargetY;
        window.scrollTo(0, Math.round(smoothScrollCurrentY));
        stopSmoothWheelLoop();
        return;
      }
      smoothScrollCurrentY += diff * factor;
      window.scrollTo(0, smoothScrollCurrentY);
      smoothScrollRafId = requestAnimationFrame(stepSmoothWheelScroll);
    }

    const reducedMotionMq = window.matchMedia ? window.matchMedia("(prefers-reduced-motion: reduce)") : null;
    window.addEventListener("wheel", (e) => {
      if (reducedMotionMq?.matches || lobbyView.classList.contains("hidden") || e.ctrlKey || e.metaKey || e.deltaY === 0) return;
      if (isInsideScrollableChild(e.target)) return;
      e.preventDefault();
      const maxY = Math.max(0, document.documentElement.scrollHeight - window.innerHeight);
      let dy = e.deltaY;
      if (e.deltaMode === 1) dy *= 34;
      else if (e.deltaMode === 2) dy *= window.innerHeight * 0.85;
      if (!isWheelAnimating) {
        smoothScrollCurrentY = window.scrollY;
        smoothScrollTargetY = window.scrollY;
        isWheelAnimating = true;
        smoothScrollLastTs = 0;
        document.documentElement.style.scrollBehavior = "auto";
        smoothScrollRafId = requestAnimationFrame(stepSmoothWheelScroll);
      }
      smoothScrollTargetY = Math.max(0, Math.min(maxY, smoothScrollTargetY + dy));
    }, { passive: false });

    function updateNavAndScrollSpy() {
      if (lobbyView.classList.contains("hidden")) return;
      const y = window.scrollY || 0;
      if (!isWheelAnimating) { smoothScrollCurrentY = y; smoothScrollTargetY = y; }
      siteNavEl?.classList.toggle("is-scrolled", y > 18);
      const sections = [
        { key: "home", el: document.getElementById("hero-home") },
        { key: "about", el: document.getElementById("about-section") },
        { key: "features", el: document.getElementById("features-section") },
        { key: "support", el: document.getElementById("support-section") }
      ];
      let activeKey = "home";
      for (const s of sections) {
        if (s.el && !s.el.classList.contains("hidden") && s.el.getBoundingClientRect().top <= 165) activeKey = s.key;
      }
      if ((window.innerHeight + y) >= document.documentElement.scrollHeight - 24) activeKey = "support";
      document.querySelectorAll("#site-nav .nav-link[data-nav]").forEach(b => b.classList.toggle("nav-active", b.dataset.nav === activeKey));
    }
    window.addEventListener("scroll", updateNavAndScrollSpy, { passive: true });
    window.addEventListener("resize", updateNavAndScrollSpy, { passive: true });
    updateNavAndScrollSpy();

    if ("IntersectionObserver" in window && !reducedMotionMq?.matches) {
      const revealObs = new IntersectionObserver((entries) => {
        for (const entry of entries) {
          if (entry.isIntersecting) {
            entry.target.classList.add("is-visible");
            revealObs.unobserve(entry.target);
          }
        }
      }, { threshold: 0.08, rootMargin: "0px 0px -30px 0px" });
      document.querySelectorAll(".reveal-section").forEach(el => revealObs.observe(el));
    } else {
      document.querySelectorAll(".reveal-section").forEach(el => el.classList.add("is-visible"));
    }

    function navigateLobbySection(target) {
      stopSmoothWheelLoop();
      closeMobileNavMenu();
      document.querySelectorAll("#site-nav .nav-link").forEach(b => b.classList.toggle("nav-active", b.dataset.nav === target));
      if (target === "home") {
        window.scrollTo({ top: 0, behavior: "smooth" });
      } else {
        document.getElementById(`${target}-section`)?.scrollIntoView({ behavior: "smooth", block: "start" });
      }
    }

    document.getElementById("nav-brand-btn")?.addEventListener("click", () => navigateLobbySection("home"));
    document.querySelectorAll("#site-nav .nav-link[data-nav]").forEach(btn => {
      btn.addEventListener("click", () => navigateLobbySection(btn.dataset.nav));
    });

    function redirectToCreateMeetingPage() {
      stopSmoothWheelLoop();
      closeMobileNavMenu();
      const isInviteUrl = /^\/(room|event)\/([^/?#]+)\/?$/.test(location.pathname);
      if (!currentUser) {
        updateLobbyForAuth(isInviteUrl ? "Please sign in to enter this meeting or event." : "Sign in below to create a new meeting!");
        navigateLobbySection("home");
        const box = document.querySelector(".auth-inner-box") || authCard;
        setTimeout(() => {
          box?.scrollIntoView({ behavior: "smooth", block: "center" });
          pulseElement(box);
        }, 50);
        return;
      }
      if (isInviteUrl) {
        try { history.pushState({}, "", "/"); } catch {}
        checkUrlRoute();
      }
      setTimeout(() => {
        instantBtn.scrollIntoView({ behavior: "smooth", block: "center" });
        pulseElement(instantBtn.closest(".card"));
      }, 60);
    }

    function goToAppFunction(fnName) {
      stopSmoothWheelLoop();
      closeMobileNavMenu();
      const isInviteUrl = /^\/(room|event)\/([^/?#]+)\/?$/.test(location.pathname);
      if (isInviteUrl && (fnName === "instant" || fnName === "schedule" || fnName === "webinar" || fnName === "event")) {
        try { history.pushState({}, "", "/"); } catch {}
        if (!currentUser) {
          updateLobbyForAuth("Sign in below to launch your meeting, webinar, or event!");
          navigateLobbySection("home");
          const box = document.querySelector(".auth-inner-box") || authCard;
          setTimeout(() => { box?.scrollIntoView({ behavior: "smooth", block: "center" }); pulseElement(box); }, 50);
          return;
        }
        checkUrlRoute();
      }
      if (!currentUser) {
        navigateLobbySection("home");
        const box = document.querySelector(".auth-inner-box") || authCard;
        box?.scrollIntoView({ behavior: "smooth", block: "center" });
        pulseElement(box);
        showAuthNotice("Sign in below to use Fire-Hub!");
        return;
      }
      if (fnName === "schedule") {
        schedTitle.scrollIntoView({ behavior: "smooth", block: "center" });
        pulseElement(schedBtn.closest(".card"));
        setTimeout(() => schedTitle.focus(), 350);
      } else if (fnName === "webinar") {
        if (instantFormat) { instantFormat.value = "webinar"; syncFormatDefaults(instantFormat, instantMaxUsers); }
        instantBtn.scrollIntoView({ behavior: "smooth", block: "center" });
        pulseElement(instantBtn.closest(".card"));
      } else if (fnName === "event") {
        eventCreatorCard?.scrollIntoView({ behavior: "smooth", block: "center" });
        pulseElement(eventCreatorCard);
        setTimeout(() => eventTitleInput?.focus(), 350);
      } else if (fnName === "join") {
        roomInput.scrollIntoView({ behavior: "smooth", block: "center" });
        pulseElement(roomInput.closest(".card"));
        setTimeout(() => roomInput.focus(), 350);
      } else {
        instantBtn.scrollIntoView({ behavior: "smooth", block: "center" });
        pulseElement(instantBtn.closest(".card"));
      }
    }

    document.getElementById("nav-action-btn")?.addEventListener("click", redirectToCreateMeetingPage);
    document.querySelectorAll(".feature-card[data-fn]").forEach(card => {
      card.addEventListener("click", () => goToAppFunction(card.dataset.fn));
    });

    document.querySelectorAll(".faq-q").forEach(btn => {
      btn.addEventListener("click", () => {
        const ans = btn.nextElementSibling;
        if (ans) ans.classList.toggle("hidden");
      });
    });

    document.getElementById("support-send-btn")?.addEventListener("click", async () => {
      const topic = document.getElementById("support-topic")?.value || "General";
      const msg = (document.getElementById("support-msg")?.value || "").trim();
      const fb = document.getElementById("support-feedback");
      if (!msg) { fb.textContent = "Please write a short message first."; fb.classList.remove("hidden"); return; }
      const report = `Fire-Hub Support [${topic}]\nUser: ${currentUser?.email || "Not signed in"}\nBrowser: ${navigator.userAgent}\nMessage: ${msg}`;
      try { await navigator.clipboard.writeText(report); fb.textContent = "✅ Support details copied to your clipboard!"; }
      catch { fb.textContent = "✅ Report prepared — please paste/send it to the host admin."; }
      fb.classList.remove("hidden");
    });

    document.getElementById("footer-year").textContent = String(new Date().getFullYear());
    const legalModal = document.getElementById("legal-modal");
    document.getElementById("footer-privacy-btn")?.addEventListener("click", () => legalModal.classList.remove("hidden"));
    document.getElementById("legal-close-btn")?.addEventListener("click", () => legalModal.classList.add("hidden"));
    legalModal?.addEventListener("click", (e) => { if (e.target === legalModal) legalModal.classList.add("hidden"); });

    /* --- In-App Floating Marker --- */
    const appInkCanvas = document.getElementById("app-ink-canvas");
    const appInkCtx = appInkCanvas?.getContext("2d");
    const appMarkerBar = document.getElementById("app-marker-bar");
    const appMarkerMenuBtn = document.getElementById("app-marker-menu-btn");
    const amDragHandle = document.getElementById("am-drag-handle");
    const amDrawBtn = document.getElementById("am-draw-btn");
    const amBody = document.getElementById("am-body");
    const amMinBtn = document.getElementById("am-min-btn");
    const amExpandBtn = document.getElementById("am-expand-btn");
    const amHideBtn = document.getElementById("am-hide-btn");
    const amCloseBtn = document.getElementById("am-close-btn");
    const amUndoBtn = document.getElementById("am-undo-btn");
    const amClearBtn = document.getElementById("am-clear-btn");

    const amState = {
      enabled: false,
      draw: false,
      minimized: false,
      hidden: false,
      tool: "pen",
      color: "#ef4444",
      size: 6,
      history: [],
      drawing: false,
      current: null,
      lastPt: null,
    };

    function resizeAppInkCanvas() {
      if (!appInkCanvas || !appInkCtx) return;
      const dpr = Math.min(2, window.devicePixelRatio || 1);
      const w = Math.max(1, Math.round(window.innerWidth * dpr));
      const h = Math.max(1, Math.round(window.innerHeight * dpr));
      if (appInkCanvas.width !== w || appInkCanvas.height !== h) {
        appInkCanvas.width = w;
        appInkCanvas.height = h;
        redrawAppMarker();
      }
    }

    function drawAppStroke(ctx, stroke) {
      const w = appInkCanvas.width, h = appInkCanvas.height;
      const dpr = Math.min(2, window.devicePixelRatio || 1);
      const sz = Number(stroke.size || 6) * dpr;
      ctx.save();
      ctx.lineCap = "round";
      ctx.lineJoin = "round";
      if (stroke.tool === "eraser") {
        ctx.globalCompositeOperation = "destination-out";
        ctx.strokeStyle = "rgba(0,0,0,1)";
        ctx.fillStyle = "rgba(0,0,0,1)";
        ctx.lineWidth = sz * 5;
      } else if (stroke.tool === "marker") {
        ctx.globalAlpha = 0.4;
        ctx.strokeStyle = stroke.color || "#ef4444";
        ctx.fillStyle = stroke.color || "#ef4444";
        ctx.lineWidth = sz * 3;
      } else {
        ctx.strokeStyle = stroke.color || "#ef4444";
        ctx.fillStyle = stroke.color || "#ef4444";
        ctx.lineWidth = sz;
      }

      if (stroke.tool === "pen" || stroke.tool === "marker" || stroke.tool === "eraser") {
        const pts = stroke.points || [];
        if (pts.length === 1) {
          ctx.beginPath();
          ctx.arc(pts[0][0] * w, pts[0][1] * h, ctx.lineWidth / 2, 0, Math.PI * 2);
          ctx.fill();
        } else if (pts.length > 1) {
          ctx.beginPath();
          ctx.moveTo(pts[0][0] * w, pts[0][1] * h);
          for (let i = 1; i < pts.length; i++) ctx.lineTo(pts[i][0] * w, pts[i][1] * h);
          ctx.stroke();
        }
      } else if (stroke.tool === "arrow") {
        const x1 = stroke.x1 * w, y1 = stroke.y1 * h, x2 = stroke.x2 * w, y2 = stroke.y2 * h;
        const head = Math.max(14 * dpr, sz * 3.2), ang = Math.atan2(y2 - y1, x2 - x1);
        ctx.beginPath(); ctx.moveTo(x1, y1); ctx.lineTo(x2, y2); ctx.stroke();
        ctx.beginPath();
        ctx.moveTo(x2, y2);
        ctx.lineTo(x2 - head * Math.cos(ang - Math.PI / 6), y2 - head * Math.sin(ang - Math.PI / 6));
        ctx.moveTo(x2, y2);
        ctx.lineTo(x2 - head * Math.cos(ang + Math.PI / 6), y2 - head * Math.sin(ang + Math.PI / 6));
        ctx.stroke();
      } else if (stroke.tool === "rect") {
        ctx.strokeRect(
          Math.min(stroke.x1, stroke.x2) * w,
          Math.min(stroke.y1, stroke.y2) * h,
          Math.abs(stroke.x2 - stroke.x1) * w,
          Math.abs(stroke.y2 - stroke.y1) * h
        );
      } else if (stroke.tool === "circle") {
        ctx.beginPath();
        ctx.ellipse(
          ((stroke.x1 + stroke.x2) / 2) * w,
          ((stroke.y1 + stroke.y2) / 2) * h,
          Math.max(1, Math.abs(stroke.x2 - stroke.x1) * w / 2),
          Math.max(1, Math.abs(stroke.y2 - stroke.y1) * h / 2),
          0, 0, Math.PI * 2
        );
        ctx.stroke();
      }
      ctx.restore();
    }

    function redrawAppMarker() {
      if (!appInkCanvas || !appInkCtx) return;
      appInkCtx.clearRect(0, 0, appInkCanvas.width, appInkCanvas.height);
      for (const s of amState.history) drawAppStroke(appInkCtx, s);
      if (amState.drawing && amState.current && !amState.current.points) {
        drawAppStroke(appInkCtx, amState.current);
      }
    }

    function syncAppMarkerUI() {
      const showCanvas = amState.enabled && !amState.hidden;
      const showBar = amState.enabled && !amState.hidden;
      appInkCanvas?.classList.toggle("hidden", !showCanvas);
      appInkCanvas?.classList.toggle("draw-active", showCanvas && amState.draw);
      appMarkerBar?.classList.toggle("hidden", !showBar);
      amBody?.classList.toggle("hidden", amState.minimized);
      amExpandBtn?.classList.toggle("hidden", !amState.minimized);
      if (amDrawBtn) {
        amDrawBtn.textContent = amState.draw ? "⛶ Draw: ON" : "⛶ Draw: OFF";
        amDrawBtn.classList.toggle("draw-on", amState.draw);
        amDrawBtn.classList.toggle("draw-off", !amState.draw);
      }
      if (appMarkerMenuBtn) {
        appMarkerMenuBtn.textContent = !amState.enabled
          ? "✏️ Floating Marker: Off"
          : (amState.hidden ? "✏️ Marker: Hidden (Show)" : "✏️ Floating Marker: On");
        appMarkerMenuBtn.classList.toggle("active", amState.enabled);
        appMarkerMenuBtn.classList.toggle("secondary", !amState.enabled);
      }
      document.querySelectorAll(".am-tool").forEach(b => b.classList.toggle("tool-active", b.dataset.amtool === amState.tool));
      document.querySelectorAll(".am-swatch").forEach(b => b.classList.toggle("active-swatch", b.dataset.amcolor === amState.color));
      document.querySelectorAll(".am-sz").forEach(b => b.classList.toggle("active-sz", Number(b.dataset.amsize) === amState.size));
    }

    function setAppDrawMode(enabled) {
      amState.draw = Boolean(enabled);
      if (amState.draw) resizeAppInkCanvas();
      syncAppMarkerUI();
    }

    function keepAppMarkerInFullscreen() {
      const fsEl = document.fullscreenElement || document.webkitFullscreenElement;
      const targetParent = (fsEl && fsEl !== document.documentElement) ? fsEl : callView;
      if (appInkCanvas && appInkCanvas.parentElement !== targetParent) targetParent.appendChild(appInkCanvas);
      if (appMarkerBar && appMarkerBar.parentElement !== targetParent) targetParent.appendChild(appMarkerBar);
      resizeAppInkCanvas();
    }
    document.addEventListener("fullscreenchange", keepAppMarkerInFullscreen);
    document.addEventListener("webkitfullscreenchange", keepAppMarkerInFullscreen);
    window.addEventListener("resize", resizeAppInkCanvas);

    if (appMarkerMenuBtn) {
      appMarkerMenuBtn.onclick = () => {
        controlsDock.classList.remove("more-open");
        if (!amState.enabled) {
          amState.enabled = true; amState.hidden = false; amState.minimized = false;
          resizeAppInkCanvas();
        } else if (amState.hidden) {
          amState.hidden = false;
        } else {
          amState.enabled = false; amState.draw = false; amState.hidden = false;
        }
        syncAppMarkerUI();
      };
    }

    amDrawBtn.onclick = () => setAppDrawMode(!amState.draw);
    amMinBtn.onclick = () => { setAppDrawMode(false); amState.minimized = true; syncAppMarkerUI(); };
    amExpandBtn.onclick = () => { amState.minimized = false; syncAppMarkerUI(); };
    amHideBtn.onclick = () => {
      setAppDrawMode(false);
      amState.hidden = true;
      syncAppMarkerUI();
      showNoticeBanner("🙈 Marker hidden — open ⋮ → Marker: Hidden (Show) to bring it back.", "", 3500);
    };
    amCloseBtn.onclick = () => {
      amState.enabled = false; amState.draw = false; amState.hidden = false;
      amState.history = []; redrawAppMarker(); syncAppMarkerUI();
    };
    amUndoBtn.onclick = () => { if (amState.history.length) { amState.history.pop(); redrawAppMarker(); } };
    amClearBtn.onclick = () => { amState.history = []; redrawAppMarker(); };

    document.querySelectorAll(".am-tool").forEach(btn => {
      btn.onclick = () => {
        amState.tool = btn.dataset.amtool;
        if (!amState.draw) setAppDrawMode(true);
        else syncAppMarkerUI();
      };
    });
    document.querySelectorAll(".am-swatch").forEach(btn => {
      btn.onclick = () => {
        amState.color = btn.dataset.amcolor;
        if (amState.tool === "eraser") amState.tool = "pen";
        syncAppMarkerUI();
      };
    });
    document.querySelectorAll(".am-sz").forEach(btn => {
      btn.onclick = () => { amState.size = Number(btn.dataset.amsize || 6); syncAppMarkerUI(); };
    });

    function getAppNormPt(e) {
      const r = appInkCanvas.getBoundingClientRect();
      return [
        Math.max(0, Math.min(1, (e.clientX - r.left) / Math.max(1, r.width))),
        Math.max(0, Math.min(1, (e.clientY - r.top) / Math.max(1, r.height)))
      ];
    }

    appInkCanvas.addEventListener("pointerdown", (e) => {
      if (!amState.enabled || !amState.draw || !e.isPrimary) return;
      e.preventDefault();
      resizeAppInkCanvas();
      appInkCanvas.setPointerCapture?.(e.pointerId);
      const pt = getAppNormPt(e);
      amState.drawing = true;
      amState.lastPt = pt;
      if (amState.tool === "pen" || amState.tool === "marker" || amState.tool === "eraser") {
        amState.current = { tool: amState.tool, color: amState.color, size: amState.size, points: [pt] };
        drawAppStroke(appInkCtx, amState.current);
      } else {
        amState.current = { tool: amState.tool, color: amState.color, size: amState.size, x1: pt[0], y1: pt[1], x2: pt[0], y2: pt[1] };
      }
    });

    appInkCanvas.addEventListener("pointermove", (e) => {
      if (!amState.drawing || !amState.current || !e.isPrimary) return;
      e.preventDefault();
      const pt = getAppNormPt(e);
      if (amState.current.points) {
        amState.current.points.push(pt);
        redrawAppMarker();
        drawAppStroke(appInkCtx, amState.current);
        amState.lastPt = pt;
      } else {
        amState.current.x2 = pt[0];
        amState.current.y2 = pt[1];
        redrawAppMarker();
      }
    });

    function finishAppMarkerStroke() {
      if (!amState.drawing || !amState.current) return;
      amState.drawing = false;
      amState.history.push(amState.current);
      amState.current = null;
      amState.lastPt = null;
      redrawAppMarker();
    }
    appInkCanvas.addEventListener("pointerup", finishAppMarkerStroke);
    appInkCanvas.addEventListener("pointercancel", finishAppMarkerStroke);

    window.addEventListener("keydown", (e) => {
      if (e.key === "Escape" && amState.enabled && amState.draw) setAppDrawMode(false);
    });

    if (amDragHandle && appMarkerBar) {
      let dragging = false, offX = 0, offY = 0;
      amDragHandle.addEventListener("pointerdown", (e) => {
        if (!e.isPrimary) return;
        e.preventDefault();
        const r = appMarkerBar.getBoundingClientRect();
        dragging = true; offX = e.clientX - r.left; offY = e.clientY - r.top;
        appMarkerBar.style.transform = "none";
        appMarkerBar.style.left = `${r.left}px`;
        appMarkerBar.style.top = `${r.top}px`;
        amDragHandle.setPointerCapture?.(e.pointerId);
      });
      amDragHandle.addEventListener("pointermove", (e) => {
        if (!dragging) return;
        const maxX = Math.max(0, window.innerWidth - appMarkerBar.offsetWidth);
        const maxY = Math.max(0, window.innerHeight - appMarkerBar.offsetHeight);
        appMarkerBar.style.left = `${Math.max(0, Math.min(maxX, e.clientX - offX))}px`;
        appMarkerBar.style.top = `${Math.max(0, Math.min(maxY, e.clientY - offY))}px`;
      });
      const endDrag = () => { dragging = false; };
      amDragHandle.addEventListener("pointerup", endDrag);
      amDragHandle.addEventListener("pointercancel", endDrag);
    }

    const _origLeaveWithMarker = performLeaveMeeting;
    performLeaveMeeting = async function () {
      amState.enabled = false; amState.draw = false; amState.hidden = false; amState.minimized = false;
      amState.history = []; redrawAppMarker(); syncAppMarkerUI();
      return await _origLeaveWithMarker();
    };
    async function triggerFileDownload(url, filename) {
      const res = await fetch(url, { credentials: "same-origin", cache: "no-store" });
      const ct = (res.headers.get("content-type") || "").toLowerCase();
      if (!res.ok) {
        let errMsg = `HTTP ${res.status}`;
        try {
          if (ct.includes("application/json")) {
            const j = await res.json();
            if (j?.detail) errMsg = j.detail;
          } else {
            const t = (await res.text()).trim();
            if (t) errMsg = t.slice(0, 140);
          }
        } catch {}
        throw new Error(errMsg);
      }
      if (ct.includes("text/plain") || ct.includes("text/html") || ct.includes("application/json")) {
        throw new Error("Server returned an unexpected text response instead of an installer file.");
      }
      const blob = await res.blob();
      if (!blob || blob.size === 0) throw new Error("Downloaded file is empty.");
      const objUrl = URL.createObjectURL(blob);
      const a = document.createElement("a");
      a.href = objUrl;
      a.download = filename;
      document.body.appendChild(a);
      a.click();
      a.remove();
      setTimeout(() => URL.revokeObjectURL(objUrl), 15000);
    }

    let isPreparingMarker = false;
    async function launchDesktopMarkerAboveAll() {
      if (isPreparingMarker) return;
      isPreparingMarker = true;
      controlsDock.classList.remove("more-open");
      if (typeof setAppDrawMode === "function") setAppDrawMode(false);
      const loadingBanner = showNoticeBanner("⏳ Preparing standalone Desktop Marker Setup (No Python needed)...", "", 0);
      try {
        try {
          const res = await fetch("/api/launch-marker-installer", { method: "POST", credentials: "same-origin" });
          if (res.ok) {
            const data = await res.json().catch(() => ({}));
            loadingBanner?.remove();
            const fname = data.filename || "FireHub-Marker-Setup.exe";
            const dlUrl = data.download_url || "/api/marker-installer.exe";
            const card = showNoticeBanner(`💿 ${fname} launched! Standalone Windows installer (no Python required).`, "approved", 8000);
            const dlBtn = document.createElement("button");
            dlBtn.type = "button";
            dlBtn.className = "secondary";
            dlBtn.style.padding = "0.3rem 0.65rem";
            dlBtn.textContent = "⬇️ Save Setup";
            dlBtn.onclick = () => triggerFileDownload(dlUrl, fname).catch(err => showNoticeBanner(`❌ Could not save setup: ${err?.message || err}`, "denied", 5000));
            card.appendChild(dlBtn);
            return;
          }
        } catch {}

        try {
          const exeCheck = await fetch("/api/marker-installer.exe", { method: "HEAD", credentials: "same-origin", cache: "no-store" });
          if (exeCheck.ok) {
            await triggerFileDownload("/api/marker-installer.exe", "FireHub-Marker-Setup.exe");
            loadingBanner?.remove();
            showNoticeBanner("💿 Downloading FireHub-Marker-Setup.exe — double-click to install (no Python required)!", "approved", 6500);
            return;
          }
        } catch {}

        await triggerFileDownload("/api/marker-installer", "FireHub-Marker-Setup.zip");
        loadingBanner?.remove();
        showNoticeBanner("📦 Downloading FireHub-Marker-Setup.zip — Extract All and run FireHub-Marker-Setup.bat (No Python required)!", "approved", 8000);
      } catch (err) {
        loadingBanner?.remove();
        showNoticeBanner(`❌ Desktop Marker download failed: ${err?.message || err}`, "denied", 5500);
      } finally {
        setTimeout(() => { isPreparingMarker = false; }, 1200);
      }
    }

    document.getElementById("desktop-marker-menu-btn")?.addEventListener("click", launchDesktopMarkerAboveAll);
    document.getElementById("am-desktop-btn")?.addEventListener("click", launchDesktopMarkerAboveAll);
    checkAuthStatus();
  </script>
</body>
</html>"""
# --- Thread-safe SQLite helpers offloaded from event loop ---


def _connect_db() -> sqlite3.Connection:
    conn = sqlite3.connect(DB_PATH, timeout=15.0)
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA synchronous=NORMAL")
    return conn


VALID_BELL_RINGTONES = {"classic", "doorbell", "crystal", "piano", "zen", "retro"}


def init_db():
    with _connect_db() as conn:
        conn.execute("""
            CREATE TABLE IF NOT EXISTS meetings (
                id TEXT PRIMARY KEY,
                title TEXT NOT NULL,
                host_name TEXT NOT NULL,
                scheduled_at TEXT,
                created_at TEXT NOT NULL,
                host_key TEXT,
                require_screen_approval INTEGER NOT NULL DEFAULT 1,
                record_meeting INTEGER NOT NULL DEFAULT 0,
                require_join_approval INTEGER NOT NULL DEFAULT 0,
                duration_minutes INTEGER NOT NULL DEFAULT 0,
                chat_view_mode TEXT NOT NULL DEFAULT 'standard',
                host_email TEXT,
                entry_bell_enabled INTEGER NOT NULL DEFAULT 1,
                entry_bell_ringtone TEXT NOT NULL DEFAULT 'classic',
                num_rooms INTEGER NOT NULL DEFAULT 1,
                allow_voice_changer INTEGER NOT NULL DEFAULT 1,
                session_format TEXT NOT NULL DEFAULT 'regular',
                max_participants INTEGER NOT NULL DEFAULT 100,
                recurrence TEXT NOT NULL DEFAULT 'none',
                require_registration INTEGER NOT NULL DEFAULT 0,
                is_pmi INTEGER NOT NULL DEFAULT 0,
                last_started_at TEXT,
                ended_at TEXT,
                deleted_at TEXT,
                has_started INTEGER NOT NULL DEFAULT 0
            )
        """)
        cols = {row[1] for row in conn.execute("PRAGMA table_info(meetings)").fetchall()}
        alter_cols = [
            ("host_key", "TEXT"),
            ("require_screen_approval", "INTEGER NOT NULL DEFAULT 1"),
            ("record_meeting", "INTEGER NOT NULL DEFAULT 0"),
            ("require_join_approval", "INTEGER NOT NULL DEFAULT 0"),
            ("duration_minutes", "INTEGER NOT NULL DEFAULT 0"),
            ("chat_view_mode", "TEXT NOT NULL DEFAULT 'standard'"),
            ("host_email", "TEXT"),
            ("entry_bell_enabled", "INTEGER NOT NULL DEFAULT 1"),
            ("entry_bell_ringtone", "TEXT NOT NULL DEFAULT 'classic'"),
            ("num_rooms", "INTEGER NOT NULL DEFAULT 1"),
            ("allow_voice_changer", "INTEGER NOT NULL DEFAULT 1"),
            ("session_format", "TEXT NOT NULL DEFAULT 'regular'"),
            ("max_participants", "INTEGER NOT NULL DEFAULT 100"),
            ("recurrence", "TEXT NOT NULL DEFAULT 'none'"),
            ("require_registration", "INTEGER NOT NULL DEFAULT 0"),
            ("is_pmi", "INTEGER NOT NULL DEFAULT 0"),
            ("last_started_at", "TEXT"),
            ("ended_at", "TEXT"),
            ("deleted_at", "TEXT"),
            ("has_started", "INTEGER NOT NULL DEFAULT 0"),
        ]
        for cname, ctype in alter_cols:
            if cname not in cols:
                conn.execute(f"ALTER TABLE meetings ADD COLUMN {cname} {ctype}")

        conn.execute("""
            CREATE TABLE IF NOT EXISTS users (
                id TEXT PRIMARY KEY,
                email TEXT UNIQUE NOT NULL,
                name TEXT NOT NULL,
                password_hash TEXT NOT NULL,
                created_at TEXT NOT NULL,
                pmi_code TEXT
            )
        """)
        ucols = {row[1] for row in conn.execute("PRAGMA table_info(users)").fetchall()}
        if "pmi_code" not in ucols:
            conn.execute("ALTER TABLE users ADD COLUMN pmi_code TEXT")

        conn.execute("""
            CREATE TABLE IF NOT EXISTS registrations (
                id TEXT PRIMARY KEY,
                meeting_id TEXT NOT NULL,
                email TEXT NOT NULL,
                name TEXT NOT NULL,
                note TEXT,
                created_at TEXT NOT NULL,
                UNIQUE(meeting_id, email)
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS events (
                id TEXT PRIMARY KEY,
                title TEXT NOT NULL,
                description TEXT,
                host_name TEXT NOT NULL,
                host_email TEXT,
                starts_at TEXT,
                theme_color TEXT NOT NULL DEFAULT '#06b6d4',
                created_at TEXT NOT NULL
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS event_sessions (
                id TEXT PRIMARY KEY,
                event_id TEXT NOT NULL,
                meeting_id TEXT NOT NULL,
                title TEXT NOT NULL,
                speaker TEXT,
                starts_at TEXT,
                session_format TEXT NOT NULL DEFAULT 'webinar',
                sort_order INTEGER NOT NULL DEFAULT 0
            )
        """)


init_db()


def _parse_iso_utc(val: str | None) -> datetime | None:
    if not val or not isinstance(val, str):
        return None
    try:
        dt = datetime.fromisoformat(val.replace("Z", "+00:00"))
        return dt.replace(tzinfo=timezone.utc) if dt.tzinfo is None else dt.astimezone(timezone.utc)
    except Exception:
        return None


def compute_meeting_lifecycle(row: dict, now: datetime | None = None) -> dict:
    now = now or datetime.now(timezone.utc)
    mid = row["id"]
    is_pmi = bool(row.get("is_pmi", 0))
    rec = row.get("recurrence") if row.get("recurrence") in VALID_RECURRENCES else "none"
    sched_dt = _parse_iso_utc(row.get("scheduled_at"))
    created_dt = _parse_iso_utc(row.get("created_at")) or now
    last_started_dt = _parse_iso_utc(row.get("last_started_at"))
    ended_dt = _parse_iso_utc(row.get("ended_at"))
    deleted_dt = _parse_iso_utc(row.get("deleted_at"))

    if deleted_dt is not None:
        recover_until_dt = deleted_dt + timedelta(days=DELETED_RECOVERY_DAYS)
        can_recover = now <= recover_until_dt
        rem_sec = max(0, int((recover_until_dt - now).total_seconds()))
        days_left = rem_sec // 86400
        hrs_left = max(1, rem_sec // 3600)
        if can_recover:
            left_txt = f"{days_left}d left" if days_left >= 1 else f"{hrs_left}h left"
            status_label = f"Deleted ({left_txt} to recover)"
            reason = (
                f"This meeting link was deleted and is currently invalid. "
                f"The host can recover it within 7 days (until {recover_until_dt.strftime('%b %d, %Y %H:%M UTC')})."
            )
        else:
            status_label = "Permanently Deleted"
            reason = "This deleted meeting passed the 7-day recovery window and is permanently invalid."
        return {
            "link_type": "pmi" if is_pmi else ("recurring" if rec != "none" else ("scheduled" if sched_dt else "instant")),
            "is_deleted": True,
            "is_expired": True,
            "can_recover": can_recover,
            "expires_at": None,
            "recover_until": recover_until_dt.isoformat(),
            "status_label": status_label,
            "expiration_reason": reason,
        }

    if is_pmi or rec != "none":
        link_type = "pmi" if is_pmi else "recurring"
        candidates = [d for d in (last_started_dt, sched_dt, created_dt) if d is not None]
        base_dt = max(candidates) if candidates else now
        expires_dt = base_dt + timedelta(days=RECURRING_PMI_EXPIRY_DAYS)
        is_expired = now > expires_dt
        days_left = max(0, int((expires_dt - now).total_seconds() // 86400))
        if is_expired:
            status_label = "Expired (365d unused)"
            reason = "This recurring / PMI meeting link expired after 365 days without being started or used."
        else:
            status_label = "🟢 Live Now" if mid in rooms else f"Active ({days_left}d left)"
            reason = ""
        return {
            "link_type": link_type,
            "is_deleted": False,
            "is_expired": is_expired,
            "can_recover": False,
            "expires_at": expires_dt.isoformat(),
            "recover_until": None,
            "status_label": status_label,
            "expiration_reason": reason,
        }

    if sched_dt is not None:
        base_dt = max(sched_dt, last_started_dt) if last_started_dt else sched_dt
        expires_dt = base_dt + timedelta(days=SCHEDULED_EXPIRY_DAYS)
        is_expired = now > expires_dt
        days_left = max(0, int((expires_dt - now).total_seconds() // 86400))
        if is_expired:
            status_label = "Expired (30d passed)"
            reason = "This scheduled meeting link expired 30 days after its scheduled / last-used date."
        else:
            status_label = "🟢 Live Now" if mid in rooms else f"Active ({days_left}d left)"
            reason = ""
        return {
            "link_type": "scheduled",
            "is_deleted": False,
            "is_expired": is_expired,
            "can_recover": False,
            "expires_at": expires_dt.isoformat(),
            "recover_until": None,
            "status_label": status_label,
            "expiration_reason": reason,
        }

    # Instant meeting: expires as soon as the meeting ends
    is_expired = ended_dt is not None
    if is_expired:
        status_label = "Expired (Instant ended)"
        reason = "This instant meeting link expired because the meeting has ended."
    else:
        status_label = "🟢 Live Now" if mid in rooms else "Instant (Expires on end)"
        reason = ""
    return {
        "link_type": "instant",
        "is_deleted": False,
        "is_expired": is_expired,
        "can_recover": False,
        "expires_at": ended_dt.isoformat() if ended_dt else None,
        "recover_until": None,
        "status_label": status_label,
        "expiration_reason": reason,
    }


def _db_get_user_by_email(email: str) -> dict | None:
    with _connect_db() as conn:
        conn.row_factory = sqlite3.Row
        row = conn.execute("SELECT * FROM users WHERE email = ?", (email,)).fetchone()
    return dict(row) if row else None


def _db_create_user(user_id: str, email: str, name: str, password_hash: str, created_at: str):
    pmi = generate_meeting_code()
    with _connect_db() as conn:
        conn.execute(
            "INSERT INTO users (id, email, name, password_hash, created_at, pmi_code) VALUES (?, ?, ?, ?, ?, ?)",
            (user_id, email, name, password_hash, created_at, pmi),
        )


def _db_get_or_create_pmi(email: str, name: str, regenerate: bool = False) -> str:
    with _connect_db() as conn:
        conn.row_factory = sqlite3.Row
        row = conn.execute("SELECT id, pmi_code FROM users WHERE email = ?", (email,)).fetchone()
        pmi = row["pmi_code"] if row else None
        if regenerate or not pmi:
            pmi = generate_meeting_code()
            if row:
                conn.execute("UPDATE users SET pmi_code = ? WHERE email = ?", (pmi, email))
            else:
                conn.execute(
                    "INSERT INTO users (id, email, name, password_hash, created_at, pmi_code) VALUES (?, ?, ?, ?, ?, ?)",
                    (secrets.token_hex(12), email, name or "User", _hash_password(secrets.token_urlsafe(24)), datetime.now(timezone.utc).isoformat(), pmi),
                )
        return pmi


def _db_get_meeting_row(meeting_id: str) -> dict | None:
    with _connect_db() as conn:
        conn.row_factory = sqlite3.Row
        row = conn.execute("SELECT * FROM meetings WHERE id = ?", (meeting_id,)).fetchone()
    return dict(row) if row else None


def _db_insert_or_update_meeting(values: tuple, is_pmi: bool = False):
    now_iso = datetime.now(timezone.utc).isoformat()
    with _connect_db() as conn:
        if is_pmi:
            existing = conn.execute("SELECT id FROM meetings WHERE id = ?", (values[0],)).fetchone()
            if existing:
                conn.execute(
                    "UPDATE meetings SET title=?, host_name=?, scheduled_at=?, host_key=COALESCE(host_key, ?), "
                    "require_screen_approval=?, record_meeting=?, require_join_approval=?, duration_minutes=?, "
                    "chat_view_mode=?, host_email=COALESCE(host_email, ?), entry_bell_enabled=?, entry_bell_ringtone=?, num_rooms=?, "
                    "allow_voice_changer=?, session_format=?, max_participants=?, recurrence=?, require_registration=?, "
                    "is_pmi=1, deleted_at=NULL, ended_at=NULL, last_started_at=? WHERE id=?",
                    (
                        values[1], values[2], values[3], values[5],
                        values[6], values[7], values[8], values[9],
                        values[10], values[11], values[12], values[13], values[14],
                        values[15], values[16], values[17], values[18], values[19], now_iso, values[0],
                    ),
                )
                return
        conn.execute(
            "INSERT INTO meetings (id, title, host_name, scheduled_at, created_at, host_key, require_screen_approval, record_meeting, require_join_approval, duration_minutes, chat_view_mode, host_email, entry_bell_enabled, entry_bell_ringtone, num_rooms, allow_voice_changer, session_format, max_participants, recurrence, require_registration, is_pmi, last_started_at, ended_at, deleted_at, has_started) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, NULL, NULL, NULL, 0)",
            values,
        )


def _db_mark_meeting_started(meeting_id: str, host_email: str | None = None, host_name: str | None = None, meta: dict | None = None):
    now_iso = datetime.now(timezone.utc).isoformat()
    with _connect_db() as conn:
        existing = conn.execute("SELECT id FROM meetings WHERE id = ?", (meeting_id,)).fetchone()
        if existing:
            conn.execute(
                "UPDATE meetings SET has_started = 1, last_started_at = ?, host_email = COALESCE(host_email, ?) WHERE id = ?",
                (now_iso, host_email, meeting_id),
            )
        elif meta is not None:
            conn.execute(
                "INSERT INTO meetings (id, title, host_name, scheduled_at, created_at, host_key, require_screen_approval, record_meeting, require_join_approval, duration_minutes, chat_view_mode, host_email, entry_bell_enabled, entry_bell_ringtone, num_rooms, allow_voice_changer, session_format, max_participants, recurrence, require_registration, is_pmi, last_started_at, ended_at, deleted_at, has_started) VALUES (?, ?, ?, NULL, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 0, ?, NULL, NULL, 1)",
                (
                    meeting_id,
                    f"Room {meeting_id}",
                    (host_name or "Host")[:60],
                    now_iso,
                    meta.get("host_secret"),
                    int(bool(meta.get("require_screen_approval", True))),
                    int(bool(meta.get("auto_record", False))),
                    int(bool(meta.get("require_join_approval", False))),
                    int(meta.get("duration_minutes", 0)),
                    "discord" if meta.get("chat_view_mode") == "discord" else "standard",
                    host_email,
                    int(bool(meta.get("entry_bell_enabled", True))),
                    meta.get("entry_bell_ringtone", "classic"),
                    int(meta.get("num_rooms", 1)),
                    int(bool(meta.get("allow_voice_changer", True))),
                    meta.get("session_format", "regular"),
                    int(meta.get("max_users", 100)),
                    "none",
                    0,
                    now_iso,
                ),
            )


def _db_mark_instant_ended(meeting_id: str):
    now_iso = datetime.now(timezone.utc).isoformat()
    with _connect_db() as conn:
        conn.execute(
            "UPDATE meetings SET ended_at = COALESCE(ended_at, ?) "
            "WHERE id = ? AND scheduled_at IS NULL AND recurrence = 'none' AND is_pmi = 0 AND deleted_at IS NULL",
            (now_iso, meeting_id),
        )


def _db_soft_delete_meeting(meeting_id: str) -> int:
    now_iso = datetime.now(timezone.utc).isoformat()
    with _connect_db() as conn:
        return conn.execute(
            "UPDATE meetings SET deleted_at = ? WHERE id = ? AND deleted_at IS NULL",
            (now_iso, meeting_id),
        ).rowcount


def _db_recover_meeting(meeting_id: str) -> tuple[bool, str]:
    with _connect_db() as conn:
        conn.row_factory = sqlite3.Row
        row = conn.execute("SELECT deleted_at FROM meetings WHERE id = ?", (meeting_id,)).fetchone()
        if not row:
            return False, "Meeting not found."
        deleted_dt = _parse_iso_utc(row["deleted_at"])
        if deleted_dt is None:
            return True, "Meeting is already active."
        if datetime.now(timezone.utc) > deleted_dt + timedelta(days=DELETED_RECOVERY_DAYS):
            return False, "The 7-day recovery window has expired."
        conn.execute("UPDATE meetings SET deleted_at = NULL WHERE id = ?", (meeting_id,))
        return True, "Recovered"


def _days_in_month(year: int, month: int) -> int:
    if month == 12:
        nxt = datetime(year + 1, 1, 1, tzinfo=timezone.utc)
    else:
        nxt = datetime(year, month + 1, 1, tzinfo=timezone.utc)
    return (nxt - timedelta(days=1)).day


def get_next_occurrence(scheduled_at: str | None, recurrence: str | None, duration_minutes: int = 0) -> str | None:
    if not scheduled_at or recurrence not in ("daily", "weekly", "monthly"):
        return scheduled_at
    try:
        dt = datetime.fromisoformat(scheduled_at.replace("Z", "+00:00"))
        dt = dt.replace(tzinfo=timezone.utc) if dt.tzinfo is None else dt.astimezone(timezone.utc)
    except Exception:
        return scheduled_at

    now = datetime.now(timezone.utc)
    grace = timedelta(minutes=max(30, min(720, int(duration_minutes or 60))))
    if dt + grace > now:
        return dt.isoformat().replace("+00:00", "Z")

    orig_day = dt.day
    if recurrence == "daily":
        days_behind = int((now - (dt + grace)).total_seconds() // 86400) + 1
        dt = dt + timedelta(days=max(1, days_behind))
    elif recurrence == "weekly":
        weeks_behind = int((now - (dt + grace)).total_seconds() // (7 * 86400)) + 1
        dt = dt + timedelta(weeks=max(1, weeks_behind))
    elif recurrence == "monthly":
        y, m = dt.year, dt.month
        for _ in range(1200):
            m += 1
            if m > 12:
                m = 1
                y += 1
            cand = dt.replace(year=y, month=m, day=min(orig_day, _days_in_month(y, m)))
            if cand + grace > now:
                dt = cand
                break
    return dt.isoformat().replace("+00:00", "Z")


def _serialize_meeting_row(r: dict, now: datetime | None = None) -> dict:
    rec = r["recurrence"] if r.get("recurrence") in VALID_RECURRENCES else "none"
    dur = int(r.get("duration_minutes") or 0)
    next_at = get_next_occurrence(r.get("scheduled_at"), rec, dur)
    life = compute_meeting_lifecycle(r, now=now)
    return {
        "id": r["id"],
        "title": r["title"],
        "host_name": r["host_name"],
        "scheduled_at": next_at,
        "created_at": r["created_at"],
        "require_screen_approval": bool(r["require_screen_approval"]),
        "record_meeting": bool(r["record_meeting"]),
        "require_join_approval": bool(r["require_join_approval"]),
        "duration_minutes": dur,
        "chat_view_mode": "discord" if r.get("chat_view_mode") == "discord" else "standard",
        "entry_bell_enabled": bool(r["entry_bell_enabled"]) if r.get("entry_bell_enabled") is not None else True,
        "entry_bell_ringtone": r["entry_bell_ringtone"] if r.get("entry_bell_ringtone") in VALID_BELL_RINGTONES else "classic",
        "num_rooms": max(1, min(MAX_SUB_ROOMS, int(r.get("num_rooms") or 1))),
        "allow_voice_changer": bool(r["allow_voice_changer"]) if r.get("allow_voice_changer") is not None else True,
        "session_format": r["session_format"] if r.get("session_format") in VALID_SESSION_FORMATS else "regular",
        "max_participants": max(10, min(MAX_USERS_PER_ROOM, int(r.get("max_participants") or 100))),
        "recurrence": rec,
        "require_registration": bool(r.get("require_registration", 0)),
        "is_pmi": bool(r.get("is_pmi", 0)),
        "registration_count": int(r.get("registration_count") or 0),
        "last_started_at": r.get("last_started_at"),
        "ended_at": r.get("ended_at"),
        "deleted_at": r.get("deleted_at"),
        **life,
    }


def _db_list_meetings(user_email: str | None = None, include_all: bool = False) -> tuple[list[dict], list[dict]]:
    now = datetime.now(timezone.utc)
    with _connect_db() as conn:
        conn.row_factory = sqlite3.Row
        if include_all:
            rows = conn.execute(
                "SELECT m.*, (SELECT COUNT(*) FROM registrations r WHERE r.meeting_id = m.id) AS registration_count "
                "FROM meetings m"
            ).fetchall()
        else:
            rows = conn.execute(
                "SELECT m.*, (SELECT COUNT(*) FROM registrations r WHERE r.meeting_id = m.id) AS registration_count "
                "FROM meetings m WHERE m.host_email = ?",
                (user_email or "",),
            ).fetchall()
    active_items = []
    deleted_items = []
    for row in rows:
        item = _serialize_meeting_row(dict(row), now=now)
        if item["is_deleted"]:
            if item["can_recover"]:
                deleted_items.append(item)
        else:
            active_items.append(item)
    active_items.sort(key=lambda m: (m["is_expired"], m["scheduled_at"] or m["created_at"]), reverse=False)
    deleted_items.sort(key=lambda m: m.get("deleted_at") or "", reverse=True)
    return active_items, deleted_items


def _db_delete_meeting(meeting_id: str) -> int:
    with _connect_db() as conn:
        conn.execute("DELETE FROM registrations WHERE meeting_id = ?", (meeting_id,))
        return conn.execute("DELETE FROM meetings WHERE id = ?", (meeting_id,)).rowcount


def _db_upsert_registration(meeting_id: str, email: str, name: str, note: str) -> dict:
    rid = secrets.token_hex(8)
    now_iso = datetime.now(timezone.utc).isoformat()
    with _connect_db() as conn:
        conn.execute(
            "INSERT INTO registrations (id, meeting_id, email, name, note, created_at) VALUES (?, ?, ?, ?, ?, ?) "
            "ON CONFLICT(meeting_id, email) DO UPDATE SET name=excluded.name, note=excluded.note",
            (rid, meeting_id, email, name, note, now_iso),
        )
    return {"registered": True, "meeting_id": meeting_id, "email": email, "name": name, "note": note}


def _db_is_registered(meeting_id: str, email: str) -> bool:
    with _connect_db() as conn:
        row = conn.execute("SELECT 1 FROM registrations WHERE meeting_id = ? AND email = ?", (meeting_id, email)).fetchone()
    return row is not None


def _db_registration_count(meeting_id: str) -> int:
    with _connect_db() as conn:
        row = conn.execute("SELECT COUNT(*) FROM registrations WHERE meeting_id = ?", (meeting_id,)).fetchone()
    return int(row[0] or 0) if row else 0


def _db_list_registrations(meeting_id: str) -> list[dict]:
    with _connect_db() as conn:
        conn.row_factory = sqlite3.Row
        rows = conn.execute(
            "SELECT email, name, note, created_at FROM registrations WHERE meeting_id = ? ORDER BY created_at DESC",
            (meeting_id,),
        ).fetchall()
    return [dict(r) for r in rows]


def _db_create_event(event_id: str, title: str, description: str, host_name: str, host_email: str, starts_at: str | None, sessions: list[dict]) -> dict:
    now_iso = datetime.now(timezone.utc).isoformat()
    created_sessions = []
    with _connect_db() as conn:
        conn.execute(
            "INSERT INTO events (id, title, description, host_name, host_email, starts_at, theme_color, created_at) VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
            (event_id, title, description, host_name, host_email, starts_at, "#06b6d4", now_iso),
        )
        for idx, s in enumerate(sessions[:20]):
            mid = generate_meeting_code()
            hk = secrets.token_urlsafe(16)
            stitle = (str(s.get("title") or f"Session {idx + 1}")).strip()[:120] or f"Session {idx + 1}"
            speaker = (str(s.get("speaker") or host_name)).strip()[:60] or host_name
            sfmt = str(s.get("session_format") or "webinar")
            if sfmt not in VALID_SESSION_FORMATS or sfmt == "event":
                sfmt = "webinar"
            scap = 1000 if sfmt == "webinar" else (500 if sfmt == "large" else 100)
            s_start = s.get("starts_at") or starts_at or now_iso
            conn.execute(
                "INSERT INTO meetings (id, title, host_name, scheduled_at, created_at, host_key, require_screen_approval, record_meeting, require_join_approval, duration_minutes, chat_view_mode, host_email, entry_bell_enabled, entry_bell_ringtone, num_rooms, allow_voice_changer, session_format, max_participants, recurrence, require_registration, is_pmi, last_started_at, ended_at, deleted_at, has_started) VALUES (?, ?, ?, ?, ?, ?, 1, 0, 0, 0, 'standard', ?, 1, 'classic', 1, 1, ?, ?, 'none', 0, 0, NULL, NULL, NULL, 0)",
                (mid, stitle, speaker, s_start, now_iso, hk, host_email, sfmt, scap),
            )
            sid = secrets.token_hex(8)
            conn.execute(
                "INSERT INTO event_sessions (id, event_id, meeting_id, title, speaker, starts_at, session_format, sort_order) VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                (sid, event_id, mid, stitle, speaker, s_start, sfmt, idx),
            )
            created_sessions.append({
                "id": sid, "meeting_id": mid, "host_key": hk, "title": stitle,
                "speaker": speaker, "starts_at": s_start, "session_format": sfmt,
            })
    return {
        "id": event_id, "title": title, "description": description, "host_name": host_name,
        "starts_at": starts_at, "sessions": created_sessions, "link": f"/event/{event_id}",
    }


def _db_list_events(host_email: str, include_all: bool = False) -> list[dict]:
    with _connect_db() as conn:
        conn.row_factory = sqlite3.Row
        if include_all:
            rows = conn.execute(
                "SELECT e.*, (SELECT COUNT(*) FROM event_sessions s WHERE s.event_id = e.id) AS session_count FROM events e ORDER BY e.created_at DESC"
            ).fetchall()
        else:
            rows = conn.execute(
                "SELECT e.*, (SELECT COUNT(*) FROM event_sessions s WHERE s.event_id = e.id) AS session_count FROM events e WHERE e.host_email = ? ORDER BY e.created_at DESC",
                (host_email,),
            ).fetchall()
    return [dict(r) for r in rows]


def _db_get_event(event_id: str) -> dict | None:
    with _connect_db() as conn:
        conn.row_factory = sqlite3.Row
        ev = conn.execute("SELECT * FROM events WHERE id = ?", (event_id,)).fetchone()
        if not ev:
            return None
        sess = conn.execute(
            "SELECT id, meeting_id, title, speaker, starts_at, session_format, sort_order FROM event_sessions WHERE event_id = ? ORDER BY sort_order ASC",
            (event_id,),
        ).fetchall()
    d = dict(ev)
    d["sessions"] = [dict(s) for s in sess]
    return d


def _db_add_event_session(event_id: str, host_email: str, title: str, speaker: str, sfmt: str, starts_at: str | None) -> dict:
    mid = generate_meeting_code()
    hk = secrets.token_urlsafe(16)
    now_iso = datetime.now(timezone.utc).isoformat()
    if sfmt not in VALID_SESSION_FORMATS or sfmt == "event":
        sfmt = "webinar"
    scap = 1000 if sfmt == "webinar" else (500 if sfmt == "large" else 100)
    s_start = starts_at or now_iso
    sid = secrets.token_hex(8)
    with _connect_db() as conn:
        max_ord = conn.execute("SELECT COALESCE(MAX(sort_order), -1) FROM event_sessions WHERE event_id = ?", (event_id,)).fetchone()[0]
        conn.execute(
            "INSERT INTO meetings (id, title, host_name, scheduled_at, created_at, host_key, require_screen_approval, record_meeting, require_join_approval, duration_minutes, chat_view_mode, host_email, entry_bell_enabled, entry_bell_ringtone, num_rooms, allow_voice_changer, session_format, max_participants, recurrence, require_registration, is_pmi, last_started_at, ended_at, deleted_at, has_started) VALUES (?, ?, ?, ?, ?, ?, 1, 0, 0, 0, 'standard', ?, 1, 'classic', 1, 1, ?, ?, 'none', 0, 0, NULL, NULL, NULL, 0)",
            (mid, title, speaker, s_start, now_iso, hk, host_email, sfmt, scap),
        )
        conn.execute(
            "INSERT INTO event_sessions (id, event_id, meeting_id, title, speaker, starts_at, session_format, sort_order) VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
            (sid, event_id, mid, title, speaker, s_start, sfmt, int(max_ord) + 1),
        )
    return {"id": sid, "meeting_id": mid, "host_key": hk, "title": title, "speaker": speaker, "starts_at": s_start, "session_format": sfmt}


def _db_delete_event(event_id: str) -> int:
    with _connect_db() as conn:
        conn.execute("DELETE FROM event_sessions WHERE event_id = ?", (event_id,))
        return conn.execute("DELETE FROM events WHERE id = ?", (event_id,)).rowcount


def _db_upsert_meeting_policy(room_id: str, require_join: bool, require_screen: bool, host_secret: str | None, auto_record: bool, duration_mins: int, chat_view_mode: str, entry_bell_enabled: bool, entry_bell_ringtone: str, num_rooms: int, allow_voice_changer: bool, host_email: str | None = None):
    cvm = "discord" if chat_view_mode == "discord" else "standard"
    bell_rt = entry_bell_ringtone if entry_bell_ringtone in VALID_BELL_RINGTONES else "classic"
    n_rooms = max(1, min(MAX_SUB_ROOMS, int(num_rooms or 1)))
    with _connect_db() as conn:
        existing = conn.execute("SELECT id FROM meetings WHERE id = ?", (room_id,)).fetchone()
        if existing:
            conn.execute(
                "UPDATE meetings SET require_join_approval = ?, require_screen_approval = ?, chat_view_mode = ?, entry_bell_enabled = ?, entry_bell_ringtone = ?, num_rooms = ?, allow_voice_changer = ?, host_key = COALESCE(host_key, ?), host_email = COALESCE(host_email, ?) WHERE id = ?",
                (int(require_join), int(require_screen), cvm, int(entry_bell_enabled), bell_rt, n_rooms, int(allow_voice_changer), host_secret, host_email, room_id),
            )
        else:
            conn.execute(
                "INSERT INTO meetings (id, title, host_name, scheduled_at, created_at, host_key, require_screen_approval, record_meeting, require_join_approval, duration_minutes, chat_view_mode, host_email, entry_bell_enabled, entry_bell_ringtone, num_rooms, allow_voice_changer, last_started_at, ended_at, deleted_at, has_started) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, NULL, NULL, NULL, 0)",
                (
                    room_id, f"Room {room_id}", "Host", None, datetime.now(timezone.utc).isoformat(),
                    host_secret, int(require_screen), int(auto_record), int(require_join), int(duration_mins), cvm, host_email, int(entry_bell_enabled), bell_rt, n_rooms, int(allow_voice_changer),
                ),
            )


async def get_meeting_row(meeting_id: str) -> dict | None:
    return await asyncio.to_thread(_db_get_meeting_row, meeting_id)


async def upsert_meeting_policy(room_id: str, meta: dict):
    await asyncio.to_thread(
        _db_upsert_meeting_policy,
        room_id,
        bool(meta["require_join_approval"]),
        bool(meta["require_screen_approval"]),
        meta.get("host_secret"),
        bool(meta["auto_record"]),
        int(meta.get("duration_minutes", 0)),
        meta.get("chat_view_mode", "standard"),
        bool(meta.get("entry_bell_enabled", True)),
        meta.get("entry_bell_ringtone", "classic"),
        int(meta.get("num_rooms", 1)),
        bool(meta.get("allow_voice_changer", True)),
        meta.get("host_email"),
    )


def is_main_host_request(request: Request) -> bool:
    client_ip = request.client.host if request.client else ""
    if client_ip not in ("127.0.0.1", "::1"):
        return False
    for hdr in ("x-forwarded-for", "x-real-ip", "forwarded", "cf-connecting-ip", "x-forwarded-host"):
        if request.headers.get(hdr):
            return False
    host_hdr = (request.headers.get("host") or "").split(":")[0].lower()
    return host_hdr in ("localhost", "127.0.0.1", "[::1]")


def require_main_host(request: Request):
    if not is_main_host_request(request):
        raise HTTPException(status_code=403, detail="Only the owner on the main host server can access this.")


def generate_meeting_code() -> str:
    alphabet = string.ascii_lowercase + string.digits
    return f"{''.join(secrets.choice(alphabet) for _ in range(3))}-{''.join(secrets.choice(alphabet) for _ in range(4))}-{''.join(secrets.choice(alphabet) for _ in range(3))}"


def decode_and_store_avatar(room_id: str, client_id: str, avatar_data_url: str | None) -> str:
    meta = room_meta.get(room_id)
    if not meta:
        return ""
    avatars = meta.setdefault("avatars", {})
    if not isinstance(avatar_data_url, str) or not avatar_data_url or len(avatar_data_url) > MAX_AVATAR_B64_LEN:
        avatars.pop(client_id, None)
        return ""
    for prefix, mime in SAFE_AVATAR_MIME.items():
        if avatar_data_url.startswith(prefix):
            b64_part = avatar_data_url[len(prefix):]
            if b64_part and BASE64_BODY_RE.match(b64_part):
                try:
                    raw = base64.b64decode(b64_part, validate=True)
                    if 10 < len(raw) <= 135_000:
                        ver = hashlib.sha1(raw).hexdigest()[:10]
                        avatars[client_id] = (raw, mime, ver)
                        return ver
                except Exception:
                    pass
            break
    avatars.pop(client_id, None)
    return ""


def sanitize_attachments(room_id: str, raw_atts) -> list[dict]:
    if not isinstance(raw_atts, list):
        return []
    meta = room_meta.get(room_id, {})
    chat_files = meta.get("chat_files", {})
    clean = []
    for att in raw_atts[:6]:
        if not isinstance(att, dict):
            continue
        fid = str(att.get("file_id", ""))
        finfo = chat_files.get(fid)
        if finfo:
            clean.append({
                "file_id": fid,
                "filename": finfo["filename"],
                "mime_type": finfo["mime_type"],
                "size": finfo["size"],
                "token": finfo["token"],
                "url": f"/api/chat-files/{room_id}/{fid}?token={finfo['token']}",
            })
    return clean


def get_lk_room_name(room_id: str, sub_room: int = 0) -> str:
    sr = max(0, int(sub_room or 0))
    return room_id if sr == 0 else f"{room_id}__r{sr}"


def mint_livekit_token(room_id: str, client_id: str, name: str, is_host: bool, sub_room: int = 0, can_publish: bool = True) -> str:
    lk_room_name = get_lk_room_name(room_id, sub_room)
    return (
        lk_api.AccessToken(LIVEKIT_API_KEY, LIVEKIT_API_SECRET)
        .with_identity(client_id)
        .with_name(name)
        .with_grants(
            lk_api.VideoGrants(
                room_join=True,
                room=lk_room_name,
                can_publish=bool(can_publish),
                can_subscribe=True,
                can_publish_data=True,
                room_admin=is_host,
            )
        )
        .to_jwt()
    )


def resolve_livekit_url_for_ws(ws: WebSocket) -> str:
    lk_parsed = urlsplit(LIVEKIT_URL)
    if lk_parsed.hostname not in ("localhost", "127.0.0.1", "::1"):
        return LIVEKIT_URL
    req_host = (ws.headers.get("host") or "").strip()
    if not req_host:
        return LIVEKIT_URL
    host_only = urlsplit(f"//{req_host}").hostname
    if not host_only or host_only in ("localhost", "127.0.0.1", "::1"):
        return LIVEKIT_URL
    port = lk_parsed.port or 7880
    xfp = (ws.headers.get("x-forwarded-proto") or "").split(",")[0].strip().lower()
    scheme = "wss" if (xfp == "https" or ws.url.scheme == "wss") else (lk_parsed.scheme or "ws")
    if ":" in host_only and not host_only.startswith("["):
        host_only = f"[{host_only}]"
    return f"{scheme}://{host_only}:{port}"


def cleanup_room_resources(room_id: str):
    meta = room_meta.pop(room_id, None)
    rooms.pop(room_id, None)
    waiting_rooms.pop(room_id, None)
    if meta:
        timer_task = meta.get("timer_task")
        if timer_task and not timer_task.done():
            timer_task.cancel()
        batch_task = meta.get("batch_task")
        if batch_task and not batch_task.done():
            batch_task.cancel()
        meta.get("pending_deltas", {}).clear()
        meta.get("avatars", {}).clear()
        for finfo in meta.get("chat_files", {}).values():
            try:
                Path(finfo["path"]).unlink(missing_ok=True)
            except Exception:
                pass


class AuthRegister(BaseModel):
    email: str
    password: str
    name: str = ""


class AuthLogin(BaseModel):
    email: str
    password: str


class MeetingCreate(BaseModel):
    title: str = "Instant Meeting"
    host_name: str = "Host"
    scheduled_at: str | None = None
    require_screen_approval: bool = True
    record_meeting: bool = False
    require_join_approval: bool = False
    duration_minutes: int = 0
    chat_view_mode: str = "standard"
    entry_bell_enabled: bool = True
    entry_bell_ringtone: str = "classic"
    num_rooms: int = 1
    allow_voice_changer: bool = True
    session_format: str = "regular"
    max_participants: int = 100
    recurrence: str = "none"
    require_registration: bool = False
    use_pmi: bool = False


class RegistrationCreate(BaseModel):
    name: str = ""
    note: str = ""


class EventSessionIn(BaseModel):
    title: str = "Session"
    speaker: str = "Host"
    session_format: str = "webinar"
    starts_at: str | None = None


class EventCreate(BaseModel):
    title: str = "Virtual Event"
    description: str = ""
    host_name: str = "Host"
    starts_at: str | None = None
    sessions: list[EventSessionIn] = []


def _find_favicon() -> tuple[Path | None, str]:
    for name, mime in (
        ("logo.png", "image/png"),
        ("Logo.png", "image/png"),
        ("logo.jpg", "image/jpeg"),
        ("logo.jpeg", "image/jpeg"),
        ("logo.webp", "image/webp"),
        ("favicon.png", "image/png"),
    ):
        p = BASE_DIR / name
        if p.exists():
            return p, mime
    return None, "image/png"


def _find_hero_image() -> tuple[Path | None, str]:
    for name, mime in (
        ("hero-meeting.jpg", "image/jpeg"),
        ("hero-meeting.jpeg", "image/jpeg"),
        ("hero-meeting.png", "image/png"),
        ("hero-meeting.webp", "image/webp"),
        ("hero.jpg", "image/jpeg"),
        ("hero.jpeg", "image/jpeg"),
        ("hero.png", "image/png"),
        ("hero.webp", "image/webp"),
        ("meeting.jpg", "image/jpeg"),
        ("meeting.png", "image/png"),
    ):
        p = BASE_DIR / name
        if p.exists():
            return p, mime
    return None, "image/jpeg"


@app.get("/favicon.ico", include_in_schema=False)
@app.get("/favicon.png", include_in_schema=False)
async def favicon():
    path, mime = _find_favicon()
    if path:
        return FileResponse(path, media_type=mime, headers={"Cache-Control": "public, max-age=3600"})
    raise HTTPException(status_code=404, detail="Favicon not found")


@app.get("/hero-image", include_in_schema=False)
async def hero_image():
    path, mime = _find_hero_image()
    if path:
        return FileResponse(path, media_type=mime, headers={"Cache-Control": "public, max-age=3600"})
    raise HTTPException(status_code=404, detail="Hero image not found")


@app.get("/")
@app.get("/room/{room_id}")
@app.get("/event/{event_id}")
async def serve_app(room_id: str | None = None, event_id: str | None = None):
    return HTMLResponse(
        HTML_CONTENT,
        headers={
            "Cache-Control": "no-store, no-cache, must-revalidate, max-age=0",
            "Pragma": "no-cache",
        },
    )


@app.get("/api/auth/me")
async def auth_me(request: Request):
    user = get_request_user(request)
    if not user:
        return {"authenticated": False}
    return {"authenticated": True, "email": user["email"], "name": user["name"]}


@app.post("/api/auth/register")
async def auth_register(payload: AuthRegister, request: Request, response: Response):
    check_rate_limit(f"auth:{get_client_ip(request)}", AUTH_RATE_LIMIT_PER_IP, 60.0)
    email = (payload.email or "").strip().lower()
    if not EMAIL_RE.match(email) or len(email) > 120:
        raise HTTPException(status_code=400, detail="Please enter a valid email address.")
    check_rate_limit(f"auth_email:{email}", AUTH_RATE_LIMIT_PER_EMAIL, 60.0)
    password = payload.password or ""
    if len(password) < 6 or len(password) > 128:
        raise HTTPException(status_code=400, detail="Password must be between 6 and 128 characters.")
    existing = await asyncio.to_thread(_db_get_user_by_email, email)
    if existing:
        raise HTTPException(status_code=409, detail="This email is already registered. Please sign in.")
    name = (payload.name or email.split("@")[0]).strip()[:60] or "User"
    user_id = secrets.token_hex(12)
    pw_hash = _hash_password(password)
    created_at = datetime.now(timezone.utc).isoformat()
    await asyncio.to_thread(_db_create_user, user_id, email, name, pw_hash, created_at)
    token = create_session_token(user_id, email, name)
    response.set_cookie(
        key=SESSION_COOKIE_NAME,
        value=token,
        max_age=SESSION_MAX_AGE,
        httponly=True,
        samesite="lax",
        secure=_is_https_request(request),
        path="/",
    )
    return {"authenticated": True, "email": email, "name": name}


@app.post("/api/auth/login")
async def auth_login(payload: AuthLogin, request: Request, response: Response):
    check_rate_limit(f"auth:{get_client_ip(request)}", AUTH_RATE_LIMIT_PER_IP, 60.0)
    email = (payload.email or "").strip().lower()
    password = payload.password or ""
    if not EMAIL_RE.match(email) or not password:
        raise HTTPException(status_code=400, detail="Invalid email or password.")
    check_rate_limit(f"auth_email:{email}", AUTH_RATE_LIMIT_PER_EMAIL, 60.0)
    user = await asyncio.to_thread(_db_get_user_by_email, email)
    if not user or not _verify_password(password, user["password_hash"]):
        raise HTTPException(status_code=401, detail="Incorrect email or password.")
    token = create_session_token(user["id"], user["email"], user["name"])
    response.set_cookie(
        key=SESSION_COOKIE_NAME,
        value=token,
        max_age=SESSION_MAX_AGE,
        httponly=True,
        samesite="lax",
        secure=_is_https_request(request),
        path="/",
    )
    return {"authenticated": True, "email": user["email"], "name": user["name"]}


@app.post("/api/auth/logout")
async def auth_logout(response: Response):
    response.delete_cookie(key=SESSION_COOKIE_NAME, path="/")
    return {"authenticated": False}


OAUTH_STATE_COOKIE = "fh_oauth_state"


def _get_oauth_configs() -> dict[str, dict]:
    return {
        "google": {
            "client_id": os.getenv("GOOGLE_CLIENT_ID", "").strip(),
            "client_secret": os.getenv("GOOGLE_CLIENT_SECRET", "").strip(),
            "auth_url": "https://accounts.google.com/o/oauth2/v2/auth",
            "token_url": "https://oauth2.googleapis.com/token",
            "userinfo_url": "https://openidconnect.googleapis.com/v1/userinfo",
            "scope": "openid email profile",
        },
        "github": {
            "client_id": os.getenv("GITHUB_CLIENT_ID", "").strip(),
            "client_secret": os.getenv("GITHUB_CLIENT_SECRET", "").strip(),
            "auth_url": "https://github.com/login/oauth/authorize",
            "token_url": "https://github.com/login/oauth/access_token",
            "userinfo_url": "https://api.github.com/user",
            "scope": "read:user user:email",
        },
        "facebook": {
            "client_id": os.getenv("FACEBOOK_CLIENT_ID", "").strip(),
            "client_secret": os.getenv("FACEBOOK_CLIENT_SECRET", "").strip(),
            "auth_url": "https://www.facebook.com/v19.0/dialog/oauth",
            "token_url": "https://graph.facebook.com/v19.0/oauth/access_token",
            "userinfo_url": "https://graph.facebook.com/me?fields=id,name,email",
            "scope": "email,public_profile",
        },
        "discord": {
            "client_id": os.getenv("DISCORD_CLIENT_ID", "").strip(),
            "client_secret": os.getenv("DISCORD_CLIENT_SECRET", "").strip(),
            "auth_url": "https://discord.com/api/oauth2/authorize",
            "token_url": "https://discord.com/api/oauth2/token",
            "userinfo_url": "https://discord.com/api/users/@me",
            "scope": "identify email",
        },
    }


def _oauth_base_url(request: Request) -> str:
    env_base = os.getenv("OAUTH_BASE_URL", "").strip().rstrip("/")
    if env_base:
        return env_base
    proto = (request.headers.get("x-forwarded-proto") or request.url.scheme).split(",")[0].strip()
    host = (request.headers.get("x-forwarded-host") or request.headers.get("host") or request.url.netloc).split(",")[0].strip()
    return f"{proto}://{host}"


def _oauth_http_json(url: str, data: dict | None = None, headers: dict | None = None) -> dict:
    hdrs = {"Accept": "application/json", "User-Agent": "Fire-Hub/1.0", **(headers or {})}
    body = urlencode(data).encode("utf-8") if data is not None else None
    if body is not None:
        hdrs.setdefault("Content-Type", "application/x-www-form-urlencoded")
    req = UrlRequest(url, data=body, headers=hdrs, method="POST" if body is not None else "GET")
    try:
        with urlopen(req, timeout=12) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except HTTPError as e:
        err_body = e.read().decode("utf-8", errors="ignore")
        raise RuntimeError(f"OAuth HTTP {e.code}: {err_body[:200]}")


@app.get("/api/auth/providers")
async def auth_providers():
    cfgs = _get_oauth_configs()
    return {name: bool(cfg["client_id"] and cfg["client_secret"]) for name, cfg in cfgs.items()}


def _safe_next_path(candidate: str) -> str:
    if isinstance(candidate, str) and candidate.startswith("/") and not candidate.startswith("//"):
        return candidate
    return "/"


@app.get("/api/auth/oauth/{provider}")
async def oauth_start(provider: str, request: Request, next: str = "/"):
    check_rate_limit(f"oauth:{get_client_ip(request)}", OAUTH_RATE_LIMIT_PER_IP, 60.0)
    provider = provider.lower()
    safe_next = _safe_next_path(next)
    if safe_next == "/":
        ref = (request.headers.get("referer") or "").strip()
        if ref:
            ref_path = urlsplit(ref).path or ""
            m_inv = re.match(r"^/(room|event)/([a-zA-Z0-9_.-]{3,64})/?$", ref_path)
            if m_inv:
                safe_next = f"/{m_inv.group(1)}/{m_inv.group(2)}"

    cfg = _get_oauth_configs().get(provider)
    if not cfg or not cfg["client_id"] or not cfg["client_secret"]:
        return RedirectResponse(f"{safe_next}?auth_error={quote(f'{provider.title()} sign-in is not configured on the server.')}")

    nonce = secrets.token_urlsafe(24)
    state_payload = json.dumps({"n": nonce, "next": safe_next, "exp": int(time.time()) + 600}, separators=(",", ":"))
    b64 = base64.urlsafe_b64encode(state_payload.encode("utf-8")).decode("ascii").rstrip("=")
    sig = hmac.new(SESSION_SECRET, b64.encode("ascii"), hashlib.sha256).hexdigest()
    state = f"{b64}.{sig}"

    redirect_uri = f"{_oauth_base_url(request)}/api/auth/oauth/{provider}/callback"
    params = {
        "client_id": cfg["client_id"],
        "redirect_uri": redirect_uri,
        "response_type": "code",
        "scope": cfg["scope"],
        "state": state,
    }
    if provider == "google":
        params["prompt"] = "select_account"

    resp = RedirectResponse(f"{cfg['auth_url']}?{urlencode(params)}")
    resp.set_cookie(
        key=OAUTH_STATE_COOKIE,
        value=nonce,
        max_age=600,
        httponly=True,
        samesite="lax",
        secure=_is_https_request(request),
        path="/",
    )
    return resp


@app.get("/api/auth/oauth/{provider}/callback")
async def oauth_callback(provider: str, request: Request, code: str = "", state: str = "", error: str = ""):
    check_rate_limit(f"oauth:{get_client_ip(request)}", OAUTH_RATE_LIMIT_PER_IP, 60.0)
    provider = provider.lower()
    cfg = _get_oauth_configs().get(provider)

    cookie_nonce = request.cookies.get(OAUTH_STATE_COOKIE, "")
    safe_next = "/"
    try:
        b64, sig = state.rsplit(".", 1)
        expected_sig = hmac.new(SESSION_SECRET, b64.encode("ascii"), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(sig, expected_sig):
            raise ValueError("Bad signature")
        padded = b64 + "=" * (-len(b64) % 4)
        st = json.loads(base64.urlsafe_b64decode(padded.encode("ascii")).decode("utf-8"))
        safe_next = _safe_next_path(st.get("next", "/"))
        if int(st.get("exp", 0)) < int(time.time()) or not cookie_nonce or not secrets.compare_digest(st.get("n", ""), cookie_nonce):
            raise ValueError("Expired or mismatched state")
    except Exception:
        return RedirectResponse(f"{safe_next}?auth_error=Invalid+or+expired+login+session.+Please+try+again.")

    if error or not code or not cfg or not cfg["client_id"] or not cfg["client_secret"]:
        return RedirectResponse(f"{safe_next}?auth_error={quote(error or 'OAuth login cancelled or failed.')}")

    redirect_uri = f"{_oauth_base_url(request)}/api/auth/oauth/{provider}/callback"
    try:
        token_data = await asyncio.to_thread(
            _oauth_http_json,
            cfg["token_url"],
            {
                "client_id": cfg["client_id"],
                "client_secret": cfg["client_secret"],
                "code": code,
                "redirect_uri": redirect_uri,
                "grant_type": "authorization_code",
            },
        )
        access_token = token_data.get("access_token", "")
        if not access_token:
            raise RuntimeError("Missing access token")

        profile = await asyncio.to_thread(
            _oauth_http_json,
            cfg["userinfo_url"],
            None,
            {"Authorization": f"Bearer {access_token}"},
        )
        email = (profile.get("email") or profile.get("mail") or profile.get("userPrincipalName") or "").strip().lower()
        if provider == "github" and not EMAIL_RE.match(email):
            emails = await asyncio.to_thread(
                _oauth_http_json,
                "https://api.github.com/user/emails",
                None,
                {"Authorization": f"Bearer {access_token}"},
            )
            if isinstance(emails, list):
                chosen = (
                    next((e for e in emails if e.get("primary") and e.get("verified")), None)
                    or next((e for e in emails if e.get("verified")), None)
                    or (emails[0] if emails else None)
                )
                if chosen and chosen.get("email"):
                    email = str(chosen["email"]).strip().lower()
        name = (profile.get("global_name") or profile.get("name") or profile.get("displayName") or profile.get("login") or profile.get("username") or email.split("@")[0] or "User").strip()[:60]
        if not EMAIL_RE.match(email):
            return RedirectResponse(f"{safe_next}?auth_error=Your+account+did+not+return+a+valid+email+address.")
    except Exception:
        return RedirectResponse(f"{safe_next}?auth_error={quote(f'{provider.title()} sign-in failed. Check server credentials and redirect URI.')}")

    user = await asyncio.to_thread(_db_get_user_by_email, email)
    if not user:
        user_id = secrets.token_hex(12)
        pw_hash = _hash_password(secrets.token_urlsafe(32))
        await asyncio.to_thread(_db_create_user, user_id, email, name, pw_hash, datetime.now(timezone.utc).isoformat())
    else:
        user_id = user["id"]
        name = user["name"] or name

    session_token = create_session_token(user_id, email, name)
    resp = RedirectResponse(safe_next)
    resp.delete_cookie(key=OAUTH_STATE_COOKIE, path="/")
    resp.set_cookie(
        key=SESSION_COOKIE_NAME,
        value=session_token,
        max_age=SESSION_MAX_AGE,
        httponly=True,
        samesite="lax",
        secure=_is_https_request(request),
        path="/",
    )
    return resp
    HOST_MARKER_CS = r"""using System;
using System.Collections.Generic;
using System.Drawing;
using System.Drawing.Drawing2D;
using System.Runtime.InteropServices;
using System.Windows.Forms;

namespace FireHubMarker {
    internal class Stroke {
        public string Tool;
        public Color Color;
        public int Size;
        public List<PointF> Points;
        public PointF Start;
        public PointF End;
    }

    internal class InkForm : Form {
        private static readonly Color TransKey = Color.FromArgb(1, 2, 3);
        public List<Stroke> History = new List<Stroke>();
        public Stroke CurrentStroke = null;
        private const int WS_EX_TRANSPARENT = 0x20;
        private const int WS_EX_TOOLWINDOW = 0x80;
        private const int WS_EX_NOACTIVATE = 0x08000000;

        public InkForm() {
            FormBorderStyle = FormBorderStyle.None;
            ShowInTaskbar = false;
            TopMost = true;
            BackColor = TransKey;
            TransparencyKey = TransKey;
            StartPosition = FormStartPosition.Manual;
            Bounds = SystemInformation.VirtualScreen;
            SetStyle(ControlStyles.OptimizedDoubleBuffer | ControlStyles.AllPaintingInWmPaint | ControlStyles.UserPaint, true);
        }

        protected override CreateParams CreateParams {
            get {
                CreateParams cp = base.CreateParams;
                cp.ExStyle |= WS_EX_TRANSPARENT | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE;
                return cp;
            }
        }

        protected override bool ShowWithoutActivation {
            get { return true; }
        }

        protected override void OnPaint(PaintEventArgs e) {
            base.OnPaint(e);
            Graphics g = e.Graphics;
            g.SmoothingMode = SmoothingMode.None;
            g.PixelOffsetMode = PixelOffsetMode.Half;

            for (int i = 0; i < History.Count; i++) {
                DrawStroke(g, History[i]);
            }
            if (CurrentStroke != null) {
                DrawStroke(g, CurrentStroke);
            }
        }

        private void DrawStroke(Graphics g, Stroke s) {
            if (s == null) return;
            if (s.Tool == "pen" || s.Tool == "marker" || s.Tool == "eraser") {
                if (s.Points == null || s.Points.Count == 0) return;
                float w = s.Tool == "eraser" ? s.Size * 5f : (s.Tool == "marker" ? s.Size * 3f : (float)s.Size);
                if (s.Points.Count == 1) {
                    PointF pt = s.Points[0];
                    if (s.Tool == "eraser") {
                        using (SolidBrush br = new SolidBrush(TransKey)) {
                            g.FillEllipse(br, pt.X - w / 2f, pt.Y - w / 2f, w, w);
                        }
                    } else if (s.Tool == "marker") {
                        using (HatchBrush hb = new HatchBrush(HatchStyle.Percent50, s.Color, TransKey)) {
                            g.FillEllipse(hb, pt.X - w / 2f, pt.Y - w / 2f, w, w);
                        }
                    } else {
                        using (SolidBrush br = new SolidBrush(s.Color)) {
                            g.FillEllipse(br, pt.X - w / 2f, pt.Y - w / 2f, w, w);
                        }
                    }
                    return;
                }
                if (s.Tool == "eraser") {
                    using (Pen p = new Pen(TransKey, w)) {
                        p.StartCap = LineCap.Round;
                        p.EndCap = LineCap.Round;
                        p.LineJoin = LineJoin.Round;
                        g.DrawLines(p, s.Points.ToArray());
                    }
                } else if (s.Tool == "marker") {
                    using (HatchBrush hb = new HatchBrush(HatchStyle.Percent50, s.Color, TransKey))
                    using (Pen p = new Pen(hb, w)) {
                        p.StartCap = LineCap.Round;
                        p.EndCap = LineCap.Round;
                        p.LineJoin = LineJoin.Round;
                        g.DrawLines(p, s.Points.ToArray());
                    }
                } else {
                    using (Pen p = new Pen(s.Color, w)) {
                        p.StartCap = LineCap.Round;
                        p.EndCap = LineCap.Round;
                        p.LineJoin = LineJoin.Round;
                        g.DrawLines(p, s.Points.ToArray());
                    }
                }
            } else if (s.Tool == "arrow") {
                using (Pen p = new Pen(s.Color, (float)s.Size))
                using (AdjustableArrowCap cap = new AdjustableArrowCap(Math.Max(4f, s.Size * 0.9f), Math.Max(5f, s.Size * 1.15f), true)) {
                    p.StartCap = LineCap.Round;
                    p.CustomEndCap = cap;
                    g.DrawLine(p, s.Start, s.End);
                }
            } else if (s.Tool == "circle") {
                float x = Math.Min(s.Start.X, s.End.X);
                float y = Math.Min(s.Start.Y, s.End.Y);
                float rw = Math.Max(1f, Math.Abs(s.End.X - s.Start.X));
                float rh = Math.Max(1f, Math.Abs(s.End.Y - s.Start.Y));
                using (Pen p = new Pen(s.Color, (float)s.Size)) {
                    g.DrawEllipse(p, x, y, rw, rh);
                }
            } else if (s.Tool == "rect") {
                float x = Math.Min(s.Start.X, s.End.X);
                float y = Math.Min(s.Start.Y, s.End.Y);
                float rw = Math.Max(1f, Math.Abs(s.End.X - s.Start.X));
                float rh = Math.Max(1f, Math.Abs(s.End.Y - s.Start.Y));
                using (Pen p = new Pen(s.Color, (float)s.Size)) {
                    g.DrawRectangle(p, x, y, rw, rh);
                }
            }
        }
    }

    internal class CatchForm : Form {
        private const int WS_EX_TOOLWINDOW = 0x80;
        public CatchForm() {
            FormBorderStyle = FormBorderStyle.None;
            ShowInTaskbar = false;
            TopMost = true;
            BackColor = Color.Black;
            Opacity = 0.01;
            Cursor = Cursors.Cross;
            StartPosition = FormStartPosition.Manual;
            Bounds = SystemInformation.VirtualScreen;
        }
        protected override CreateParams CreateParams {
            get {
                CreateParams cp = base.CreateParams;
                cp.ExStyle |= WS_EX_TOOLWINDOW;
                return cp;
            }
        }
    }

    internal class ToolbarForm : Form {
        private InkForm inkWin;
        private CatchForm catchWin;
        private bool drawEnabled = false;
        private bool inkHidden = false;
        private string currentTool = "pen";
        private Color currentColor = Color.FromArgb(239, 68, 68);
        private int currentSize = 6;
        private bool isDrawing = false;
        private Stroke activeStroke = null;
        private Point dragStart;
        private bool isDragging = false;

        private Button drawBtn;
        private Button hideBtn;
        private Dictionary<string, Button> toolBtns = new Dictionary<string, Button>();
        private Dictionary<Color, Button> colorBtns = new Dictionary<Color, Button>();
        private Dictionary<int, Button> sizeBtns = new Dictionary<int, Button>();

        public ToolbarForm() {
            Text = "Fire-Hub Host Marker";
            FormBorderStyle = FormBorderStyle.None;
            TopMost = true;
            BackColor = Color.FromArgb(17, 24, 39);
            StartPosition = FormStartPosition.Manual;
            AutoSize = true;
            AutoSizeMode = AutoSizeMode.GrowAndShrink;
            Padding = new Padding(6, 5, 6, 5);
            KeyPreview = true;

            inkWin = new InkForm();
            catchWin = new CatchForm();
            inkWin.Show();

            BuildToolbarUI();
            Rectangle scr = Screen.PrimaryScreen.WorkingArea;
            Location = new Point(Math.Max(20, (scr.Width - Width) / 2), 16);

            catchWin.MouseDown += CatchWin_MouseDown;
            catchWin.MouseMove += CatchWin_MouseMove;
            catchWin.MouseUp += CatchWin_MouseUp;
            catchWin.KeyDown += Any_KeyDown;
            KeyDown += Any_KeyDown;
            Resize += ToolbarForm_Resize;
            FormClosed += delegate {
                try { catchWin.Close(); } catch { }
                try { inkWin.Close(); } catch { }
            };
        }

        private void ToolbarForm_Resize(object sender, EventArgs e) {
            if (WindowState == FormWindowState.Normal) {
                LiftStack();
            }
        }

        private void Any_KeyDown(object sender, KeyEventArgs e) {
            if (e.KeyCode == Keys.Escape && drawEnabled) {
                SetDrawMode(false);
            }
        }

        private void BuildToolbarUI() {
            FlowLayoutPanel bar = new FlowLayoutPanel();
            bar.AutoSize = true;
            bar.WrapContents = false;
            bar.BackColor = Color.FromArgb(17, 24, 39);
            bar.Margin = new Padding(0);
            bar.Padding = new Padding(0);

            Label grip = new Label();
            grip.Text = "::";
            grip.ForeColor = Color.FromArgb(148, 163, 184);
            grip.BackColor = Color.FromArgb(30, 41, 59);
            grip.Font = new Font("Segoe UI", 9.5f, FontStyle.Bold);
            grip.AutoSize = false;
            grip.Size = new Size(24, 30);
            grip.TextAlign = ContentAlignment.MiddleCenter;
            grip.Cursor = Cursors.SizeAll;
            grip.Margin = new Padding(2, 1, 4, 1);
            grip.MouseDown += delegate(object s, MouseEventArgs e) {
                if (e.Button == MouseButtons.Left) { isDragging = true; dragStart = e.Location; }
            };
            grip.MouseMove += delegate(object s, MouseEventArgs e) {
                if (isDragging) {
                    Point p = PointToScreen(e.Location);
                    Location = new Point(p.X - dragStart.X, p.Y - dragStart.Y);
                }
            };
            grip.MouseUp += delegate { isDragging = false; };
            bar.Controls.Add(grip);

            drawBtn = MakeBtn("Draw: OFF", Color.FromArgb(51, 65, 85), Color.FromArgb(248, 250, 252));
            drawBtn.Click += delegate { SetDrawMode(!drawEnabled); };
            bar.Controls.Add(drawBtn);

            string[][] tools = new string[][] {
                new string[] { "pen", "Pen" },
                new string[] { "marker", "Marker" },
                new string[] { "arrow", "Arrow" },
                new string[] { "circle", "Circle" },
                new string[] { "rect", "Box" },
                new string[] { "eraser", "Eraser" }
            };
            for (int i = 0; i < tools.Length; i++) {
                string key = tools[i][0];
                string lbl = tools[i][1];
                Button tb = MakeBtn(lbl, key == "pen" ? Color.FromArgb(26, 115, 232) : Color.FromArgb(30, 41, 59), Color.FromArgb(248, 250, 252));
                tb.Click += delegate { SelectTool(key); };
                toolBtns[key] = tb;
                bar.Controls.Add(tb);
            }

            Color[] colors = new Color[] {
                Color.FromArgb(239, 68, 68),
                Color.FromArgb(250, 204, 21),
                Color.FromArgb(34, 211, 238),
                Color.FromArgb(34, 197, 94),
                Color.White,
                Color.FromArgb(17, 24, 39)
            };
            for (int i = 0; i < colors.Length; i++) {
                Color col = colors[i];
                Button cb = new Button();
                cb.Text = "";
                cb.BackColor = col;
                cb.FlatStyle = FlatStyle.Flat;
                cb.Size = new Size(24, 24);
                cb.Margin = new Padding(2, 4, 2, 1);
                cb.FlatAppearance.BorderColor = col == currentColor ? Color.FromArgb(56, 189, 248) : Color.FromArgb(100, 116, 139);
                cb.FlatAppearance.BorderSize = col == currentColor ? 2 : 1;
                cb.Click += delegate { SelectColor(col); };
                colorBtns[col] = cb;
                bar.Controls.Add(cb);
            }

            int[] sizes = new int[] { 3, 6, 12 };
            string[] sizeLabels = new string[] { "S", "M", "L" };
            for (int i = 0; i < sizes.Length; i++) {
                int sz = sizes[i];
                Button sb = MakeBtn(sizeLabels[i], sz == currentSize ? Color.FromArgb(26, 115, 232) : Color.FromArgb(30, 41, 59), Color.FromArgb(248, 250, 252));
                sb.Click += delegate { SelectSize(sz); };
                sizeBtns[sz] = sb;
                bar.Controls.Add(sb);
            }

            Button undoBtn = MakeBtn("Undo", Color.FromArgb(51, 65, 85), Color.FromArgb(248, 250, 252));
            undoBtn.Click += delegate {
                if (inkWin.History.Count > 0) {
                    inkWin.History.RemoveAt(inkWin.History.Count - 1);
                    inkWin.Invalidate();
                }
            };
            bar.Controls.Add(undoBtn);

            Button clearBtn = MakeBtn("Clear", Color.FromArgb(185, 28, 28), Color.White);
            clearBtn.Click += delegate {
                inkWin.History.Clear();
                inkWin.CurrentStroke = null;
                inkWin.Invalidate();
            };
            bar.Controls.Add(clearBtn);

            Button minBtn = MakeBtn("Min", Color.FromArgb(2, 132, 199), Color.White);
            minBtn.Click += delegate {
                SetDrawMode(false);
                WindowState = FormWindowState.Minimized;
            };
            bar.Controls.Add(minBtn);

            hideBtn = MakeBtn("Hide", Color.FromArgb(71, 85, 105), Color.White);
            hideBtn.Click += delegate {
                SetDrawMode(false);
                inkHidden = true;
                hideBtn.Text = "Hidden";
                hideBtn.BackColor = Color.FromArgb(15, 118, 110);
                inkWin.Hide();
                WindowState = FormWindowState.Minimized;
            };
            bar.Controls.Add(hideBtn);

            Button closeBtn = MakeBtn("X", Color.FromArgb(220, 38, 38), Color.White);
            closeBtn.Click += delegate { Close(); };
            bar.Controls.Add(closeBtn);

            Controls.Add(bar);
        }

        private Button MakeBtn(string text, Color bg, Color fg) {
            Button b = new Button();
            b.Text = text;
            b.BackColor = bg;
            b.ForeColor = fg;
            b.FlatStyle = FlatStyle.Flat;
            b.FlatAppearance.BorderSize = 0;
            b.AutoSize = true;
            b.AutoSizeMode = AutoSizeMode.GrowAndShrink;
            b.Padding = new Padding(6, 3, 6, 3);
            b.Margin = new Padding(2, 1, 2, 1);
            b.Font = new Font("Segoe UI", 9f, FontStyle.Bold);
            b.Cursor = Cursors.Hand;
            return b;
        }

        private void LiftStack() {
            if (inkHidden) {
                inkHidden = false;
                hideBtn.Text = "Hide";
                hideBtn.BackColor = Color.FromArgb(71, 85, 105);
            }
            inkWin.Bounds = SystemInformation.VirtualScreen;
            if (!inkWin.Visible) inkWin.Show();
            inkWin.TopMost = true;
            if (drawEnabled) {
                catchWin.Bounds = SystemInformation.VirtualScreen;
                if (!catchWin.Visible) catchWin.Show();
                catchWin.TopMost = true;
            }
            TopMost = true;
            BringToFront();
        }

        private void SetDrawMode(bool enabled) {
            drawEnabled = enabled;
            if (enabled) {
                drawBtn.Text = "Draw: ON";
                drawBtn.BackColor = Color.FromArgb(22, 163, 74);
                drawBtn.ForeColor = Color.White;
                LiftStack();
            } else {
                drawBtn.Text = "Draw: OFF";
                drawBtn.BackColor = Color.FromArgb(51, 65, 85);
                drawBtn.ForeColor = Color.FromArgb(248, 250, 252);
                catchWin.Hide();
                TopMost = true;
                BringToFront();
            }
        }

        private void SelectTool(string tool) {
            currentTool = tool;
            foreach (KeyValuePair<string, Button> kv in toolBtns) {
                kv.Value.BackColor = kv.Key == tool ? Color.FromArgb(26, 115, 232) : Color.FromArgb(30, 41, 59);
            }
            if (!drawEnabled) SetDrawMode(true);
        }

        private void SelectColor(Color col) {
            currentColor = col;
            foreach (KeyValuePair<Color, Button> kv in colorBtns) {
                kv.Value.FlatAppearance.BorderColor = kv.Key == col ? Color.FromArgb(56, 189, 248) : Color.FromArgb(100, 116, 139);
                kv.Value.FlatAppearance.BorderSize = kv.Key == col ? 2 : 1;
            }
            if (currentTool == "eraser") SelectTool("pen");
        }

        private void SelectSize(int sz) {
            currentSize = sz;
            foreach (KeyValuePair<int, Button> kv in sizeBtns) {
                kv.Value.BackColor = kv.Key == sz ? Color.FromArgb(26, 115, 232) : Color.FromArgb(30, 41, 59);
            }
        }

        private PointF ToInkPoint(Point screenPt) {
            Rectangle vs = SystemInformation.VirtualScreen;
            return new PointF(screenPt.X - vs.Left, screenPt.Y - vs.Top);
        }

        private void CatchWin_MouseDown(object sender, MouseEventArgs e) {
            if (!drawEnabled || e.Button != MouseButtons.Left) return;
            PointF pt = ToInkPoint(catchWin.PointToScreen(e.Location));
            isDrawing = true;
            activeStroke = new Stroke();
            activeStroke.Tool = currentTool;
            activeStroke.Color = currentColor;
            activeStroke.Size = currentSize;
            activeStroke.Start = pt;
            activeStroke.End = pt;
            activeStroke.Points = new List<PointF>();
            activeStroke.Points.Add(pt);
            inkWin.CurrentStroke = activeStroke;
            inkWin.Invalidate();
        }

        private void CatchWin_MouseMove(object sender, MouseEventArgs e) {
            if (!isDrawing || activeStroke == null) return;
            PointF pt = ToInkPoint(catchWin.PointToScreen(e.Location));
            if (activeStroke.Tool == "pen" || activeStroke.Tool == "marker" || activeStroke.Tool == "eraser") {
                activeStroke.Points.Add(pt);
            } else {
                activeStroke.End = pt;
            }
            inkWin.Invalidate();
        }

        private void CatchWin_MouseUp(object sender, MouseEventArgs e) {
            if (!isDrawing || activeStroke == null) return;
            isDrawing = false;
            inkWin.History.Add(activeStroke);
            inkWin.CurrentStroke = null;
            activeStroke = null;
            inkWin.Invalidate();
            TopMost = true;
            BringToFront();
        }
    }

    internal static class Program {
        [DllImport("user32.dll")]
        private static extern bool SetProcessDPIAware();

        [STAThread]
        static void Main() {
            try { SetProcessDPIAware(); } catch { }
            Application.EnableVisualStyles();
            Application.SetCompatibleTextRenderingDefault(false);
            Application.Run(new ToolbarForm());
        }
    }
}
"""


HOST_MARKER_INSTALLER_CS = r"""using System;
using System.Diagnostics;
using System.Drawing;
using System.IO;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Text;
using System.Windows.Forms;
using Microsoft.Win32;

namespace FireHubSetup {
    internal class SetupForm : Form {
        private const string AppName = "Fire-Hub Desktop Marker";
        private const string RegKeyPath = @"Software\Microsoft\Windows\CurrentVersion\Uninstall\FireHubDesktopMarker";

        private TextBox pathBox;
        private CheckBox desktopChk;
        private CheckBox startMenuChk;
        private CheckBox launchChk;
        private Label statusLbl;
        private Button installBtn;

        public SetupForm() {
            Text = AppName + " Setup";
            BackColor = Color.FromArgb(15, 23, 42);
            FormBorderStyle = FormBorderStyle.FixedDialog;
            MaximizeBox = false;
            StartPosition = FormStartPosition.CenterScreen;
            ClientSize = new Size(510, 345);

            Panel hdr = new Panel();
            hdr.Dock = DockStyle.Top;
            hdr.Height = 68;
            hdr.BackColor = Color.FromArgb(17, 24, 39);
            hdr.Padding = new Padding(18, 12, 18, 8);

            Label titleLbl = new Label();
            titleLbl.Text = "Fire-Hub Desktop Marker Setup";
            titleLbl.ForeColor = Color.FromArgb(56, 189, 248);
            titleLbl.Font = new Font("Segoe UI", 13f, FontStyle.Bold);
            titleLbl.AutoSize = true;
            titleLbl.Location = new Point(18, 12);

            Label subLbl = new Label();
            subLbl.Text = "Standalone Windows installer (No Python required)";
            subLbl.ForeColor = Color.FromArgb(148, 163, 184);
            subLbl.Font = new Font("Segoe UI", 9f);
            subLbl.AutoSize = true;
            subLbl.Location = new Point(18, 40);

            hdr.Controls.Add(titleLbl);
            hdr.Controls.Add(subLbl);

            Label destLbl = new Label();
            destLbl.Text = "Destination Folder:";
            destLbl.ForeColor = Color.FromArgb(226, 232, 240);
            destLbl.Font = new Font("Segoe UI", 9f, FontStyle.Bold);
            destLbl.AutoSize = true;
            destLbl.Location = new Point(18, 84);

            string localApp = Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData);
            pathBox = new TextBox();
            pathBox.Text = Path.Combine(localApp, "Programs", AppName);
            pathBox.BackColor = Color.FromArgb(30, 41, 59);
            pathBox.ForeColor = Color.FromArgb(248, 250, 252);
            pathBox.BorderStyle = BorderStyle.FixedSingle;
            pathBox.Font = new Font("Segoe UI", 9f);
            pathBox.Location = new Point(18, 108);
            pathBox.Size = new Size(382, 26);

            Button browseBtn = new Button();
            browseBtn.Text = "Browse...";
            browseBtn.BackColor = Color.FromArgb(51, 65, 85);
            browseBtn.ForeColor = Color.White;
            browseBtn.FlatStyle = FlatStyle.Flat;
            browseBtn.FlatAppearance.BorderSize = 0;
            browseBtn.Font = new Font("Segoe UI", 9f);
            browseBtn.Location = new Point(408, 107);
            browseBtn.Size = new Size(84, 27);
            browseBtn.Click += delegate {
                using (FolderBrowserDialog fbd = new FolderBrowserDialog()) {
                    fbd.SelectedPath = pathBox.Text;
                    if (fbd.ShowDialog() == DialogResult.OK && !string.IsNullOrEmpty(fbd.SelectedPath)) {
                        pathBox.Text = Path.Combine(fbd.SelectedPath, AppName);
                    }
                }
            };

            desktopChk = MakeCheck("Create a Desktop shortcut", true, 152);
            startMenuChk = MakeCheck("Create Start Menu shortcuts (includes Uninstaller)", true, 180);
            launchChk = MakeCheck("Launch Fire-Hub Desktop Marker after installation", true, 208);

            statusLbl = new Label();
            statusLbl.Text = "Ready to install Fire-Hub Desktop Marker.";
            statusLbl.ForeColor = Color.FromArgb(103, 232, 249);
            statusLbl.Font = new Font("Segoe UI", 9f);
            statusLbl.AutoSize = true;
            statusLbl.Location = new Point(18, 248);

            Panel footer = new Panel();
            footer.Dock = DockStyle.Bottom;
            footer.Height = 56;
            footer.BackColor = Color.FromArgb(17, 24, 39);

            Button cancelBtn = new Button();
            cancelBtn.Text = "Cancel";
            cancelBtn.BackColor = Color.FromArgb(51, 65, 85);
            cancelBtn.ForeColor = Color.White;
            cancelBtn.FlatStyle = FlatStyle.Flat;
            cancelBtn.FlatAppearance.BorderSize = 0;
            cancelBtn.Font = new Font("Segoe UI", 9f, FontStyle.Bold);
            cancelBtn.Size = new Size(86, 32);
            cancelBtn.Location = new Point(406, 12);
            cancelBtn.Click += delegate { Close(); };

            installBtn = new Button();
            installBtn.Text = "Install";
            installBtn.BackColor = Color.FromArgb(6, 182, 212);
            installBtn.ForeColor = Color.FromArgb(4, 19, 26);
            installBtn.FlatStyle = FlatStyle.Flat;
            installBtn.FlatAppearance.BorderSize = 0;
            installBtn.Font = new Font("Segoe UI", 9f, FontStyle.Bold);
            installBtn.Size = new Size(92, 32);
            installBtn.Location = new Point(304, 12);
            installBtn.Click += InstallBtn_Click;

            footer.Controls.Add(installBtn);
            footer.Controls.Add(cancelBtn);

            Controls.Add(hdr);
            Controls.Add(destLbl);
            Controls.Add(pathBox);
            Controls.Add(browseBtn);
            Controls.Add(desktopChk);
            Controls.Add(startMenuChk);
            Controls.Add(launchChk);
            Controls.Add(statusLbl);
            Controls.Add(footer);
        }

        private CheckBox MakeCheck(string text, bool checkedVal, int top) {
            CheckBox cb = new CheckBox();
            cb.Text = text;
            cb.Checked = checkedVal;
            cb.ForeColor = Color.FromArgb(226, 232, 240);
            cb.Font = new Font("Segoe UI", 9f);
            cb.AutoSize = true;
            cb.Location = new Point(18, top);
            return cb;
        }

        private void CreateShortcut(string lnkPath, string targetPath, string args, string workDir) {
            string dir = Path.GetDirectoryName(lnkPath);
            if (!string.IsNullOrEmpty(dir)) Directory.CreateDirectory(dir);
            Type shellType = Type.GetTypeFromProgID("WScript.Shell");
            object shell = Activator.CreateInstance(shellType);
            object sc = shellType.InvokeMember("CreateShortcut", BindingFlags.InvokeMethod, null, shell, new object[] { lnkPath });
            Type scType = sc.GetType();
            scType.InvokeMember("TargetPath", BindingFlags.SetProperty, null, sc, new object[] { targetPath });
            if (!string.IsNullOrEmpty(args)) {
                scType.InvokeMember("Arguments", BindingFlags.SetProperty, null, sc, new object[] { args });
            }
            scType.InvokeMember("WorkingDirectory", BindingFlags.SetProperty, null, sc, new object[] { workDir });
            scType.InvokeMember("Description", BindingFlags.SetProperty, null, sc, new object[] { AppName });
            scType.InvokeMember("Save", BindingFlags.InvokeMethod, null, sc, null);
        }

        private void InstallBtn_Click(object sender, EventArgs e) {
            try {
                string dest = (pathBox.Text ?? "").Trim();
                if (string.IsNullOrEmpty(dest)) {
                    MessageBox.Show("Please choose an installation folder.", "Invalid Path", MessageBoxButtons.OK, MessageBoxIcon.Error);
                    return;
                }
                installBtn.Enabled = false;
                statusLbl.Text = "Installing Fire-Hub Desktop Marker...";
                Application.DoEvents();

                Process[] running = Process.GetProcessesByName("host_marker");
                for (int i = 0; i < running.Length; i++) {
                    try { running[i].Kill(); running[i].WaitForExit(1500); } catch { }
                }

                Directory.CreateDirectory(dest);
                string exeOut = Path.Combine(dest, "host_marker.exe");
                using (Stream res = Assembly.GetExecutingAssembly().GetManifestResourceStream("host_marker.exe")) {
                    if (res == null) throw new Exception("Embedded host_marker.exe resource missing.");
                    using (FileStream fs = File.Create(exeOut)) {
                        res.CopyTo(fs);
                    }
                }

                string appData = Environment.GetFolderPath(Environment.SpecialFolder.ApplicationData);
                string startDir = Path.Combine(appData, "Microsoft", "Windows", "Start Menu", "Programs", AppName);
                string desktopDir = Environment.GetFolderPath(Environment.SpecialFolder.DesktopDirectory);
                string desktopLnk = Path.Combine(desktopDir, AppName + ".lnk");

                string uninstallBat = Path.Combine(dest, "uninstall.bat");
                StringBuilder ub = new StringBuilder();
                ub.AppendLine("@echo off");
                ub.AppendLine("taskkill /f /im host_marker.exe >nul 2>&1");
                ub.AppendLine("del /f /q \"" + desktopLnk + "\" >nul 2>&1");
                ub.AppendLine("rmdir /s /q \"" + startDir + "\" >nul 2>&1");
                ub.AppendLine("reg delete \"HKCU\\" + RegKeyPath + "\" /f >nul 2>&1");
                ub.AppendLine("start \"\" /b cmd /c \"timeout /t 1 /nobreak >nul & rmdir /s /q \"\"" + dest + "\"\"\"");
                ub.AppendLine("exit /b 0");
                File.WriteAllText(uninstallBat, ub.ToString(), Encoding.ASCII);

                statusLbl.Text = "Creating shortcuts...";
                Application.DoEvents();
                if (desktopChk.Checked) {
                    CreateShortcut(desktopLnk, exeOut, "", dest);
                }
                if (startMenuChk.Checked) {
                    CreateShortcut(Path.Combine(startDir, AppName + ".lnk"), exeOut, "", dest);
                    CreateShortcut(Path.Combine(startDir, "Uninstall " + AppName + ".lnk"), "cmd.exe", "/c \"" + uninstallBat + "\"", dest);
                }

                using (RegistryKey rk = Registry.CurrentUser.CreateSubKey(RegKeyPath)) {
                    rk.SetValue("DisplayName", AppName, RegistryValueKind.String);
                    rk.SetValue("DisplayVersion", "1.0.0", RegistryValueKind.String);
                    rk.SetValue("Publisher", "Fire-Hub", RegistryValueKind.String);
                    rk.SetValue("InstallLocation", dest, RegistryValueKind.String);
                    rk.SetValue("DisplayIcon", exeOut, RegistryValueKind.String);
                    rk.SetValue("UninstallString", "cmd.exe /c \"" + uninstallBat + "\"", RegistryValueKind.String);
                    rk.SetValue("NoModify", 1, RegistryValueKind.DWord);
                    rk.SetValue("NoRepair", 1, RegistryValueKind.DWord);
                }

                statusLbl.Text = "Installation complete!";
                if (launchChk.Checked) {
                    ProcessStartInfo psi = new ProcessStartInfo(exeOut);
                    psi.WorkingDirectory = dest;
                    Process.Start(psi);
                }
                MessageBox.Show(AppName + " was installed successfully to:\n" + dest, "Setup Complete", MessageBoxButtons.OK, MessageBoxIcon.Information);
                Close();
            } catch (Exception ex) {
                installBtn.Enabled = true;
                statusLbl.Text = "Installation failed.";
                MessageBox.Show(ex.Message, "Install Error", MessageBoxButtons.OK, MessageBoxIcon.Error);
            }
        }
    }

    internal static class Program {
        [DllImport("user32.dll")]
        private static extern bool SetProcessDPIAware();

        [STAThread]
        static void Main() {
            try { SetProcessDPIAware(); } catch { }
            Application.EnableVisualStyles();
            Application.SetCompatibleTextRenderingDefault(false);
            Application.Run(new SetupForm());
        }
    }
}
"""


def _marker_build_sig() -> str:
    return hashlib.sha256((HOST_MARKER_CS + HOST_MARKER_INSTALLER_CS).encode("utf-8")).hexdigest()[:16]


def _render_installer_zip() -> bytes:
    bat_script = (
        "@echo off\r\n"
        "setlocal\r\n"
        "title Fire-Hub Desktop Marker Setup (No Python Required)\r\n"
        "if not exist \"%~dp0host_marker.cs\" (\r\n"
        "    echo Please right-click FireHub-Marker-Setup.zip and click 'Extract All...' first!\r\n"
        "    pause\r\n"
        "    exit /b 1\r\n"
        ")\r\n"
        "set \"CSC=\"\r\n"
        "if exist \"%WINDIR%\\Microsoft.NET\\Framework64\\v4.0.30319\\csc.exe\" set \"CSC=%WINDIR%\\Microsoft.NET\\Framework64\\v4.0.30319\\csc.exe\"\r\n"
        "if not defined CSC if exist \"%WINDIR%\\Microsoft.NET\\Framework\\v4.0.30319\\csc.exe\" set \"CSC=%WINDIR%\\Microsoft.NET\\Framework\\v4.0.30319\\csc.exe\"\r\n"
        "if not defined CSC (\r\n"
        "    echo ERROR: Windows .NET Framework 4 compiler ^(csc.exe^) was not found.\r\n"
        "    pause\r\n"
        "    exit /b 1\r\n"
        ")\r\n"
        "echo Building standalone Fire-Hub Desktop Marker Setup...\r\n"
        "set \"WORKDIR=%TEMP%\\FireHubMarkerBuild\"\r\n"
        "if not exist \"%WORKDIR%\" mkdir \"%WORKDIR%\"\r\n"
        "\"%CSC%\" /nologo /optimize+ /target:winexe /out:\"%WORKDIR%\\host_marker.exe\" /r:System.dll /r:System.Drawing.dll /r:System.Windows.Forms.dll \"%~dp0host_marker.cs\"\r\n"
        "if errorlevel 1 ( echo Failed to build host_marker.exe & pause & exit /b 1 )\r\n"
        "\"%CSC%\" /nologo /optimize+ /target:winexe /out:\"%WORKDIR%\\FireHub-Marker-Setup.exe\" /resource:\"%WORKDIR%\\host_marker.exe\",host_marker.exe /r:System.dll /r:System.Drawing.dll /r:System.Windows.Forms.dll \"%~dp0setup.cs\"\r\n"
        "if errorlevel 1 ( echo Failed to build FireHub-Marker-Setup.exe & pause & exit /b 1 )\r\n"
        "start \"\" \"%WORKDIR%\\FireHub-Marker-Setup.exe\"\r\n"
        "exit /b 0\r\n"
    )
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        zf.writestr("FireHub-Marker-Setup.bat", bat_script.encode("ascii"))
        zf.writestr("host_marker.cs", HOST_MARKER_CS.encode("utf-8-sig"))
        zf.writestr("setup.cs", HOST_MARKER_INSTALLER_CS.encode("utf-8-sig"))
    return buf.getvalue()


def _find_csc_exe() -> tuple[str | None, bool]:
    if os.name == "nt":
        win_dir = os.environ.get("WINDIR", r"C:\Windows")
        for rel in (
            r"Microsoft.NET\Framework64\v4.0.30319\csc.exe",
            r"Microsoft.NET\Framework\v4.0.30319\csc.exe",
        ):
            cand = Path(win_dir) / rel
            if cand.is_file():
                return str(cand), False
        csc = shutil.which("csc")
        return (csc, False) if csc else (None, False)
    mcs = shutil.which("mcs")
    return (mcs, True) if mcs else (None, True)


def _build_is_current() -> bool:
    sig_file = BASE_DIR / ".marker_build_sig"
    try:
        return sig_file.is_file() and sig_file.read_text(encoding="utf-8").strip() == _marker_build_sig()
    except Exception:
        return False


def _save_build_sig():
    try:
        (BASE_DIR / ".marker_build_sig").write_text(_marker_build_sig(), encoding="utf-8")
    except Exception:
        pass


def _find_existing_marker_exe() -> Path | None:
    if MARKER_EXE_PATH.is_file() and MARKER_EXE_PATH.stat().st_size > 0:
        if os.name != "nt" or _build_is_current():
            return MARKER_EXE_PATH
    return None


def _find_existing_installer_exe() -> Path | None:
    if MARKER_INSTALLER_EXE_PATH.is_file() and MARKER_INSTALLER_EXE_PATH.stat().st_size > 0:
        if os.name != "nt" or _build_is_current():
            return MARKER_INSTALLER_EXE_PATH
    return None


def _build_marker_exe() -> Path | None:
    existing = _find_existing_marker_exe()
    if existing:
        return existing
    csc, is_mono = _find_csc_exe()
    if not csc:
        return None
    build_dir = BASE_DIR / "_marker_build"
    build_dir.mkdir(parents=True, exist_ok=True)
    cs_path = build_dir / "host_marker.cs"
    try:
        cs_path.write_text(HOST_MARKER_CS, encoding="utf-8-sig")
        create_no_win = getattr(subprocess, "CREATE_NO_WINDOW", 0) if os.name == "nt" else 0
        cmd = (
            [csc, "-nologo", "-optimize+", "-target:winexe", f"-out:{MARKER_EXE_PATH}", "-r:System.dll", "-r:System.Drawing.dll", "-r:System.Windows.Forms.dll", str(cs_path)]
            if is_mono
            else [csc, "/nologo", "/optimize+", "/target:winexe", f"/out:{MARKER_EXE_PATH}", "/r:System.dll", "/r:System.Drawing.dll", "/r:System.Windows.Forms.dll", str(cs_path)]
        )
        proc = subprocess.run(cmd, cwd=str(BASE_DIR), stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=create_no_win, timeout=60)
        if proc.returncode == 0 and MARKER_EXE_PATH.is_file() and MARKER_EXE_PATH.stat().st_size > 0:
            _save_build_sig()
            return MARKER_EXE_PATH
    except Exception:
        pass
    finally:
        shutil.rmtree(build_dir, ignore_errors=True)
    return None


def _build_marker_installer_exe() -> Path | None:
    existing = _find_existing_installer_exe()
    if existing:
        return existing
    csc, is_mono = _find_csc_exe()
    if not csc:
        return None
    marker_exe = _build_marker_exe()
    if not marker_exe:
        return None
    build_dir = BASE_DIR / "_installer_build"
    build_dir.mkdir(parents=True, exist_ok=True)
    cs_path = build_dir / "setup.cs"
    try:
        cs_path.write_text(HOST_MARKER_INSTALLER_CS, encoding="utf-8-sig")
        create_no_win = getattr(subprocess, "CREATE_NO_WINDOW", 0) if os.name == "nt" else 0
        cmd = (
            [csc, "-nologo", "-optimize+", "-target:winexe", f"-out:{MARKER_INSTALLER_EXE_PATH}", f"-resource:{marker_exe},host_marker.exe", "-r:System.dll", "-r:System.Drawing.dll", "-r:System.Windows.Forms.dll", str(cs_path)]
            if is_mono
            else [csc, "/nologo", "/optimize+", "/target:winexe", f"/out:{MARKER_INSTALLER_EXE_PATH}", f"/resource:{marker_exe},host_marker.exe", "/r:System.dll", "/r:System.Drawing.dll", "/r:System.Windows.Forms.dll", str(cs_path)]
        )
        proc = subprocess.run(cmd, cwd=str(BASE_DIR), stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=create_no_win, timeout=60)
        if proc.returncode == 0 and MARKER_INSTALLER_EXE_PATH.is_file() and MARKER_INSTALLER_EXE_PATH.stat().st_size > 0:
            _save_build_sig()
            return MARKER_INSTALLER_EXE_PATH
    except Exception:
        pass
    finally:
        shutil.rmtree(build_dir, ignore_errors=True)
    return None


@app.api_route("/api/host-marker.exe", methods=["GET", "HEAD"])
async def download_host_marker_exe(request: Request):
    require_request_user(request)
    exe_path = _find_existing_marker_exe()
    if not exe_path and request.method == "GET":
        exe_path = await asyncio.to_thread(_build_marker_exe)
    if not exe_path:
        raise HTTPException(status_code=404, detail="host_marker.exe not available on this server.")
    return FileResponse(
        exe_path,
        media_type="application/vnd.microsoft.portable-executable",
        filename="host_marker.exe",
        headers={"X-Content-Type-Options": "nosniff", "Cache-Control": "no-store"},
    )


@app.get("/api/marker-installer")
async def download_marker_installer(request: Request):
    require_request_user(request)
    try:
        zip_bytes = await asyncio.to_thread(_render_installer_zip)
    except Exception as exc:
        raise HTTPException(status_code=500, detail=f"Marker ZIP error: {type(exc).__name__}: {exc}")
    return Response(
        content=zip_bytes,
        media_type="application/zip",
        headers={
            "Content-Disposition": 'attachment; filename="FireHub-Marker-Setup.zip"',
            "Cache-Control": "no-store",
            "X-Content-Type-Options": "nosniff",
        },
    )


@app.api_route("/api/marker-installer.exe", methods=["GET", "HEAD"])
async def download_marker_installer_exe(request: Request):
    require_request_user(request)
    exe_path = _find_existing_installer_exe()
    if not exe_path:
        exe_path = await asyncio.to_thread(_build_marker_installer_exe)
    if not exe_path:
        raise HTTPException(status_code=404, detail="FireHub-Marker-Setup.exe not available on this server.")
    return FileResponse(
        exe_path,
        media_type="application/vnd.microsoft.portable-executable",
        filename="FireHub-Marker-Setup.exe",
        headers={"X-Content-Type-Options": "nosniff", "Cache-Control": "no-store"},
    )


@app.post("/api/launch-marker-installer")
async def launch_marker_installer(request: Request):
    require_request_user(request)
    require_main_host(request)
    if os.name != "nt":
        raise HTTPException(status_code=400, detail="Windows installer is only supported on Windows.")
    flags = getattr(subprocess, "DETACHED_PROCESS", 0) | getattr(subprocess, "CREATE_NEW_PROCESS_GROUP", 0)
    exe_path = _find_existing_installer_exe() or await asyncio.to_thread(_build_marker_installer_exe)
    if not exe_path:
        raise HTTPException(status_code=500, detail="Could not compile FireHub-Marker-Setup.exe (missing .NET csc.exe).")
    subprocess.Popen([str(exe_path)], cwd=str(BASE_DIR), creationflags=flags, close_fds=True)
    return {
        "launched": True,
        "mode": "exe",
        "filename": "FireHub-Marker-Setup.exe",
        "download_url": "/api/marker-installer.exe",
    }


@app.post("/api/launch-desktop-marker")
async def launch_desktop_marker(request: Request):
    require_request_user(request)
    require_main_host(request)
    if os.name != "nt":
        raise HTTPException(status_code=400, detail="Desktop marker launcher is for Windows.")
    flags = getattr(subprocess, "DETACHED_PROCESS", 0) | getattr(subprocess, "CREATE_NEW_PROCESS_GROUP", 0)
    exe_path = _find_existing_marker_exe() or await asyncio.to_thread(_build_marker_exe)
    if not exe_path:
        raise HTTPException(status_code=500, detail="Could not compile host_marker.exe.")
    subprocess.Popen([str(exe_path)], cwd=str(BASE_DIR), creationflags=flags, close_fds=True)
    return {"launched": True, "mode": "exe"}


@app.get("/api/owner-status")
async def owner_status(request: Request):
    return {"is_main_host": is_main_host_request(request)}


@app.get("/api/pmi")
async def get_user_pmi(request: Request):
    user = require_request_user(request)
    pmi = await asyncio.to_thread(_db_get_or_create_pmi, user["email"], user["name"], False)
    return {"pmi_code": pmi, "link": f"/room/{pmi}"}


@app.post("/api/pmi/regenerate")
async def regenerate_user_pmi(request: Request):
    user = require_request_user(request)
    pmi = await asyncio.to_thread(_db_get_or_create_pmi, user["email"], user["name"], True)
    return {"pmi_code": pmi, "link": f"/room/{pmi}"}


@app.get("/api/avatars/{room_id}/{client_id}")
async def get_user_avatar(room_id: str, client_id: str, request: Request):
    validate_safe_id(room_id, "room ID")
    validate_safe_id(client_id, "client ID")
    meta = room_meta.get(room_id)
    entry = meta.get("avatars", {}).get(client_id) if meta else None
    if not entry:
        raise HTTPException(status_code=404, detail="Avatar not found")
    raw_bytes, mime, ver = entry
    etag = f'"{ver}"'
    if request.headers.get("if-none-match") == etag:
        return Response(status_code=304, headers={"ETag": etag, "Cache-Control": "public, max-age=86400"})
    return Response(
        content=raw_bytes,
        media_type=mime,
        headers={"ETag": etag, "Cache-Control": "public, max-age=86400"},
    )


@app.post("/api/meetings")
async def create_meeting(payload: MeetingCreate, request: Request):
    user = require_request_user(request)
    check_rate_limit(f"create:{get_client_ip(request)}", 120, 60.0)
    check_rate_limit(f"create_user:{user['email']}", 20, 60.0)
    use_pmi = bool(payload.use_pmi)
    if use_pmi:
        meeting_id = await asyncio.to_thread(_db_get_or_create_pmi, user["email"], user["name"], False)
        existing_row = await get_meeting_row(meeting_id)
        host_key = (existing_row.get("host_key") if existing_row else None) or secrets.token_urlsafe(16)
    else:
        meeting_id = generate_meeting_code()
        host_key = secrets.token_urlsafe(16)
    created_at = datetime.now(timezone.utc).isoformat()
    title = (payload.title or "Meeting").strip()[:120] or "Meeting"
    host_name = (payload.host_name or user["name"] or "Host").strip()[:60] or "Host"
    scheduled_at = payload.scheduled_at[:64] if isinstance(payload.scheduled_at, str) and payload.scheduled_at else None
    duration_minutes = max(0, min(1440, int(payload.duration_minutes or 0)))
    chat_view_mode = "discord" if payload.chat_view_mode == "discord" else "standard"
    entry_bell_enabled = bool(payload.entry_bell_enabled)
    entry_bell_ringtone = payload.entry_bell_ringtone if payload.entry_bell_ringtone in VALID_BELL_RINGTONES else "classic"
    num_rooms = max(1, min(MAX_SUB_ROOMS, int(payload.num_rooms or 1)))
    allow_voice_changer = bool(payload.allow_voice_changer)
    session_format = payload.session_format if payload.session_format in VALID_SESSION_FORMATS else "regular"
    max_participants = max(10, min(MAX_USERS_PER_ROOM, int(payload.max_participants or 100)))
    recurrence = payload.recurrence if payload.recurrence in VALID_RECURRENCES else "none"
    require_registration = bool(payload.require_registration)

    await asyncio.to_thread(
        _db_insert_or_update_meeting,
        (
            meeting_id, title, host_name, scheduled_at, created_at, host_key,
            int(payload.require_screen_approval), int(payload.record_meeting),
            int(payload.require_join_approval), duration_minutes, chat_view_mode, user["email"],
            int(entry_bell_enabled), entry_bell_ringtone, num_rooms, int(allow_voice_changer),
            session_format, max_participants, recurrence, int(require_registration), int(use_pmi),
        ),
        use_pmi,
    )
    saved_row = await get_meeting_row(meeting_id)
    out = _serialize_meeting_row(saved_row) if saved_row else {
        "id": meeting_id, "title": title, "host_name": host_name, "scheduled_at": scheduled_at, "created_at": created_at,
        "require_screen_approval": payload.require_screen_approval, "record_meeting": payload.record_meeting,
        "require_join_approval": payload.require_join_approval, "duration_minutes": duration_minutes,
        "chat_view_mode": chat_view_mode, "entry_bell_enabled": entry_bell_enabled,
        "entry_bell_ringtone": entry_bell_ringtone, "num_rooms": num_rooms,
        "allow_voice_changer": allow_voice_changer, "session_format": session_format,
        "max_participants": max_participants, "recurrence": recurrence,
        "require_registration": require_registration, "is_pmi": use_pmi,
    }
    out["host_key"] = host_key
    out["link"] = f"/room/{meeting_id}"
    return out


@app.get("/api/meetings")
async def list_meetings(request: Request, include_deleted: int = 0):
    user = require_request_user(request)
    active_items, deleted_items = await asyncio.to_thread(
        _db_list_meetings,
        user["email"],
        is_main_host_request(request),
    )
    if include_deleted:
        return {"meetings": active_items, "deleted": deleted_items}
    return active_items


@app.get("/api/meetings/{meeting_id}")
async def get_meeting(meeting_id: str, request: Request):
    validate_safe_id(meeting_id, "meeting ID")
    user = get_request_user(request)
    row = await get_meeting_row(meeting_id)
    if not row:
        return {
            "id": meeting_id, "title": f"Room {meeting_id}", "host_name": None, "scheduled_at": None,
            "require_screen_approval": True, "record_meeting": False, "require_join_approval": False,
            "duration_minutes": 0, "chat_view_mode": "standard",
            "entry_bell_enabled": True, "entry_bell_ringtone": "classic", "num_rooms": 1,
            "allow_voice_changer": True, "session_format": "regular", "max_participants": 100,
            "recurrence": "none", "require_registration": False, "is_pmi": False,
            "is_registered": True, "is_host_owner": False, "registration_count": 0,
            "link_type": "instant", "is_deleted": False, "is_expired": False, "can_recover": False,
            "expires_at": None, "recover_until": None, "status_label": "Instant (Expires on end)", "expiration_reason": "",
        }
    out = _serialize_meeting_row(row)
    req_reg = out["require_registration"]
    is_owner = bool(user and row.get("host_email") and user["email"] == row["host_email"]) or is_main_host_request(request)
    is_reg = True
    if req_reg and not is_owner:
        is_reg = bool(user and await asyncio.to_thread(_db_is_registered, meeting_id, user["email"]))
    reg_cnt = await asyncio.to_thread(_db_registration_count, meeting_id) if req_reg else 0
    out["is_registered"] = is_reg
    out["is_host_owner"] = is_owner
    out["registration_count"] = reg_cnt
    return out


@app.post("/api/meetings/{meeting_id}/register")
async def register_for_meeting(meeting_id: str, payload: RegistrationCreate, request: Request):
    validate_safe_id(meeting_id, "meeting ID")
    user = require_request_user(request)
    name = (payload.name or user["name"] or "Guest").strip()[:60] or "Guest"
    note = (payload.note or "").strip()[:120]
    return await asyncio.to_thread(_db_upsert_registration, meeting_id, user["email"], name, note)


@app.get("/api/meetings/{meeting_id}/registrations")
async def list_meeting_registrations(meeting_id: str, request: Request):
    validate_safe_id(meeting_id, "meeting ID")
    user = require_request_user(request)
    row = await get_meeting_row(meeting_id)
    hk = request.headers.get("x-host-key", "")
    expected_hk = (row.get("host_key") if row else None) or room_meta.get(meeting_id, {}).get("host_secret")
    is_owner = bool(row and row.get("host_email") == user["email"])
    if not (is_main_host_request(request) or is_owner or (expected_hk and hk and secrets.compare_digest(hk, expected_hk))):
        raise HTTPException(status_code=403, detail="Only the meeting host can view registrations.")
    return await asyncio.to_thread(_db_list_registrations, meeting_id)


@app.get("/api/meetings/{meeting_id}/ics")
async def download_meeting_ics(meeting_id: str, request: Request):
    validate_safe_id(meeting_id, "meeting ID")
    row = await get_meeting_row(meeting_id)
    title = (row["title"] if row else f"Fire-Hub Meeting {meeting_id}").replace("\n", " ").replace("\r", " ")
    dur_mins = max(30, int(row["duration_minutes"] or 60)) if row else 60
    recurrence = (row.get("recurrence") if row else "none") or "none"
    next_iso = get_next_occurrence(row.get("scheduled_at"), recurrence, dur_mins) if row else None
    start_dt = datetime.now(timezone.utc)
    if next_iso:
        try:
            start_dt = datetime.fromisoformat(next_iso.replace("Z", "+00:00")).astimezone(timezone.utc)
        except Exception:
            pass
    end_dt = start_dt + timedelta(minutes=dur_mins)
    fmt = "%Y%m%dT%H%M%SZ"
    rrule = {"daily": "RRULE:FREQ=DAILY\r\n", "weekly": "RRULE:FREQ=WEEKLY\r\n", "monthly": "RRULE:FREQ=MONTHLY\r\n"}.get(recurrence, "")
    join_url = f"{_oauth_base_url(request)}/room/{meeting_id}"
    ics = (
        "BEGIN:VCALENDAR\r\n"
        "VERSION:2.0\r\n"
        "PRODID:-//Fire-Hub//Video Conferencing//EN\r\n"
        "BEGIN:VEVENT\r\n"
        f"UID:{meeting_id}@fire-hub\r\n"
        f"DTSTAMP:{datetime.now(timezone.utc).strftime(fmt)}\r\n"
        f"DTSTART:{start_dt.strftime(fmt)}\r\n"
        f"DTEND:{end_dt.strftime(fmt)}\r\n"
        f"{rrule}"
        f"SUMMARY:{title}\r\n"
        f"DESCRIPTION:Join Fire-Hub Meeting: {join_url}\r\n"
        f"LOCATION:{join_url}\r\n"
        "END:VEVENT\r\n"
        "END:VCALENDAR\r\n"
    )
    return Response(
        content=ics,
        media_type="text/calendar; charset=utf-8",
        headers={"Content-Disposition": f'attachment; filename="{meeting_id}.ics"'},
    )


@app.post("/api/meetings/{meeting_id}/recover")
async def recover_meeting(meeting_id: str, request: Request):
    validate_safe_id(meeting_id, "meeting ID")
    user = require_request_user(request)
    row = await get_meeting_row(meeting_id)
    if not row:
        raise HTTPException(status_code=404, detail="Meeting not found")
    if row.get("host_email") != user["email"] and not is_main_host_request(request):
        raise HTTPException(status_code=403, detail="Only the meeting host can recover this meeting.")
    ok, msg = await asyncio.to_thread(_db_recover_meeting, meeting_id)
    if not ok:
        raise HTTPException(status_code=410, detail=msg)
    return {"recovered": True, "message": msg}


@app.delete("/api/meetings/{meeting_id}")
async def delete_meeting(meeting_id: str, request: Request, permanent: int = 0):
    validate_safe_id(meeting_id, "meeting ID")
    user = require_request_user(request)
    row = await get_meeting_row(meeting_id)
    if not row:
        raise HTTPException(status_code=404, detail="Meeting not found")
    if row.get("host_email") != user["email"] and not is_main_host_request(request):
        raise HTTPException(status_code=403, detail="Only the meeting host can delete this meeting.")
    if permanent:
        deleted = await asyncio.to_thread(_db_delete_meeting, meeting_id)
        if deleted == 0:
            raise HTTPException(status_code=404, detail="Meeting not found")
        return {"deleted": True, "permanent": True}
    soft_del = await asyncio.to_thread(_db_soft_delete_meeting, meeting_id)
    if soft_del == 0 and not row.get("deleted_at"):
        raise HTTPException(status_code=404, detail="Meeting not found")
    return {"deleted": True, "permanent": False, "recoverable_days": DELETED_RECOVERY_DAYS}


@app.post("/api/events")
async def create_event(payload: EventCreate, request: Request):
    user = require_request_user(request)
    check_rate_limit(f"create_ev:{get_client_ip(request)}", 90, 60.0)
    check_rate_limit(f"create_ev_user:{user['email']}", 15, 60.0)
    event_id = "evt-" + secrets.token_hex(5)
    title = (payload.title or "Virtual Event").strip()[:120] or "Virtual Event"
    desc = (payload.description or "").strip()[:500]
    host_name = (payload.host_name or user["name"] or "Host").strip()[:60] or "Host"
    starts_at = payload.starts_at[:64] if isinstance(payload.starts_at, str) and payload.starts_at else None
    sessions = [s.model_dump() for s in (payload.sessions or [])]
    if not sessions:
        sessions = [{"title": "Main Keynote Stage", "speaker": host_name, "session_format": "webinar", "starts_at": starts_at}]
    return await asyncio.to_thread(_db_create_event, event_id, title, desc, host_name, user["email"], starts_at, sessions)


@app.get("/api/events")
async def list_events(request: Request):
    user = require_request_user(request)
    return await asyncio.to_thread(_db_list_events, user["email"], is_main_host_request(request))


@app.get("/api/events/{event_id}")
async def get_event(event_id: str, request: Request):
    validate_safe_id(event_id, "event ID")
    user = get_request_user(request)
    ev = await asyncio.to_thread(_db_get_event, event_id)
    if not ev:
        raise HTTPException(status_code=404, detail="Event not found")
    ev["is_owner"] = bool(user and ev.get("host_email") == user["email"]) or is_main_host_request(request)
    return ev


@app.post("/api/events/{event_id}/sessions")
async def add_event_session(event_id: str, payload: EventSessionIn, request: Request):
    validate_safe_id(event_id, "event ID")
    user = require_request_user(request)
    ev = await asyncio.to_thread(_db_get_event, event_id)
    if not ev:
        raise HTTPException(status_code=404, detail="Event not found")
    if ev.get("host_email") != user["email"] and not is_main_host_request(request):
        raise HTTPException(status_code=403, detail="Only the event host can add sessions.")
    title = (payload.title or "Session").strip()[:120] or "Session"
    speaker = (payload.speaker or user["name"] or "Host").strip()[:60] or "Host"
    return await asyncio.to_thread(_db_add_event_session, event_id, user["email"], title, speaker, payload.session_format, payload.starts_at or ev.get("starts_at"))


@app.delete("/api/events/{event_id}")
async def delete_event(event_id: str, request: Request):
    validate_safe_id(event_id, "event ID")
    user = require_request_user(request)
    ev = await asyncio.to_thread(_db_get_event, event_id)
    if not ev:
        raise HTTPException(status_code=404, detail="Event not found")
    if ev.get("host_email") != user["email"] and not is_main_host_request(request):
        raise HTTPException(status_code=403, detail="Only the event host can delete this event.")
    await asyncio.to_thread(_db_delete_event, event_id)
    return {"deleted": True}


@app.post("/api/chat-files/{room_id}")
async def upload_chat_file(room_id: str, request: Request):
    validate_safe_id(room_id, "room ID")
    sender_id = request.headers.get("x-client-id", "")
    upload_token = request.headers.get("x-upload-token", "")
    meta = room_meta.get(room_id)
    expected_ut = meta.get("upload_tokens", {}).get(sender_id) if meta else None
    if not meta or sender_id not in rooms.get(room_id, {}) or not expected_ut or not secrets.compare_digest(upload_token, expected_ut):
        raise HTTPException(status_code=403, detail="Invalid upload credentials.")
    check_rate_limit(f"upload:{room_id}:{sender_id}", 30, 60.0)
    check_rate_limit(f"upload_ip:{get_client_ip(request)}", 300, 60.0)
    if len(meta.get("chat_files", {})) >= MAX_CHAT_FILES_PER_ROOM:
        raise HTTPException(status_code=429, detail="Room file limit reached.")
    cl_hdr = request.headers.get("content-length")
    if cl_hdr and cl_hdr.isdigit() and int(cl_hdr) > MAX_CHAT_FILE_BYTES:
        raise HTTPException(status_code=413, detail="File exceeds 25 MB limit.")
    data = await request.body()
    if not data:
        raise HTTPException(status_code=400, detail="Empty file.")
    if len(data) > MAX_CHAT_FILE_BYTES:
        raise HTTPException(status_code=413, detail="File exceeds 25 MB limit.")
    if meta.get("chat_bytes", 0) + len(data) > MAX_CHAT_ROOM_BYTES:
        raise HTTPException(status_code=413, detail="Room attachment storage quota exceeded.")
    raw_name = unquote(request.headers.get("x-file-name", "attachment"))
    orig_name = (Path(raw_name).name.replace('"', "").strip() or "attachment")[:120]
    if Path(orig_name).suffix.lower() in BLOCKED_EXTS:
        raise HTTPException(status_code=400, detail="This file type is blocked for security reasons.")
    req_mime = (request.headers.get("x-file-type") or "").split(";")[0].strip().lower()
    guessed_mime = (mimetypes.guess_type(orig_name)[0] or "").lower()
    mime_type = req_mime if (req_mime and req_mime != "application/octet-stream") else (guessed_mime or "application/octet-stream")
    if "svg" in mime_type or "html" in mime_type:
        mime_type = "application/octet-stream"

    safe_room = "".join(c for c in room_id if c.isalnum() or c in "-_") or "room"
    safe_disk = "".join(c for c in orig_name if c.isalnum() or c in "._-") or "file"
    file_id = secrets.token_hex(8)
    file_token = secrets.token_urlsafe(12)
    file_path = CHAT_UPLOADS_DIR / f"{safe_room}_{file_id}_{safe_disk}"
    await asyncio.to_thread(file_path.write_bytes, data)

    meta["chat_bytes"] = meta.get("chat_bytes", 0) + len(data)
    meta.setdefault("chat_files", {})[file_id] = {
        "path": str(file_path),
        "filename": orig_name,
        "mime_type": mime_type,
        "size": len(data),
        "token": file_token,
    }
    return {
        "file_id": file_id,
        "filename": orig_name,
        "mime_type": mime_type,
        "size": len(data),
        "token": file_token,
        "url": f"/api/chat-files/{room_id}/{file_id}?token={file_token}",
    }


@app.get("/api/chat-files/{room_id}/{file_id}")
async def get_chat_file(room_id: str, file_id: str, token: str = "", download: int = 0):
    validate_safe_id(room_id, "room ID")
    validate_safe_id(file_id, "file ID")
    meta = room_meta.get(room_id)
    finfo = meta.get("chat_files", {}).get(file_id) if meta else None
    if not finfo or not token or not secrets.compare_digest(token, finfo["token"]):
        raise HTTPException(status_code=403, detail="Invalid or expired attachment link.")
    file_path = Path(finfo["path"])
    if not file_path.exists():
        raise HTTPException(status_code=404, detail="Attachment not found.")
    mime = finfo["mime_type"]
    safe_hdr = finfo["filename"].replace('"', "'")
    if not download and mime in SAFE_INLINE_MIME:
        return FileResponse(
            file_path,
            media_type=mime,
            headers={"Content-Disposition": f'inline; filename="{safe_hdr}"', "X-Content-Type-Options": "nosniff"},
        )
    return FileResponse(
        file_path,
        media_type=mime if mime in SAFE_INLINE_MIME else "application/octet-stream",
        filename=finfo["filename"],
        headers={"X-Content-Type-Options": "nosniff"},
    )


def _convert_webm_to_mp4(src_webm: Path, dst_mp4: Path) -> bool:
    ffmpeg_exe = shutil.which("ffmpeg")
    if not ffmpeg_exe:
        try:
            import imageio_ffmpeg
            ffmpeg_exe = imageio_ffmpeg.get_ffmpeg_exe()
        except Exception:
            ffmpeg_exe = None
    if not ffmpeg_exe:
        return False
    try:
        proc = subprocess.run(
            [
                ffmpeg_exe, "-y", "-i", str(src_webm),
                "-c:v", "libx264", "-preset", "veryfast", "-crf", "22", "-pix_fmt", "yuv420p",
                "-c:a", "aac", "-b:a", "128k", "-movflags", "+faststart",
                str(dst_mp4),
            ],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=180,
        )
        return proc.returncode == 0 and dst_mp4.exists() and dst_mp4.stat().st_size > 0
    except Exception:
        return False


def _sign_recording_token(filename: str) -> str:
    exp = int(time.time()) + 3600
    msg = f"{filename}|{exp}".encode("utf-8")
    sig = hmac.new(SESSION_SECRET, msg, hashlib.sha256).hexdigest()[:24]
    return f"{exp}.{sig}"


def _verify_recording_token(filename: str, token: str) -> bool:
    if not token or "." not in token:
        return False
    try:
        exp_str, sig = token.split(".", 1)
        if int(exp_str) < int(time.time()):
            return False
        msg = f"{filename}|{exp_str}".encode("utf-8")
        expected = hmac.new(SESSION_SECRET, msg, hashlib.sha256).hexdigest()[:24]
        return hmac.compare_digest(sig, expected)
    except Exception:
        return False


@app.post("/api/recordings/{room_id}")
async def save_recording(room_id: str, request: Request):
    validate_safe_id(room_id, "room ID")
    check_rate_limit(f"rec:{get_client_ip(request)}", 20, 60.0)
    req_host_key = request.headers.get("x-host-key", "")
    row = await get_meeting_row(room_id)
    expected_secret = (row.get("host_key") if row else None) or room_meta.get(room_id, {}).get("host_secret")
    if not (expected_secret and req_host_key and secrets.compare_digest(req_host_key, expected_secret)):
        raise HTTPException(status_code=403, detail="Strictly only the meeting host can save recordings.")
    cl_hdr = request.headers.get("content-length")
    if cl_hdr and cl_hdr.isdigit() and int(cl_hdr) > MAX_RECORDING_BYTES:
        raise HTTPException(status_code=413, detail="Recording exceeds 250 MB limit.")
    data = await request.body()
    if not data:
        raise HTTPException(status_code=400, detail="Empty recording")
    if len(data) > MAX_RECORDING_BYTES:
        raise HTTPException(status_code=413, detail="Recording exceeds 250 MB limit.")
    safe_room = "".join(c for c in room_id if c.isalnum() or c in "-_") or "meeting"
    ts = datetime.now().strftime("%Y-%m-%d_%H-%M-%S")
    req_ext = (request.headers.get("x-rec-ext") or "").strip().lower()
    ct = (request.headers.get("content-type") or "").lower()
    is_mp4 = req_ext == "mp4" or "mp4" in ct

    if is_mp4:
        filename = f"meeting-{safe_room}-{ts}.mp4"
        file_path = RECORDINGS_DIR / filename
        await asyncio.to_thread(file_path.write_bytes, data)
        dl = _sign_recording_token(filename)
        return {"saved": True, "filename": filename, "path": str(file_path), "url": f"/recordings/{filename}", "download_url": f"/recordings/{filename}?dl={dl}"}

    tmp_webm = RECORDINGS_DIR / f"meeting-{safe_room}-{ts}.webm"
    await asyncio.to_thread(tmp_webm.write_bytes, data)
    mp4_name = f"meeting-{safe_room}-{ts}.mp4"
    mp4_path = RECORDINGS_DIR / mp4_name
    converted = await asyncio.to_thread(_convert_webm_to_mp4, tmp_webm, mp4_path)
    if converted:
        try:
            tmp_webm.unlink(missing_ok=True)
        except Exception:
            pass
        dl = _sign_recording_token(mp4_name)
        return {"saved": True, "filename": mp4_name, "path": str(mp4_path), "url": f"/recordings/{mp4_name}", "download_url": f"/recordings/{mp4_name}?dl={dl}"}
    dl = _sign_recording_token(tmp_webm.name)
    return {"saved": True, "filename": tmp_webm.name, "path": str(tmp_webm), "url": f"/recordings/{tmp_webm.name}", "download_url": f"/recordings/{tmp_webm.name}?dl={dl}"}


@app.get("/api/recordings")
async def list_recordings(request: Request):
    require_main_host(request)
    def _scan():
        files = sorted(
            [p for p in RECORDINGS_DIR.iterdir() if p.is_file() and p.suffix.lower() in (".mp4", ".webm")],
            key=lambda p: p.stat().st_mtime,
            reverse=True,
        )
        return [{"filename": f.name, "size_mb": round(f.stat().st_size / (1024 * 1024), 2), "url": f"/recordings/{f.name}"} for f in files]
    return await asyncio.to_thread(_scan)


def _parse_range_header(range_header: str, file_size: int) -> tuple[int, int]:
    try:
        unit, range_spec = range_header.strip().split("=", 1)
        if unit.lower() != "bytes":
            raise ValueError
        start_str, end_str = range_spec.split("-", 1)
        if not start_str and not end_str:
            raise ValueError
        start = max(0, file_size - int(end_str)) if not start_str else int(start_str)
        end = (file_size - 1) if (not start_str or not end_str) else int(end_str)
    except ValueError:
        raise HTTPException(status_code=416, detail="Invalid Range header")
    if start < 0 or end >= file_size or start > end:
        raise HTTPException(status_code=416, detail="Requested Range Not Satisfiable")
    return start, end


def _iter_file_range(file_path: Path, start: int, end: int, chunk_size: int = 256 * 1024):
    with open(file_path, "rb") as f:
        f.seek(start)
        remaining = end - start + 1
        while remaining > 0:
            chunk = f.read(min(chunk_size, remaining))
            if not chunk:
                break
            remaining -= len(chunk)
            yield chunk


@app.get("/recordings/{filename}")
async def get_recording_file(filename: str, request: Request, download: int = 0, dl: str = ""):
    safe_name = Path(filename).name
    if not (is_main_host_request(request) or _verify_recording_token(safe_name, dl)):
        raise HTTPException(status_code=403, detail="Only the owner on the main host server can access this.")
    ext = Path(safe_name).suffix.lower()
    if safe_name != filename or ext not in (".mp4", ".webm"):
        raise HTTPException(status_code=404, detail="Recording not found")
    file_path = RECORDINGS_DIR / safe_name
    if not file_path.exists():
        raise HTTPException(status_code=404, detail="Recording not found")
    mime = "video/mp4" if ext == ".mp4" else "video/webm"
    if download:
        return FileResponse(file_path, media_type=mime, filename=safe_name)
    file_size = file_path.stat().st_size
    range_header = request.headers.get("range")
    headers = {"Accept-Ranges": "bytes"}
    if range_header:
        start, end = _parse_range_header(range_header, file_size)
        headers["Content-Range"] = f"bytes {start}-{end}/{file_size}"
        headers["Content-Length"] = str(end - start + 1)
        return StreamingResponse(_iter_file_range(file_path, start, end), status_code=206, headers=headers, media_type=mime)
    headers["Content-Length"] = str(file_size)
    return StreamingResponse(_iter_file_range(file_path, 0, file_size - 1), status_code=200, headers=headers, media_type=mime)
    # --- Non-blocking WebSocket Queue Fan-Out ---


async def _ws_sender_loop(ws: WebSocket, queue: asyncio.Queue):
    try:
        while True:
            text = await queue.get()
            if text is None:
                break
            await asyncio.wait_for(ws.send_text(text), timeout=5.0)
    except Exception:
        pass


def enqueue_ws(conn: dict | None, text: str, critical: bool = True):
    if not conn:
        return
    q: asyncio.Queue = conn["queue"]
    if q.full():
        if not critical:
            return
        try:
            q.get_nowait()
        except asyncio.QueueEmpty:
            pass
    try:
        q.put_nowait(text)
    except asyncio.QueueFull:
        pass


async def close_conn_gracefully(conn: dict | None, close_ws: bool = True):
    if not conn:
        return
    q: asyncio.Queue = conn["queue"]
    try:
        while not q.empty():
            q.get_nowait()
    except Exception:
        pass
    try:
        q.put_nowait(None)
    except Exception:
        pass
    task: asyncio.Task = conn["sender_task"]
    if not task.done():
        task.cancel()
    if close_ws:
        try:
            await conn["ws"].close()
        except Exception:
            pass


def broadcast_room(room_id: str, payload: dict, exclude_id: str | None = None, critical: bool = True, sub_room: int | None = None):
    peers = list(rooms.get(room_id, {}).items())
    if not peers:
        return
    text = json.dumps(payload, separators=(",", ":"))
    for uid, conn in peers:
        if uid == exclude_id:
            continue
        if sub_room is not None and conn.get("sub_room", 0) != sub_room:
            continue
        enqueue_ws(conn, text, critical=critical)


def get_sub_room_counts(room_id: str) -> dict[str, int]:
    counts: dict[str, int] = {}
    for info in rooms.get(room_id, {}).values():
        sr = str(int(info.get("sub_room", 0)))
        counts[sr] = counts.get(sr, 0) + 1
    return counts


def get_all_members_list(room_id: str, cap: int | None = None) -> tuple[list[dict], bool]:
    meta = room_meta.get(room_id, {})
    peers = rooms.get(room_id, {})
    total = len(peers)
    s_fmt = meta.get("session_format", "regular")
    effective_cap = cap if cap is not None else (LARGE_MODE_MEMBER_CAP if (s_fmt in ("large", "webinar") or total > LARGE_MODE_MEMBER_CAP) else None)
    if effective_cap is None or total <= effective_cap:
        return [
            {
                "id": uid,
                "name": info["name"],
                "avatar_v": info["avatar_v"],
                "sub_room": int(info.get("sub_room", 0)),
            }
            for uid, info in peers.items()
        ], False

    host_id = meta.get("host_id")
    panelists = meta.get("panelists", set())
    priority_ids: list[str] = []
    seen: set[str] = set()
    if host_id and host_id in peers:
        priority_ids.append(host_id)
        seen.add(host_id)
    for pid in panelists:
        if pid in peers and pid not in seen:
            priority_ids.append(pid)
            seen.add(pid)

    recent_ids: list[str] = []
    for uid in reversed(list(peers.keys())):
        if uid not in seen:
            recent_ids.append(uid)
            if len(recent_ids) >= effective_cap:
                break
    selected_ids = priority_ids + list(reversed(recent_ids))
    return [
        {
            "id": uid,
            "name": peers[uid]["name"],
            "avatar_v": peers[uid]["avatar_v"],
            "sub_room": int(peers[uid].get("sub_room", 0)),
        }
        for uid in selected_ids
        if uid in peers
    ], True


def get_same_subroom_users(room_id: str, exclude_uid: str, sub_room: int) -> list[dict]:
    meta = room_meta.get(room_id, {})
    peers = rooms.get(room_id, {})
    s_fmt = meta.get("session_format", "regular")
    host_id = meta.get("host_id")
    panelists = meta.get("panelists", set())

    if s_fmt == "webinar":
        out = []
        for eid, info in peers.items():
            if eid != exclude_uid and int(info.get("sub_room", 0)) == sub_room and (eid == host_id or eid in panelists):
                out.append({"id": eid, "name": info["name"], "avatar_v": info["avatar_v"]})
        return out

    same_ids = [eid for eid, info in peers.items() if eid != exclude_uid and int(info.get("sub_room", 0)) == sub_room]
    if len(same_ids) > LARGE_MODE_MEMBER_CAP and s_fmt == "large":
        priority = [eid for eid in same_ids if eid == host_id or eid in panelists]
        pset = set(priority)
        recent = [eid for eid in reversed(same_ids) if eid not in pset][:LARGE_MODE_MEMBER_CAP]
        same_ids = priority + list(reversed(recent))
    return [{"id": eid, "name": peers[eid]["name"], "avatar_v": peers[eid]["avatar_v"]} for eid in same_ids if eid in peers]


def broadcast_all_members(room_id: str):
    members, is_capped = get_all_members_list(room_id)
    broadcast_room(
        room_id,
        {
            "type": "all_members_update",
            "all_members": members,
            "total_members": len(rooms.get(room_id, {})),
            "sub_room_counts": get_sub_room_counts(room_id),
            "members_capped": is_capped,
        },
        critical=False,
    )


async def _flush_batched_member_sync(room_id: str):
    try:
        await asyncio.sleep(BATCH_BROADCAST_INTERVAL_SEC)
        meta = room_meta.get(room_id)
        if not meta:
            return
        meta["batch_task"] = None
        deltas: dict[str, dict] = meta.get("pending_deltas", {})
        if not deltas:
            return
        pending_copy = dict(deltas)
        deltas.clear()

        joins: list[dict] = []
        leaves: list[str] = []
        for uid, entry in pending_copy.items():
            act = entry.get("action")
            if act in ("join", "move") and entry.get("member"):
                joins.append(entry["member"])
            elif act == "leave":
                leaves.append(uid)

        total = len(rooms.get(room_id, {}))
        s_fmt = meta.get("session_format", "regular")
        is_capped = s_fmt in ("large", "webinar") or total > LARGE_MODE_MEMBER_CAP
        payload = {
            "type": "member_batch_update",
            "total_members": total,
            "sub_room_counts": get_sub_room_counts(room_id),
            "members_capped": is_capped,
            "joins": joins[-50:],
            "leaves": leaves[-100:],
        }
        broadcast_room(room_id, payload, critical=False)
    except asyncio.CancelledError:
        pass


def schedule_batched_member_sync(room_id: str):
    meta = room_meta.get(room_id)
    if not meta:
        return
    task = meta.get("batch_task")
    if task and not task.done():
        return
    meta["batch_task"] = asyncio.create_task(_flush_batched_member_sync(room_id))


def emit_member_delta(room_id: str, action: str, uid: str, member: dict | None = None, exclude_id: str | None = None):
    meta = room_meta.get(room_id)
    if not meta:
        return
    peers = rooms.get(room_id, {})
    total = len(peers)
    if total > BATCH_BROADCAST_THRESHOLD or meta.get("batch_task"):
        deltas = meta.setdefault("pending_deltas", {})
        if action == "leave":
            deltas[uid] = {"action": "leave", "id": uid}
        elif member:
            deltas[uid] = {"action": action, "member": member}
        schedule_batched_member_sync(room_id)
        return

    s_fmt = meta.get("session_format", "regular")
    is_capped = s_fmt in ("large", "webinar") or total > LARGE_MODE_MEMBER_CAP
    broadcast_room(
        room_id,
        {
            "type": "member_delta",
            "action": action,
            "id": uid,
            "member": member,
            "total_members": total,
            "sub_room_counts": get_sub_room_counts(room_id),
            "members_capped": is_capped,
        },
        exclude_id=exclude_id,
        critical=False,
    )


def broadcast_waiting_count(room_id: str):
    broadcast_room(
        room_id,
        {"type": "waiting_count_update", "waiting_count": len(waiting_rooms.get(room_id, {}))},
        critical=False,
    )


def cancel_instant_expire(room_id: str):
    t = instant_expire_tasks.pop(room_id, None)
    if t and not t.done():
        t.cancel()


async def _instant_expire_after_grace(room_id: str):
    try:
        await asyncio.sleep(INSTANT_END_GRACE_SEC)
        if not rooms.get(room_id) and not waiting_rooms.get(room_id):
            await asyncio.to_thread(_db_mark_instant_ended, room_id)
    except asyncio.CancelledError:
        pass
    finally:
        instant_expire_tasks.pop(room_id, None)


def schedule_instant_expire_on_empty(room_id: str):
    cancel_instant_expire(room_id)
    instant_expire_tasks[room_id] = asyncio.create_task(_instant_expire_after_grace(room_id))


async def end_meeting_for_all(room_id: str, reason: str):
    cancel_instant_expire(room_id)
    meta = room_meta.get(room_id)
    if meta and meta.get("is_instant"):
        await asyncio.to_thread(_db_mark_instant_ended, room_id)
    end_msg = json.dumps({"type": "meeting_ended", "reason": reason})
    for uid, conn in list(rooms.get(room_id, {}).items()):
        try:
            await asyncio.wait_for(conn["ws"].send_text(end_msg), timeout=1.5)
        except Exception:
            pass
        await close_conn_gracefully(conn, close_ws=True)
    for wid, wconn in list(waiting_rooms.get(room_id, {}).items()):
        try:
            await asyncio.wait_for(wconn["ws"].send_text(end_msg), timeout=1.5)
        except Exception:
            pass
        await close_conn_gracefully(wconn, close_ws=True)
    cleanup_room_resources(room_id)


async def run_meeting_timer(room_id: str):
    try:
        warned_5m = False
        warned_1m = False
        while room_id in room_meta:
            meta = room_meta.get(room_id)
            if not meta or not meta.get("ends_at"):
                return
            remaining = (meta["ends_at"] - datetime.now(timezone.utc)).total_seconds()
            if remaining > 300:
                warned_5m = False
                warned_1m = False
            elif remaining > 60:
                warned_1m = False
            if remaining <= 0:
                await end_meeting_for_all(room_id, "Meeting time limit reached. The meeting has ended.")
                return
            if remaining <= 300 and not warned_5m and meta.get("duration_minutes", 0) > 5:
                warned_5m = True
                broadcast_room(room_id, {"type": "meeting_time_warning", "minutes_left": 5})
            elif remaining <= 60 and not warned_1m:
                warned_1m = True
                broadcast_room(room_id, {"type": "meeting_time_warning", "minutes_left": 1})
            await asyncio.sleep(1)
    except asyncio.CancelledError:
        pass


async def _remove_from_livekit(room_id: str, identity: str, sub_room: int = 0):
    try:
        lk_http = LIVEKIT_URL.replace("wss://", "https://", 1).replace("ws://", "http://", 1)
        lk_room_name = get_lk_room_name(room_id, sub_room)
        async with lk_api.LiveKitAPI(url=lk_http, api_key=LIVEKIT_API_KEY, api_secret=LIVEKIT_API_SECRET) as lkapi:
            await lkapi.room.remove_participant(lk_api.RoomParticipantIdentity(room=lk_room_name, identity=identity))
    except Exception:
        pass


def get_sub_wb(meta: dict, sub_room: int) -> dict:
    sub_wbs = meta.setdefault("sub_whiteboards", {})
    if sub_room not in sub_wbs:
        sub_wbs[sub_room] = {"open": False, "locked": False, "strokes": []}
    return sub_wbs[sub_room]


def get_sub_sharer(meta: dict, sub_room: int) -> tuple[str | None, str | None]:
    sharer = meta.get("sub_sharers", {}).get(sub_room)
    if sharer:
        return sharer[0], sharer[1]
    return None, None


def get_member_webinar_role(meta: dict, uid: str, is_host: bool) -> tuple[str, bool]:
    if is_host or uid == meta.get("host_id"):
        return "host", True
    if meta.get("session_format") == "webinar":
        if uid in meta.get("panelists", set()):
            return "panelist", True
        return "attendee", False
    return "host", True


def build_policy_payload(room_id: str, sub_room: int = 0) -> dict:
    meta = room_meta[room_id]
    sharer_id, sharer_name = get_sub_sharer(meta, sub_room)
    wb = get_sub_wb(meta, sub_room)
    return {
        "type": "room_policy",
        "host_id": meta["host_id"],
        "session_format": meta.get("session_format", "regular"),
        "max_users": meta.get("max_users", 100),
        "panelists": list(meta.get("panelists", set())),
        "num_rooms": meta.get("num_rooms", 1),
        "rooms_allow_switch": meta.get("rooms_allow_switch", False),
        "require_screen_approval": meta["require_screen_approval"],
        "require_join_approval": meta["require_join_approval"],
        "room_locked": meta["room_locked"],
        "allow_voice_changer": meta.get("allow_voice_changer", True),
        "active_sharer": sharer_id,
        "active_sharer_name": sharer_name,
        "is_recording": meta["is_recording"],
        "recording_by": meta["recording_by"],
        "waiting_count": len(waiting_rooms.get(room_id, {})),
        "whiteboard_open": wb["open"],
        "whiteboard_locked": wb["locked"],
        "chat_view_mode": meta.get("chat_view_mode", "standard"),
        "entry_bell_enabled": meta.get("entry_bell_enabled", True),
        "entry_bell_ringtone": meta.get("entry_bell_ringtone", "classic"),
        "duration_minutes": meta.get("duration_minutes", 0),
        "ends_at": meta["ends_at"].isoformat() if meta.get("ends_at") else None,
        "server_now": datetime.now(timezone.utc).isoformat(),
    }


def broadcast_policy_per_subroom(room_id: str, exclude_id: str | None = None):
    peers = list(rooms.get(room_id, {}).items())
    if not peers:
        return
    cache: dict[int, str] = {}
    for uid, conn in peers:
        if uid == exclude_id:
            continue
        sr = int(conn.get("sub_room", 0))
        if sr not in cache:
            cache[sr] = json.dumps(build_policy_payload(room_id, sr), separators=(",", ":"))
        enqueue_ws(conn, cache[sr], critical=True)


async def admit_user_to_room(
    room_id: str,
    uid: str,
    conn: dict,
    is_host: bool,
    broadcast_join: bool = True,
) -> dict | None:
    meta = room_meta[room_id]
    name = conn["name"]
    avatar_v = conn["avatar_v"]
    sub_room = max(0, min(meta.get("num_rooms", 1) - 1, int(conn.get("sub_room", 0))))
    conn["sub_room"] = sub_room

    cancel_instant_expire(room_id)
    if not meta.get("started_recorded"):
        meta["started_recorded"] = True
        await asyncio.to_thread(
            _db_mark_meeting_started,
            room_id,
            meta.get("host_email") or conn.get("email"),
            name,
            meta,
        )

    already_in_room = uid in rooms[room_id]
    if already_in_room and rooms[room_id][uid]["ws"] is not conn["ws"]:
        sub_room = max(0, min(meta.get("num_rooms", 1) - 1, int(rooms[room_id][uid].get("sub_room", sub_room))))
        conn["sub_room"] = sub_room
        await close_conn_gracefully(rooms[room_id][uid], close_ws=True)

    existing_users = get_same_subroom_users(room_id, uid, sub_room)

    rooms[room_id][uid] = conn
    rejoin_token = secrets.token_urlsafe(16)
    upload_token = secrets.token_urlsafe(16)
    meta["rejoin_tokens"][uid] = rejoin_token
    meta["upload_tokens"][uid] = upload_token
    my_role, can_pub = get_member_webinar_role(meta, uid, is_host)
    lk_token = mint_livekit_token(room_id, uid, name, is_host, sub_room=sub_room, can_publish=can_pub)
    sharer_id, sharer_name = get_sub_sharer(meta, sub_room)
    wb = get_sub_wb(meta, sub_room)
    all_members, members_capped = get_all_members_list(room_id)
    total_members = len(rooms[room_id])
    sub_room_counts = get_sub_room_counts(room_id)

    payload = {
        "type": "all_users",
        "users": existing_users,
        "all_members": all_members,
        "total_members": total_members,
        "sub_room_counts": sub_room_counts,
        "members_capped": members_capped,
        "session_format": meta.get("session_format", "regular"),
        "my_role": my_role,
        "panelists": list(meta.get("panelists", set())),
        "require_registration": meta.get("require_registration", False),
        "recurrence": meta.get("recurrence", "none"),
        "qa_items": meta.get("qa_items", []),
        "num_rooms": meta.get("num_rooms", 1),
        "sub_room": sub_room,
        "rooms_allow_switch": meta.get("rooms_allow_switch", False),
        "is_host": is_host,
        "host_id": meta["host_id"],
        "require_screen_approval": meta["require_screen_approval"],
        "require_join_approval": meta["require_join_approval"],
        "room_locked": meta["room_locked"],
        "allow_voice_changer": meta.get("allow_voice_changer", True),
        "auto_record": meta["auto_record"],
        "is_recording": meta["is_recording"],
        "recording_by": meta["recording_by"],
        "active_sharer": sharer_id,
        "active_sharer_name": sharer_name,
        "waiting_count": len(waiting_rooms.get(room_id, {})),
        "whiteboard_open": wb["open"],
        "whiteboard_locked": wb["locked"],
        "whiteboard_strokes": wb["strokes"],
        "chat_view_mode": meta.get("chat_view_mode", "standard"),
        "entry_bell_enabled": meta.get("entry_bell_enabled", True),
        "entry_bell_ringtone": meta.get("entry_bell_ringtone", "classic"),
        "duration_minutes": meta.get("duration_minutes", 0),
        "ends_at": meta["ends_at"].isoformat() if meta.get("ends_at") else None,
        "server_now": datetime.now(timezone.utc).isoformat(),
        "rejoin_token": rejoin_token,
        "upload_token": upload_token,
        "livekit_url": resolve_livekit_url_for_ws(conn["ws"]),
        "livekit_token": lk_token,
        "max_users": meta.get("max_users", 100),
    }
    if is_host and meta.get("host_secret"):
        payload["host_secret"] = meta["host_secret"]
    enqueue_ws(conn, json.dumps(payload, separators=(",", ":")), critical=True)

    user_summary = {"id": uid, "name": name, "avatar_v": avatar_v}
    member_entry = {"id": uid, "name": name, "avatar_v": avatar_v, "sub_room": sub_room}
    is_presenter = (meta.get("session_format") != "webinar") or is_host or (uid in meta.get("panelists", set()))

    if broadcast_join and not already_in_room:
        if total_members <= BATCH_BROADCAST_THRESHOLD and is_presenter:
            broadcast_room(room_id, {"type": "user_joined", "user": user_summary}, exclude_id=uid, sub_room=sub_room)
        elif is_host or uid in meta.get("panelists", set()):
            broadcast_room(room_id, {"type": "user_joined", "user": user_summary}, exclude_id=uid, sub_room=sub_room)
        emit_member_delta(room_id, "join", uid, member=member_entry, exclude_id=uid)

    if is_host:
        broadcast_policy_per_subroom(room_id, exclude_id=uid)
        if waiting_rooms.get(room_id):
            enqueue_ws(
                conn,
                json.dumps({
                    "type": "waiting_list",
                    "users": [
                        {"id": wid, "name": wi["name"], "avatar_v": wi["avatar_v"]}
                        for wid, wi in waiting_rooms[room_id].items()
                    ],
                }, separators=(",", ":")),
                critical=True,
            )
        for req_id, req_info in list(meta.get("pending_screen_requests", {}).items()):
            req_name = req_info[0] if isinstance(req_info, tuple) else req_info
            enqueue_ws(
                conn,
                json.dumps({"type": "screen_share_request", "sender": req_id, "sender_name": req_name}, separators=(",", ":")),
                critical=True,
            )
    return member_entry if not already_in_room else None


async def switch_user_sub_room(room_id: str, uid: str, target_sub_room: int, transferred_by: str | None = None):
    meta = room_meta.get(room_id)
    if not meta or uid not in rooms.get(room_id, {}):
        return
    num_rooms = meta.get("num_rooms", 1)
    target_sub = max(0, min(num_rooms - 1, int(target_sub_room)))
    conn = rooms[room_id][uid]
    old_sub = int(conn.get("sub_room", 0))
    if old_sub == target_sub:
        return

    sharer_id, _ = get_sub_sharer(meta, old_sub)
    if sharer_id == uid:
        meta.get("sub_sharers", {}).pop(old_sub, None)

    meta.get("approved_sharers", set()).discard(uid)
    meta.get("pending_screen_requests", {}).pop(uid, None)

    conn["sub_room"] = target_sub
    total_members = len(rooms[room_id])
    is_presenter = (meta.get("session_format") != "webinar") or (uid == meta.get("host_id")) or (uid in meta.get("panelists", set()))

    if total_members <= BATCH_BROADCAST_THRESHOLD or is_presenter:
        broadcast_room(room_id, {"type": "user_left", "sender": uid}, exclude_id=uid, sub_room=old_sub)
    if sharer_id == uid:
        broadcast_room(room_id, build_policy_payload(room_id, old_sub), sub_room=old_sub)

    asyncio.create_task(_remove_from_livekit(room_id, uid, old_sub))

    user_summary = {"id": uid, "name": conn["name"], "avatar_v": conn["avatar_v"]}
    if total_members <= BATCH_BROADCAST_THRESHOLD or is_presenter:
        broadcast_room(room_id, {"type": "user_joined", "user": user_summary}, exclude_id=uid, sub_room=target_sub)

    same_room_users = get_same_subroom_users(room_id, uid, target_sub)
    is_host_user = (uid == meta.get("host_id"))
    _, can_pub = get_member_webinar_role(meta, uid, is_host_user)
    lk_token = mint_livekit_token(room_id, uid, conn["name"], is_host_user, sub_room=target_sub, can_publish=can_pub)
    new_sharer_id, new_sharer_name = get_sub_sharer(meta, target_sub)
    wb = get_sub_wb(meta, target_sub)
    all_members, members_capped = get_all_members_list(room_id)

    switch_payload = {
        "type": "room_switched",
        "sub_room": target_sub,
        "num_rooms": num_rooms,
        "rooms_allow_switch": meta.get("rooms_allow_switch", False),
        "users": same_room_users,
        "all_members": all_members,
        "total_members": total_members,
        "sub_room_counts": get_sub_room_counts(room_id),
        "members_capped": members_capped,
        "active_sharer": new_sharer_id,
        "active_sharer_name": new_sharer_name,
        "whiteboard_open": wb["open"],
        "whiteboard_locked": wb["locked"],
        "whiteboard_strokes": wb["strokes"],
        "livekit_url": resolve_livekit_url_for_ws(conn["ws"]),
        "livekit_token": lk_token,
        "transferred_by": transferred_by,
    }
    enqueue_ws(conn, json.dumps(switch_payload, separators=(",", ":")), critical=True)
    emit_member_delta(room_id, "move", uid, member={"id": uid, "name": conn["name"], "avatar_v": conn["avatar_v"], "sub_room": target_sub}, exclude_id=uid)


async def admit_all_waiting_users(room_id: str, sub_room: int = 0):
    if not waiting_rooms.get(room_id):
        return
    meta = room_meta[room_id]
    max_cap = meta.get("max_users", MAX_USERS_PER_ROOM)
    dest_sub = max(0, min(meta.get("num_rooms", 1) - 1, int(sub_room or 0)))
    admitted_entries = []
    admitted_ids = set()
    for wid, w_conn in list(waiting_rooms[room_id].items()):
        waiting_rooms[room_id].pop(wid, None)
        if len(rooms[room_id]) < max_cap:
            w_conn["sub_room"] = dest_sub
            entry = await admit_user_to_room(room_id, wid, w_conn, False, broadcast_join=False)
            if entry:
                admitted_entries.append(entry)
                admitted_ids.add(wid)
        else:
            enqueue_ws(w_conn, json.dumps({"type": "join_denied", "reason": f"Room is full (maximum {max_cap})."}), critical=True)
            await asyncio.sleep(0.02)
            await close_conn_gracefully(w_conn, close_ws=True)

    if admitted_entries:
        total = len(rooms.get(room_id, {}))
        if total <= BATCH_BROADCAST_THRESHOLD and meta.get("session_format") != "webinar":
            batch_text = json.dumps({"type": "users_joined_batch", "users": [{"id": e["id"], "name": e["name"], "avatar_v": e["avatar_v"]} for e in admitted_entries]}, separators=(",", ":"))
            for uid, peer_conn in list(rooms.get(room_id, {}).items()):
                if uid not in admitted_ids and int(peer_conn.get("sub_room", 0)) == dest_sub:
                    enqueue_ws(peer_conn, batch_text, critical=True)
        for e in admitted_entries:
            emit_member_delta(room_id, "join", e["id"], member=e)
    broadcast_waiting_count(room_id)


@app.websocket("/ws/{room_id}/{client_id}")
async def websocket_endpoint(websocket: WebSocket, room_id: str, client_id: str, name: str = "Guest", host_key: str = ""):
    if not room_id or ".." in room_id or not SAFE_ID_RE.match(room_id) or not SAFE_ID_RE.match(client_id):
        await websocket.close(code=1008)
        return
    await websocket.accept()
    auth_user = verify_session_token(websocket.cookies.get(SESSION_COOKIE_NAME, ""))
    if not auth_user:
        await websocket.send_text(json.dumps({"type": "auth_required", "reason": "Please sign in with your email to enter this meeting."}))
        await websocket.close(code=1008)
        return
    meeting_row = await get_meeting_row(room_id)
    if meeting_row:
        life = compute_meeting_lifecycle(meeting_row)
        if life["is_deleted"] or life["is_expired"]:
            await websocket.send_text(json.dumps({
                "type": "join_denied",
                "reason": life["expiration_reason"] or "This meeting link has expired or been deleted.",
            }))
            await websocket.close()
            return

    cancel_instant_expire(room_id)

    if room_id not in rooms:
        duration_mins = int(meeting_row["duration_minutes"] or 0) if meeting_row else 0
        ends_at = (datetime.now(timezone.utc) + timedelta(minutes=duration_mins)) if duration_mins > 0 else None
        num_rooms = max(1, min(MAX_SUB_ROOMS, int(meeting_row.get("num_rooms") or 1))) if meeting_row else 1
        s_format = meeting_row["session_format"] if (meeting_row and meeting_row.get("session_format") in VALID_SESSION_FORMATS) else "regular"
        max_cap = max(10, min(MAX_USERS_PER_ROOM, int(meeting_row.get("max_participants") or 100))) if meeting_row else 100
        is_instant_room = bool(
            (not meeting_row)
            or (
                not meeting_row.get("scheduled_at")
                and (meeting_row.get("recurrence") or "none") == "none"
                and not meeting_row.get("is_pmi")
            )
        )
        rooms[room_id] = {}
        waiting_rooms[room_id] = {}
        room_meta[room_id] = {
            "host_id": None,
            "host_email": meeting_row.get("host_email") if meeting_row else auth_user["email"],
            "host_secret": meeting_row.get("host_key") if meeting_row else None,
            "session_format": s_format,
            "max_users": max_cap,
            "recurrence": meeting_row.get("recurrence", "none") if meeting_row else "none",
            "require_registration": bool(meeting_row.get("require_registration", 0)) if meeting_row else False,
            "is_instant": is_instant_room,
            "started_recorded": False,
            "panelists": set(),
            "qa_items": [],
            "num_rooms": num_rooms,
            "rooms_allow_switch": False,
            "require_screen_approval": bool(meeting_row["require_screen_approval"]) if meeting_row else True,
            "require_join_approval": bool(meeting_row["require_join_approval"]) if meeting_row else False,
            "room_locked": False,
            "allow_voice_changer": bool(meeting_row["allow_voice_changer"]) if (meeting_row and meeting_row.get("allow_voice_changer") is not None) else True,
            "auto_record": bool(meeting_row["record_meeting"]) if meeting_row else False,
            "duration_minutes": duration_mins,
            "ends_at": ends_at,
            "timer_task": asyncio.create_task(run_meeting_timer(room_id)) if ends_at else None,
            "batch_task": None,
            "pending_deltas": {},
            "rejoin_tokens": {},
            "upload_tokens": {},
            "avatars": {},
            "chat_files": {},
            "chat_bytes": 0,
            "sub_sharers": {},
            "approved_sharers": set(),
            "pending_screen_requests": {},
            "is_recording": False,
            "recording_by": None,
            "sub_whiteboards": {},
            "chat_view_mode": "discord" if (meeting_row and meeting_row.get("chat_view_mode") == "discord") else "standard",
            "entry_bell_enabled": bool(meeting_row["entry_bell_enabled"]) if (meeting_row and meeting_row.get("entry_bell_enabled") is not None) else True,
            "entry_bell_ringtone": meeting_row["entry_bell_ringtone"] if (meeting_row and meeting_row.get("entry_bell_ringtone") in VALID_BELL_RINGTONES) else "classic",
            "kicked_ids": set(),
            "kicked_emails": set(),
            "is_ad_hoc": meeting_row is None,
        }

    meta = room_meta[room_id]
    user_name = (name or auth_user.get("name") or "Guest").strip()[:60] or "Guest"
    out_queue: asyncio.Queue = asyncio.Queue(maxsize=WS_OUTBOUND_QUEUE_MAX)
    sender_task = asyncio.create_task(_ws_sender_loop(websocket, out_queue))
    conn = {
        "ws": websocket,
        "name": user_name,
        "email": auth_user["email"],
        "avatar_v": "",
        "sub_room": 0,
        "queue": out_queue,
        "sender_task": sender_task,
    }

    is_host = False
    joined_or_waiting = False
    ws_msg_times: list[float] = []

    try:
        while True:
            data = await websocket.receive_text()
            if len(data) > MAX_WS_MSG_BYTES:
                continue
            now_mono = time.monotonic()
            ws_msg_times = [t for t in ws_msg_times if now_mono - t < 2.0]
            if len(ws_msg_times) >= 120:
                await websocket.close(code=1008)
                break
            ws_msg_times.append(now_mono)

            try:
                message = json.loads(data)
            except Exception:
                continue
            if not isinstance(message, dict):
                continue
            msg_type = message.get("type")
            target = message.get("target")

            if msg_type == "ping":
                enqueue_ws(conn, '{"type":"pong"}', critical=False)
                continue

            if msg_type == "join_room" and not joined_or_waiting:
                joined_or_waiting = True
                user_name = (str(message.get("name") or name or auth_user.get("name") or "Guest")).strip()[:60] or "Guest"
                conn["name"] = user_name
                conn["avatar_v"] = decode_and_store_avatar(room_id, client_id, message.get("avatar"))

                latest_row = await get_meeting_row(room_id)
                if latest_row:
                    latest_life = compute_meeting_lifecycle(latest_row)
                    if latest_life["is_deleted"] or latest_life["is_expired"]:
                        await websocket.send_text(json.dumps({
                            "type": "join_denied",
                            "reason": latest_life["expiration_reason"] or "This meeting link has expired or been deleted.",
                        }))
                        await websocket.close()
                        return

                max_cap = meta.get("max_users", MAX_USERS_PER_ROOM)
                if client_id not in rooms[room_id] and len(rooms[room_id]) >= max_cap:
                    await websocket.send_text(json.dumps({"type": "room_full", "reason": f"Room is full (maximum {max_cap} participants)."}))
                    await websocket.close()
                    return

                expected_secret = (latest_row.get("host_key") if latest_row else None) or meta.get("host_secret")
                host_email_match = bool(latest_row and latest_row.get("host_email") and latest_row["host_email"] == auth_user["email"])
                if expected_secret:
                    is_host = host_email_match or bool(host_key and secrets.compare_digest(host_key, expected_secret))
                else:
                    is_host = host_email_match or (meta["host_id"] is None)
                    if is_host:
                        meta["host_secret"] = secrets.token_urlsafe(16)

                if is_host:
                    meta["host_id"] = client_id
                    if not meta.get("host_email"):
                        meta["host_email"] = auth_user["email"]

                if not is_host and meta.get("require_registration"):
                    is_reg = await asyncio.to_thread(_db_is_registered, room_id, auth_user["email"])
                    if not is_reg:
                        await websocket.send_text(json.dumps({"type": "join_denied", "reason": "Please register for this meeting before joining."}))
                        await websocket.close()
                        return

                req_rejoin_token = str(message.get("rejoin_token") or "")
                valid_rejoin = (
                    client_id in rooms[room_id]
                    and bool(req_rejoin_token)
                    and secrets.compare_digest(req_rejoin_token, meta["rejoin_tokens"].get(client_id, ""))
                )

                if not is_host and (client_id in meta.get("kicked_ids", set()) or auth_user["email"] in meta.get("kicked_emails", set())):
                    await websocket.send_text(json.dumps({"type": "kicked_by_host", "reason": "You were kicked out of this meeting by the host."}))
                    await websocket.close()
                    return

                if not is_host and not valid_rejoin and meta["room_locked"]:
                    await websocket.send_text(json.dumps({"type": "join_denied", "reason": "This meeting has been locked by the host."}))
                    await websocket.close()
                    return

                if is_host or not meta["require_join_approval"] or valid_rejoin:
                    await admit_user_to_room(room_id, client_id, conn, is_host)
                else:
                    if len(waiting_rooms[room_id]) >= MAX_WAITING_PER_ROOM:
                        await websocket.send_text(json.dumps({"type": "join_denied", "reason": "Waiting room is currently full."}))
                        await websocket.close()
                        return
                    waiting_rooms[room_id][client_id] = conn
                    enqueue_ws(
                        conn,
                        json.dumps({
                            "type": "waiting_room",
                            "title": latest_row["title"] if latest_row else f"Room {room_id}",
                            "host_present": bool(meta["host_id"] and meta["host_id"] in rooms[room_id]),
                        }, separators=(",", ":")),
                        critical=True,
                    )
                    host_id = meta["host_id"]
                    if host_id and host_id in rooms[room_id]:
                        enqueue_ws(
                            rooms[room_id][host_id],
                            json.dumps({
                                "type": "waiting_user_joined",
                                "user": {"id": client_id, "name": user_name, "avatar_v": conn["avatar_v"]},
                            }, separators=(",", ":")),
                            critical=True,
                        )
                    broadcast_waiting_count(room_id)

            elif msg_type == "join_decision":
                if client_id == meta["host_id"] and target in waiting_rooms.get(room_id, {}):
                    approved = bool(message.get("approved"))
                    w_conn = waiting_rooms[room_id].pop(target)
                    max_cap = meta.get("max_users", MAX_USERS_PER_ROOM)
                    if approved:
                        if len(rooms[room_id]) >= max_cap:
                            enqueue_ws(w_conn, json.dumps({"type": "join_denied", "reason": f"Room is full (maximum {max_cap})."}), critical=True)
                            await asyncio.sleep(0.05)
                            await close_conn_gracefully(w_conn, close_ws=True)
                        else:
                            try:
                                dest_sub = max(0, min(meta.get("num_rooms", 1) - 1, int(message.get("sub_room", 0) or 0)))
                            except (TypeError, ValueError):
                                dest_sub = 0
                            w_conn["sub_room"] = dest_sub
                            await admit_user_to_room(room_id, target, w_conn, False)
                    else:
                        enqueue_ws(w_conn, json.dumps({"type": "join_denied", "reason": "The meeting owner declined your request to join."}), critical=True)
                        await asyncio.sleep(0.05)
                        await close_conn_gracefully(w_conn, close_ws=True)
                    broadcast_waiting_count(room_id)

            elif msg_type == "admit_all":
                if client_id == meta["host_id"]:
                    try:
                        dest_sub = max(0, min(meta.get("num_rooms", 1) - 1, int(message.get("sub_room", 0) or 0)))
                    except (TypeError, ValueError):
                        dest_sub = 0
                    await admit_all_waiting_users(room_id, sub_room=dest_sub)

            elif msg_type == "host_end_meeting":
                if client_id == meta["host_id"]:
                    await end_meeting_for_all(room_id, f"The host ({user_name}) ended this meeting.")
                    return

            elif msg_type == "set_room_locked":
                if client_id == meta["host_id"]:
                    meta["room_locked"] = bool(message.get("locked", False))
                    broadcast_policy_per_subroom(room_id)

            elif msg_type == "set_join_policy":
                if client_id == meta["host_id"]:
                    new_val = bool(message.get("require_approval", False))
                    meta["require_join_approval"] = new_val
                    await upsert_meeting_policy(room_id, meta)
                    if not new_val and waiting_rooms.get(room_id):
                        await admit_all_waiting_users(room_id)
                    broadcast_policy_per_subroom(room_id)

            elif msg_type == "set_voice_changer_policy":
                if client_id == meta["host_id"]:
                    meta["allow_voice_changer"] = bool(message.get("allow", True))
                    await upsert_meeting_policy(room_id, meta)
                    broadcast_policy_per_subroom(room_id)

            elif msg_type == "extend_meeting":
                if client_id == meta["host_id"] and meta.get("ends_at"):
                    try:
                        add_mins = max(1, min(180, int(message.get("minutes", 15))))
                    except (TypeError, ValueError):
                        add_mins = 15
                    meta["ends_at"] = meta["ends_at"] + timedelta(minutes=add_mins)
                    broadcast_policy_per_subroom(room_id)
                    broadcast_room(room_id, {"type": "meeting_extended", "minutes": add_mins, "by": user_name})

            elif client_id not in rooms.get(room_id, {}):
                continue

            elif msg_type == "webinar_set_role":
                if client_id == meta["host_id"] and meta.get("session_format") == "webinar" and target and target in rooms.get(room_id, {}) and target != client_id:
                    new_role = "panelist" if message.get("role") == "panelist" else "attendee"
                    if new_role == "panelist":
                        meta.setdefault("panelists", set()).add(target)
                    else:
                        meta.setdefault("panelists", set()).discard(target)
                    t_conn = rooms[room_id][target]
                    t_sub = int(t_conn.get("sub_room", 0))
                    if new_role == "attendee":
                        sharer_id, _ = get_sub_sharer(meta, t_sub)
                        if sharer_id == target:
                            meta.get("sub_sharers", {}).pop(t_sub, None)
                        broadcast_room(room_id, {"type": "user_left", "sender": target}, exclude_id=target, sub_room=t_sub)
                    else:
                        broadcast_room(
                            room_id,
                            {"type": "user_joined", "user": {"id": target, "name": t_conn["name"], "avatar_v": t_conn["avatar_v"]}},
                            exclude_id=target,
                            sub_room=t_sub,
                        )
                    asyncio.create_task(_remove_from_livekit(room_id, target, t_sub))
                    lk_token = mint_livekit_token(room_id, target, t_conn["name"], False, sub_room=t_sub, can_publish=(new_role == "panelist"))
                    enqueue_ws(
                        t_conn,
                        json.dumps({
                            "type": "role_updated",
                            "role": new_role,
                            "panelists": list(meta.get("panelists", set())),
                            "livekit_url": resolve_livekit_url_for_ws(t_conn["ws"]),
                            "livekit_token": lk_token,
                        }, separators=(",", ":")),
                        critical=True,
                    )
                    broadcast_policy_per_subroom(room_id)

            elif msg_type == "qa_submit":
                q_text = str(message.get("text") or "").strip()[:800]
                if q_text:
                    anon = bool(message.get("anonymous"))
                    item = {
                        "id": secrets.token_hex(6),
                        "sender": client_id,
                        "sender_name": "Anonymous" if anon else user_name,
                        "text": q_text,
                        "upvotes": [],
                        "answered": False,
                        "answer_text": "",
                        "answer_by": "",
                    }
                    qa_list = meta.setdefault("qa_items", [])
                    qa_list.append(item)
                    if len(qa_list) > MAX_QA_ITEMS:
                        meta["qa_items"] = qa_list[-MAX_QA_ITEMS:]
                    broadcast_room(room_id, {"type": "qa_added", "item": item})

            elif msg_type == "qa_upvote":
                qa_id = str(message.get("qa_id") or "")
                for item in meta.get("qa_items", []):
                    if item["id"] == qa_id:
                        ups = item.setdefault("upvotes", [])
                        if client_id in ups:
                            ups.remove(client_id)
                        else:
                            ups.append(client_id)
                        broadcast_room(room_id, {"type": "qa_updated", "item": item})
                        break

            elif msg_type == "qa_answer":
                can_ans = (client_id == meta["host_id"]) or (client_id in meta.get("panelists", set())) or (meta.get("session_format") != "webinar")
                if can_ans:
                    qa_id = str(message.get("qa_id") or "")
                    ans_text = str(message.get("answer_text") or "").strip()[:1000]
                    if ans_text:
                        for item in meta.get("qa_items", []):
                            if item["id"] == qa_id:
                                item["answered"] = True
                                item["answer_text"] = ans_text
                                item["answer_by"] = user_name
                                broadcast_room(room_id, {"type": "qa_updated", "item": item})
                                break

            elif msg_type == "qa_delete":
                if client_id == meta["host_id"]:
                    qa_id = str(message.get("qa_id") or "")
                    before = len(meta.get("qa_items", []))
                    meta["qa_items"] = [q for q in meta.get("qa_items", []) if q["id"] != qa_id]
                    if len(meta["qa_items"]) != before:
                        broadcast_room(room_id, {"type": "qa_deleted", "qa_id": qa_id})

            elif msg_type == "switch_sub_room":
                if client_id == meta["host_id"] or meta.get("rooms_allow_switch", False):
                    try:
                        dest = int(message.get("sub_room", 0))
                    except (TypeError, ValueError):
                        dest = 0
                    await switch_user_sub_room(room_id, client_id, dest, transferred_by=None)

            elif msg_type == "host_transfer_member":
                if client_id == meta["host_id"] and target and target in rooms.get(room_id, {}):
                    try:
                        dest = int(message.get("sub_room", 0))
                    except (TypeError, ValueError):
                        dest = 0
                    await switch_user_sub_room(room_id, target, dest, transferred_by=user_name)

            elif msg_type == "host_transfer_all_main":
                if client_id == meta["host_id"]:
                    for uid, uconn in list(rooms.get(room_id, {}).items()):
                        if int(uconn.get("sub_room", 0)) != 0:
                            await switch_user_sub_room(room_id, uid, 0, transferred_by=user_name if uid != client_id else None)

            elif msg_type == "set_rooms_allow_switch":
                if client_id == meta["host_id"]:
                    meta["rooms_allow_switch"] = bool(message.get("allow", False))
                    broadcast_policy_per_subroom(room_id)

            elif msg_type == "set_num_rooms":
                if client_id == meta["host_id"]:
                    try:
                        new_count = max(1, min(MAX_SUB_ROOMS, int(message.get("num_rooms", 1))))
                    except (TypeError, ValueError):
                        new_count = meta.get("num_rooms", 1)
                    meta["num_rooms"] = new_count
                    for uid, uconn in list(rooms.get(room_id, {}).items()):
                        if int(uconn.get("sub_room", 0)) >= new_count:
                            await switch_user_sub_room(room_id, uid, 0, transferred_by=user_name if uid != client_id else None)
                    await upsert_meeting_policy(room_id, meta)
                    broadcast_policy_per_subroom(room_id)
                    broadcast_all_members(room_id)

            elif msg_type == "wb_toggle":
                _, can_pub = get_member_webinar_role(meta, client_id, client_id == meta["host_id"])
                if can_pub:
                    sender_sub = int(conn.get("sub_room", 0))
                    wb = get_sub_wb(meta, sender_sub)
                    wb["open"] = bool(message.get("open", False))
                    broadcast_room(room_id, {"type": "wb_toggle", "open": wb["open"], "by": user_name}, exclude_id=client_id, sub_room=sender_sub)

            elif msg_type == "wb_lock":
                if client_id == meta["host_id"]:
                    sender_sub = int(conn.get("sub_room", 0))
                    wb = get_sub_wb(meta, sender_sub)
                    wb["locked"] = bool(message.get("locked", False))
                    broadcast_room(room_id, {"type": "wb_lock", "locked": wb["locked"]}, sub_room=sender_sub)

            elif msg_type == "wb_live":
                _, can_pub = get_member_webinar_role(meta, client_id, client_id == meta["host_id"])
                sender_sub = int(conn.get("sub_room", 0))
                wb = get_sub_wb(meta, sender_sub)
                if can_pub and (not wb["locked"] or client_id == meta["host_id"]):
                    message["sender"] = client_id
                    broadcast_room(room_id, message, exclude_id=client_id, critical=False, sub_room=sender_sub)

            elif msg_type == "wb_commit":
                _, can_pub = get_member_webinar_role(meta, client_id, client_id == meta["host_id"])
                sender_sub = int(conn.get("sub_room", 0))
                wb = get_sub_wb(meta, sender_sub)
                if can_pub and (not wb["locked"] or client_id == meta["host_id"]):
                    stroke = message.get("stroke")
                    if isinstance(stroke, dict) and len(json.dumps(stroke)) <= 120_000:
                        stroke["sender"] = client_id
                        wb["strokes"].append(stroke)
                        if len(wb["strokes"]) > MAX_WB_STROKES:
                            wb["strokes"] = wb["strokes"][-MAX_WB_STROKES:]
                        broadcast_room(room_id, {"type": "wb_commit", "stroke": stroke}, exclude_id=client_id, sub_room=sender_sub)

            elif msg_type == "wb_undo":
                stroke_id = message.get("stroke_id")
                sender_sub = int(conn.get("sub_room", 0))
                wb = get_sub_wb(meta, sender_sub)
                if stroke_id:
                    before = len(wb["strokes"])
                    wb["strokes"] = [
                        s for s in wb["strokes"]
                        if not (s.get("id") == stroke_id and (s.get("sender") == client_id or client_id == meta["host_id"]))
                    ]
                    if len(wb["strokes"]) != before:
                        broadcast_room(room_id, {"type": "wb_undo", "stroke_id": stroke_id}, exclude_id=client_id, sub_room=sender_sub)

            elif msg_type == "wb_clear":
                _, can_pub = get_member_webinar_role(meta, client_id, client_id == meta["host_id"])
                sender_sub = int(conn.get("sub_room", 0))
                wb = get_sub_wb(meta, sender_sub)
                if can_pub and (not wb["locked"] or client_id == meta["host_id"]):
                    wb["strokes"].clear()
                    broadcast_room(room_id, {"type": "wb_clear", "by": user_name}, exclude_id=client_id, sub_room=sender_sub)

            elif msg_type == "chat_public":
                sender_sub = int(conn.get("sub_room", 0))
                clean_msg = {
                    "type": "chat_public",
                    "msgId": str(message.get("msgId", ""))[:64],
                    "sender": client_id,
                    "sender_name": user_name,
                    "text": str(message.get("text") or "")[:2000],
                    "attachments": sanitize_attachments(room_id, message.get("attachments")),
                }
                if clean_msg["text"] or clean_msg["attachments"]:
                    broadcast_room(room_id, clean_msg, exclude_id=client_id, sub_room=sender_sub)

            elif msg_type == "reaction":
                sender_sub = int(conn.get("sub_room", 0))
                emoji = str(message.get("emoji") or "")[:16]
                if emoji:
                    broadcast_room(
                        room_id,
                        {"type": "reaction", "msgId": str(message.get("msgId", ""))[:64], "sender": client_id, "sender_name": user_name, "emoji": emoji},
                        exclude_id=client_id,
                        critical=False,
                        sub_room=sender_sub,
                    )

            elif msg_type == "caption":
                sender_sub = int(conn.get("sub_room", 0))
                cap_text = str(message.get("text") or "")[:500]
                if cap_text:
                    broadcast_room(
                        room_id,
                        {"type": "caption", "msgId": str(message.get("msgId", ""))[:64], "sender": client_id, "sender_name": user_name, "text": cap_text, "is_final": bool(message.get("is_final"))},
                        exclude_id=client_id,
                        critical=False,
                        sub_room=sender_sub,
                    )

            elif msg_type == "chat_private":
                if target and target in rooms.get(room_id, {}):
                    clean_dm = {
                        "type": "chat_private",
                        "msgId": str(message.get("msgId", ""))[:64],
                        "target": target,
                        "sender": client_id,
                        "sender_name": user_name,
                        "text": str(message.get("text") or "")[:2000],
                        "attachments": sanitize_attachments(room_id, message.get("attachments")),
                    }
                    if clean_dm["text"] or clean_dm["attachments"]:
                        enqueue_ws(rooms[room_id][target], json.dumps(clean_dm, separators=(",", ":")), critical=True)

            elif msg_type == "recording_started":
                if client_id == meta["host_id"]:
                    meta["is_recording"] = True
                    meta["recording_by"] = user_name
                    broadcast_room(room_id, {"type": "recording_status", "is_recording": True, "by": user_name})

            elif msg_type == "recording_stopped":
                if client_id == meta["host_id"]:
                    meta["is_recording"] = False
                    meta["recording_by"] = None
                    broadcast_room(room_id, {"type": "recording_status", "is_recording": False, "by": user_name})

            elif msg_type == "set_screen_policy":
                if client_id == meta["host_id"]:
                    new_val = bool(message.get("require_approval", True))
                    meta["require_screen_approval"] = new_val
                    if not new_val:
                        meta["approved_sharers"].clear()
                        meta["pending_screen_requests"].clear()
                    await upsert_meeting_policy(room_id, meta)
                    broadcast_policy_per_subroom(room_id)

            elif msg_type == "screen_share_request":
                _, can_pub = get_member_webinar_role(meta, client_id, client_id == meta["host_id"])
                sender_sub = int(conn.get("sub_room", 0))
                sharer_id, sharer_name = get_sub_sharer(meta, sender_sub)
                if not can_pub:
                    enqueue_ws(conn, json.dumps({"type": "screen_share_denied", "reason": "Only the Host and Panelists can share screens in a Webinar."}), critical=True)
                elif sharer_id and sharer_id != client_id:
                    enqueue_ws(conn, json.dumps({"type": "screen_share_denied", "reason": f"{sharer_name} is already sharing their screen."}), critical=True)
                elif not meta["require_screen_approval"] or client_id == meta["host_id"]:
                    meta["approved_sharers"].add(client_id)
                    enqueue_ws(conn, json.dumps({"type": "screen_share_approved"}), critical=True)
                else:
                    meta["pending_screen_requests"][client_id] = (user_name, sender_sub)
                    host_id = meta["host_id"]
                    if host_id and host_id in rooms.get(room_id, {}):
                        enqueue_ws(
                            rooms[room_id][host_id],
                            json.dumps({"type": "screen_share_request", "msgId": str(message.get("msgId", ""))[:64], "sender": client_id, "sender_name": user_name}),
                            critical=True,
                        )
                    elif not host_id:
                        meta["pending_screen_requests"].pop(client_id, None)
                        enqueue_ws(conn, json.dumps({"type": "screen_share_denied", "reason": "The meeting host is not in the room yet."}), critical=True)

            elif msg_type == "screen_share_decision":
                if client_id == meta["host_id"] and target in rooms.get(room_id, {}):
                    meta["pending_screen_requests"].pop(target, None)
                    t_sub = int(rooms[room_id][target].get("sub_room", 0))
                    sharer_id, sharer_name = get_sub_sharer(meta, t_sub)
                    approved = bool(message.get("approved"))
                    if approved:
                        if sharer_id and sharer_id != target:
                            enqueue_ws(rooms[room_id][target], json.dumps({"type": "screen_share_denied", "reason": f"{sharer_name} is currently sharing."}), critical=True)
                        else:
                            meta["approved_sharers"].add(target)
                            enqueue_ws(rooms[room_id][target], json.dumps({"type": "screen_share_approved"}), critical=True)
                    else:
                        meta["approved_sharers"].discard(target)
                        enqueue_ws(rooms[room_id][target], json.dumps({"type": "screen_share_denied", "reason": "The meeting host declined your screen share request."}), critical=True)

            elif msg_type == "screen_share_started":
                _, can_pub = get_member_webinar_role(meta, client_id, client_id == meta["host_id"])
                sender_sub = int(conn.get("sub_room", 0))
                sharer_id, sharer_name = get_sub_sharer(meta, sender_sub)
                if not can_pub:
                    enqueue_ws(conn, json.dumps({"type": "screen_share_revoked", "reason": "Only Host & Panelists can share screens in a Webinar."}), critical=True)
                elif sharer_id and sharer_id != client_id:
                    enqueue_ws(conn, json.dumps({"type": "screen_share_revoked", "reason": f"{sharer_name} is already sharing their screen."}), critical=True)
                elif meta["require_screen_approval"] and client_id != meta["host_id"] and client_id not in meta["approved_sharers"]:
                    enqueue_ws(conn, json.dumps({"type": "screen_share_revoked", "reason": "Host approval is required to share your screen."}), critical=True)
                else:
                    meta["approved_sharers"].discard(client_id)
                    meta["pending_screen_requests"].pop(client_id, None)
                    meta.setdefault("sub_sharers", {})[sender_sub] = (client_id, user_name)
                    broadcast_room(room_id, build_policy_payload(room_id, sender_sub), sub_room=sender_sub)

            elif msg_type == "screen_share_stopped":
                sender_sub = int(conn.get("sub_room", 0))
                sharer_id, _ = get_sub_sharer(meta, sender_sub)
                if sharer_id == client_id:
                    meta.get("sub_sharers", {}).pop(sender_sub, None)
                    await asyncio.sleep(0)
                    broadcast_room(room_id, build_policy_payload(room_id, sender_sub), sub_room=sender_sub)

            elif msg_type == "host_stop_share":
                if client_id == meta["host_id"]:
                    sender_sub = int(conn.get("sub_room", 0))
                    sharer_id, _ = get_sub_sharer(meta, sender_sub)
                    if sharer_id:
                        meta.get("sub_sharers", {}).pop(sender_sub, None)
                        if sharer_id in rooms.get(room_id, {}):
                            enqueue_ws(rooms[room_id][sharer_id], json.dumps({"type": "screen_share_revoked", "reason": "The meeting host stopped your screen share."}), critical=True)
                        broadcast_room(room_id, build_policy_payload(room_id, sender_sub), sub_room=sender_sub)

            elif msg_type == "host_mute_member":
                if client_id == meta["host_id"] and target and target != client_id and target in rooms.get(room_id, {}):
                    enqueue_ws(rooms[room_id][target], json.dumps({"type": "muted_by_host", "by": user_name}), critical=True)

            elif msg_type == "host_request_unmute":
                if client_id == meta["host_id"] and target and target != client_id and target in rooms.get(room_id, {}):
                    enqueue_ws(rooms[room_id][target], json.dumps({"type": "unmute_requested_by_host", "by": user_name}), critical=True)

            elif msg_type == "host_mute_all":
                if client_id == meta["host_id"]:
                    sender_sub = int(conn.get("sub_room", 0))
                    broadcast_room(room_id, {"type": "muted_by_host", "by": user_name}, exclude_id=client_id, sub_room=sender_sub)

            elif msg_type == "set_chat_view_mode":
                if client_id == meta["host_id"]:
                    meta["chat_view_mode"] = "discord" if message.get("chat_view_mode") == "discord" else "standard"
                    await upsert_meeting_policy(room_id, meta)
                    broadcast_policy_per_subroom(room_id)

            elif msg_type == "set_bell_policy":
                if client_id == meta["host_id"]:
                    if "enabled" in message:
                        meta["entry_bell_enabled"] = bool(message.get("enabled"))
                    if "ringtone" in message:
                        rt = str(message.get("ringtone") or "classic")
                        if rt in VALID_BELL_RINGTONES:
                            meta["entry_bell_ringtone"] = rt
                    await upsert_meeting_policy(room_id, meta)
                    broadcast_policy_per_subroom(room_id)

            elif msg_type == "host_kick_member":
                if client_id == meta["host_id"] and target and target != client_id:
                    meta.setdefault("kicked_ids", set()).add(target)
                    kick_payload = json.dumps({
                        "type": "kicked_by_host",
                        "by": user_name,
                        "reason": f"You have been kicked out of this meeting by the host ({user_name}).",
                    })
                    if target in waiting_rooms.get(room_id, {}):
                        w_conn = waiting_rooms[room_id].pop(target)
                        if w_conn.get("email"):
                            meta.setdefault("kicked_emails", set()).add(w_conn["email"])
                        meta.get("avatars", {}).pop(target, None)
                        try:
                            await asyncio.wait_for(w_conn["ws"].send_text(kick_payload), timeout=1.5)
                        except Exception:
                            pass
                        await close_conn_gracefully(w_conn, close_ws=True)
                        broadcast_waiting_count(room_id)
                    elif target in rooms.get(room_id, {}):
                        t_conn = rooms[room_id].pop(target)
                        t_sub = int(t_conn.get("sub_room", 0))
                        if t_conn.get("email"):
                            meta.setdefault("kicked_emails", set()).add(t_conn["email"])
                        t_name = t_conn["name"]
                        was_panelist = target in meta.get("panelists", set())
                        meta["rejoin_tokens"].pop(target, None)
                        meta["upload_tokens"].pop(target, None)
                        meta.get("avatars", {}).pop(target, None)
                        meta["approved_sharers"].discard(target)
                        meta["pending_screen_requests"].pop(target, None)
                        meta.get("panelists", set()).discard(target)
                        policy_changed = False
                        sharer_id, _ = get_sub_sharer(meta, t_sub)
                        if sharer_id == target:
                            meta.get("sub_sharers", {}).pop(t_sub, None)
                            policy_changed = True
                        try:
                            await asyncio.wait_for(t_conn["ws"].send_text(kick_payload), timeout=1.5)
                        except Exception:
                            pass
                        await close_conn_gracefully(t_conn, close_ws=True)
                        if len(rooms[room_id]) <= BATCH_BROADCAST_THRESHOLD or meta.get("session_format") != "webinar" or was_panelist:
                            broadcast_room(room_id, {"type": "user_left", "sender": target}, sub_room=t_sub)
                        broadcast_room(room_id, {"type": "member_kicked", "target": target, "name": t_name, "by": user_name})
                        emit_member_delta(room_id, "leave", target)
                        if policy_changed and rooms.get(room_id):
                            broadcast_room(room_id, build_policy_payload(room_id, t_sub), sub_room=t_sub)
                        asyncio.create_task(_remove_from_livekit(room_id, target, t_sub))

    except (WebSocketDisconnect, Exception):
        pass
    finally:
        await close_conn_gracefully(conn, close_ws=False)

        if room_id in waiting_rooms and client_id in waiting_rooms[room_id] and waiting_rooms[room_id][client_id]["ws"] is websocket:
            del waiting_rooms[room_id][client_id]
            meta.get("avatars", {}).pop(client_id, None)
            host_id = meta.get("host_id")
            if host_id and host_id in rooms.get(room_id, {}):
                enqueue_ws(rooms[room_id][host_id], json.dumps({"type": "waiting_user_left", "sender": client_id}), critical=True)
            broadcast_waiting_count(room_id)

        if room_id in rooms and client_id in rooms[room_id] and rooms[room_id][client_id]["ws"] is websocket:
            left_sub = int(rooms[room_id][client_id].get("sub_room", 0))
            was_panelist = client_id in meta.get("panelists", set())
            was_host = meta["host_id"] == client_id
            del rooms[room_id][client_id]
            meta["rejoin_tokens"].pop(client_id, None)
            meta["upload_tokens"].pop(client_id, None)
            meta.get("avatars", {}).pop(client_id, None)
            meta["approved_sharers"].discard(client_id)
            meta["pending_screen_requests"].pop(client_id, None)
            meta.get("panelists", set()).discard(client_id)

            sharer_changed = False
            host_changed = False
            recording_stopped = False
            sharer_id, _ = get_sub_sharer(meta, left_sub)
            if sharer_id == client_id:
                meta.get("sub_sharers", {}).pop(left_sub, None)
                sharer_changed = True
            if was_host:
                if meta["is_recording"]:
                    meta["is_recording"] = False
                    meta["recording_by"] = None
                    recording_stopped = True
                meta["host_id"] = None
                host_changed = True

            if len(rooms[room_id]) <= BATCH_BROADCAST_THRESHOLD or was_host or was_panelist:
                broadcast_room(room_id, {"type": "user_left", "sender": client_id}, sub_room=left_sub)
            emit_member_delta(room_id, "leave", client_id)
            if recording_stopped and rooms[room_id]:
                broadcast_room(room_id, {"type": "recording_status", "is_recording": False})
            if host_changed and rooms[room_id]:
                broadcast_policy_per_subroom(room_id)
            elif sharer_changed and rooms[room_id]:
                broadcast_room(room_id, build_policy_payload(room_id, left_sub), sub_room=left_sub)

        if room_id in rooms and not rooms[room_id] and not waiting_rooms.get(room_id):
            was_started_instant = bool(meta and meta.get("is_instant") and meta.get("started_recorded"))
            cleanup_room_resources(room_id)
            if was_started_instant:
                schedule_instant_expire_on_empty(room_id)


if __name__ == "__main__":
    import uvicorn
    uvicorn.run(app, host="0.0.0.0", port=int(os.getenv("PORT", "8000")))
