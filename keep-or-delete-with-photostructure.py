#!/usr/bin/env python3
"""Evaluate chosen photos against a local PhotoStructure library.

Set KOD_BENCH=1 to run a headless-ish GUI benchmark (resize cost per step and queue-flood
behaviour) against fake results, print the numbers, and exit. KOD_BENCH_ROWS and
KOD_BENCH_FLOOD tune the sizes (defaults 2000 and 1000).

Optional remote server: Options > Remote server... stores an ssh address and a docker container
name. Files are always hashed locally; only the library lookup (photostructure list) also runs on
the remote server, as: ssh [options] host docker exec [-u puid:pgid] container photostructure ...

A visual match (PhotoStructure's picture hashes) is then checked for an exact match: the same bytes
(SHA-256). That only happens for files that already matched visually, and a library file whose size
differs is never read, since it can't be identical.
The settings are kept in settings.json under %APPDATA%/KeepOrDeleteWithPhotoStructure.
"""

from __future__ import annotations

import hashlib
import heapq
import http.client
import json
import os
import posixpath
import queue
import re
import shlex
import shutil
import socket
import ssl
import subprocess
import sys
import threading
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from collections import Counter, deque
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Callable, Optional

import tkinter as tk
from tkinter import filedialog, messagebox, ttk
from tkinter import font as tkfont

try:
    import darkdetect
except ImportError:
    darkdetect = None  # type: ignore[assignment]

try:
    import sv_ttk
except ImportError:
    sv_ttk = None  # type: ignore[assignment]

try:
    import pywinstyles
except ImportError:
    pywinstyles = None  # type: ignore[assignment]

try:
    import ctypes
    from ctypes import wintypes
except ImportError:
    ctypes = None  # type: ignore[assignment]
    wintypes = None  # type: ignore[assignment]

HASH_RE = re.compile(r"^[A-Za-z0-9+/=]+$")
CMD_CHAR_LIMIT = 30_000
INFO_BATCH_FILES = 40
SCAN_PROGRESS_S = 5.0
PROGRESS_BOUNCE_MS = 150
THEME_DEBOUNCE_MS = 80
PREVIEW_RESIZE_MS = 200
PREVIEW_SOURCE_PX = 1600  # longest edge of the cached decode the preview is resampled from
DRAIN_BUDGET_S = 0.008  # max time one queue-drain tick may hold the UI thread
DRAIN_BUSY_MS = 30  # next tick while a backlog remains
DRAIN_IDLE_MS = 100  # next tick when the queue is empty
DETAIL_PANEL_W = 380  # fixed width of the optional details panel
LOG_MAX_LINES = 2000
RAW_CLIP_CHARS = 200_000
COL_PAD_PX = 28  # cell padding added to a text's measured width
COL_FIT_CAP_PX = 640  # a column never grows past this just to show one very long name
TIP_DELAY_MS = 450
ASK_BTN_CHARS = len("Step 2: Ask PhotoStructure")
SV_GIF_TCL = Path(__file__).resolve().parent / "sv_gif" / "sv.tcl"
DEFAULT_PORT = 1787
SKIP_DIR_NAMES = {".photostructure"}
SKIP_FILE_NAMES = {"thumbs.db", "desktop.ini", ".ds_store"}
MODE_ROTATED = "Match rotated"
MODE_EXACT = "Match unrotated only"  # picture hashes without rotation tolerance (not the byte-level "exact")
FILTER_ALL = "All"
FILTER_MATCHES = "Matches"
FILTER_NONE = "No match"
FILTER_ERRORS = "Errors"
STATUS_PENDING = "pending"
STATUS_MATCH = "match"
STATUS_NO_MATCH = "no match"
STATUS_ERROR = "error"
STATUS_DELETED = "deleted"
# Per server: the picture matches ("visual"), and for how many of those the file is also identical ("exact").
# The overall `status` of a result stays STATUS_MATCH for either, so filters, counts and delete keep working.
STATUS_VISUAL = "visual match"
STATUS_EXACT = "exact match"
MATCHING_STATUSES = frozenset({STATUS_MATCH, STATUS_VISUAL, STATUS_EXACT})
HASH_CHUNK = 1 << 20
DELETE_BTN_CHARS = 26
# Recycle actions: (key, button label, tooltip). Counts are appended as " (N)" in the UI.
# They always send the non-PhotoStructure files (the rows in Results, from Step 1) to the Recycle Bin.
# Local/remote is which library matched, not what is deleted.
# Grid: highlighted | local exact | remote exact
#                    | local visual| remote visual
DELETE_CATEGORIES = (
    ("local_exact", "All local exact",
     "Send these non-PhotoStructure files to the Recycle Bin when this PC's library has a byte-for-byte identical copy. "
     "The PhotoStructure copy is kept."),
    ("remote_exact", "All remote exact",
     "Send these non-PhotoStructure files to the Recycle Bin when the remote library has a byte-for-byte identical copy. "
     "The PhotoStructure copy is kept."),
    ("local_visual", "All local visual only",
     "Send these non-PhotoStructure files to the Recycle Bin when their picture matches this PC's library, but the "
     "library file is not identical (resized, re-encoded, edited, or different metadata). The PhotoStructure copy is kept."),
    ("remote_visual", "All remote visual only",
     "Send these non-PhotoStructure files to the Recycle Bin when their picture matches the remote library, but the "
     "remote file is not identical (resized, re-encoded, edited, or different metadata). The PhotoStructure copy is kept."),
)
DELETE_GRID = {
    "local_exact": (0, 1),
    "remote_exact": (0, 2),
    "local_visual": (1, 1),
    "remote_visual": (1, 2),
}
# Filters named exactly like the delete groups: pick one to review what that delete button would act on.
FILTER_GROUPS = {label: key for key, label, _tip in DELETE_CATEGORIES}
REMOTE_NA = "—"  # the remote server was not asked about this file (e.g. hashing failed locally)
SETTINGS_DIR_NAME = "KeepOrDeleteWithPhotoStructure"
REMOTE_VERSION_TIMEOUT_S = 30
# What the app's key may NOT do on the server. It can still run commands (that is how lookups work), but it
# can't open tunnels, forward your agent/X11, or get a terminal. These four exist in every OpenSSH version;
# the single "restrict" keyword is stricter but a server older than 7.2 would reject the whole key.
KEY_OPTIONS = "no-port-forwarding,no-agent-forwarding,no-X11-forwarding,no-pty"

HASH_KEYS = ("pHash", "rHash", "wHash")
HASH0_KEYS = ("pHash0", "rHash0", "wHash0")


def sql_quote(value: str) -> str:
    return "'" + value.replace("'", "''") + "'"


def is_valid_hash(value: Any) -> bool:
    return isinstance(value, str) and bool(value) and HASH_RE.fullmatch(value) is not None


def normalize_path(path: str) -> str:
    return os.path.normcase(os.path.normpath(path))


def same_file(a: str, b: str) -> bool:
    try:
        if os.path.exists(a) and os.path.exists(b):
            return os.path.samefile(a, b)
    except OSError:
        pass
    return normalize_path(a) == normalize_path(b)


def extract_hash_fields(obj: dict[str, Any]) -> dict[str, Optional[str]]:
    out: dict[str, Optional[str]] = {}
    for key in HASH_KEYS + HASH0_KEYS:
        val = obj.get(key)
        if val is None and "imageHash" in obj and isinstance(obj["imageHash"], dict):
            val = obj["imageHash"].get(key)
        if isinstance(val, str) and val:
            out[key] = val
        else:
            out[key] = None
    return out


def canonical_rotated(hashes: dict[str, Optional[str]]) -> Optional[tuple[str, str, str]]:
    zeros = [hashes.get(k) for k in HASH0_KEYS]
    plains = [hashes.get(k) for k in HASH_KEYS]
    if all(is_valid_hash(v) for v in zeros):
        return zeros[0], zeros[1], zeros[2]  # type: ignore[return-value]
    if all(is_valid_hash(v) for v in plains):
        return plains[0], plains[1], plains[2]  # type: ignore[return-value]
    return None


def dump_matches_mode(obj: dict[str, Any], mode: str, target: dict[str, Optional[str]]) -> bool:
    dumped = extract_hash_fields(obj)
    if mode == MODE_EXACT:
        return all(dumped.get(k) == target.get(k) and is_valid_hash(target.get(k)) for k in HASH_KEYS)
    canon = canonical_rotated(target)
    if canon is None:
        return False
    p, r, w = canon
    z = [dumped.get(k) for k in HASH0_KEYS]
    if z == [p, r, w]:
        return True
    if all(v is None for v in z) and [dumped.get(k) for k in HASH_KEYS] == [p, r, w]:
        return True
    return False


def where_group(mode: str, hashes: dict[str, Optional[str]]) -> Optional[str]:
    if mode == MODE_EXACT:
        if not all(is_valid_hash(hashes.get(k)) for k in HASH_KEYS):
            return None
        parts = [f"AssetFile.{k} = {sql_quote(hashes[k])}" for k in HASH_KEYS]  # type: ignore[arg-type]
        return "(" + " AND ".join(parts) + ")"
    canon = canonical_rotated(hashes)
    if canon is None:
        return None
    p, r, w = canon
    rotated = (
        f"(AssetFile.pHash0 = {sql_quote(p)} AND AssetFile.rHash0 = {sql_quote(r)} "
        f"AND AssetFile.wHash0 = {sql_quote(w)})"
    )
    upright = (
        "(AssetFile.pHash0 IS NULL AND AssetFile.rHash0 IS NULL AND AssetFile.wHash0 IS NULL "
        f"AND AssetFile.pHash = {sql_quote(p)} AND AssetFile.rHash = {sql_quote(r)} "
        f"AND AssetFile.wHash = {sql_quote(w)})"
    )
    return f"({rotated} OR {upright})"


def parse_json_stream(text: str) -> list[Any]:
    start = None
    for idx, ch in enumerate(text):
        if ch in "{[":
            start = idx
            break
    if start is None:
        return []
    text = text[start:].strip()
    if not text:
        return []
    try:
        val = json.loads(text)
        if isinstance(val, list):
            return val
        return [val]
    except json.JSONDecodeError:
        pass
    items: list[Any] = []
    decoder = json.JSONDecoder()
    idx = 0
    length = len(text)
    while idx < length:
        while idx < length and text[idx].isspace():
            idx += 1
        if idx >= length:
            break
        try:
            obj, end = decoder.raw_decode(text, idx)
        except json.JSONDecodeError:
            break
        items.append(obj)
        idx = end
    if items:
        return items
    for line in text.splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            items.append(json.loads(line))
        except json.JSONDecodeError:
            continue
    return items


def iter_list_rows(stdout: str) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    if not stdout:
        return rows
    for item in parse_json_stream(stdout):
        blob = item if isinstance(item, list) else [item]
        for obj in blob:
            if isinstance(obj, dict):
                rows.append(obj)
    return rows


def list_rows_for_hashes(stdout: str, mode: str, hashes: dict[str, Optional[str]]) -> list[dict[str, Any]]:
    return [obj for obj in iter_list_rows(stdout) if dump_matches_mode(obj, mode, hashes)]


def path_stem(path: str) -> str:
    base = path.replace("\\", "/").rsplit("/", 1)[-1]
    stem, _dot, _ext = base.partition(".")
    return (stem or base).lower()


def stderr_for_file(err: str, path: str) -> str:
    if not err:
        return ""
    name = os.path.basename(path)
    hits = [line for line in err.splitlines() if name.lower() in line.lower() or path.lower() in line.lower()]
    return "\n".join(hits)


def format_hash_compare(ours: dict[str, Optional[str]], obj: dict[str, Any]) -> list[str]:
    dumped = extract_hash_fields(obj)
    lines: list[str] = []
    for key in HASH_KEYS + HASH0_KEYS:
        a = ours.get(key) or ""
        b = dumped.get(key) or ""
        if not a and not b:
            continue
        lines.append(f"    {key}: {b} ({'same' if a == b else 'differ'})")
    return lines


def flatten_info_records(parsed: list[Any]) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []
    for item in parsed:
        if isinstance(item, dict) and any(str(k).isdigit() for k in item.keys()) and not item.get("nativePath"):
            numeric_keys = sorted((k for k in item if str(k).isdigit()), key=lambda k: int(k))
            if numeric_keys:
                for k in numeric_keys:
                    val = item[k]
                    if isinstance(val, dict):
                        records.append(val)
                continue
        if isinstance(item, dict):
            records.append(item)
        elif isinstance(item, list):
            records.extend(x for x in item if isinstance(x, dict))
    return records


def record_path(rec: dict[str, Any]) -> Optional[str]:
    for key in ("nativePath", "path", "filename", "file"):
        val = rec.get(key)
        if isinstance(val, str) and val:
            return val
    return None


def newest_photostructure_js() -> Optional[Path]:
    root = Path(os.environ.get("LOCALAPPDATA", "")) / "npm-cache" / "_npx"
    if not root.is_dir():
        return None
    newest: Optional[Path] = None
    newest_mtime = -1.0
    try:
        for path in root.glob("*/node_modules/photostructure/photostructure.js"):
            try:
                mtime = path.stat().st_mtime
            except OSError:
                continue
            if mtime > newest_mtime:
                newest = path
                newest_mtime = mtime
    except OSError:
        return newest
    return newest


@dataclass
class ResolvedCmd:
    argv_prefix: list[str]
    js_path: Optional[Path] = None
    display: str = ""


def resolve_photostructure() -> Optional[ResolvedCmd]:
    env = os.environ.get("PHOTOSTRUCTURE")
    if env:
        path = Path(env)
        if path.is_file():
            if path.suffix.lower() == ".js":
                node = find_tool("node")
                if node:
                    return ResolvedCmd([node, str(path)], path, str(path))
            return ResolvedCmd([str(path)], None, str(path))
    which = find_tool("photostructure")
    if which:
        return ResolvedCmd([which], None, which)
    js = newest_photostructure_js()
    if js:
        node = find_tool("node")
        if node:
            return ResolvedCmd([node, str(js)], js, str(js))
    return None


def settings_toml_path() -> Path:
    return Path(os.environ.get("APPDATA", "")) / "PhotoStructure" / "settings.toml"


def read_settings_value(key: str) -> Optional[str]:
    settings = settings_toml_path()
    if not settings.is_file():
        return None
    try:
        text = settings.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None
    pattern = re.compile(rf"^{re.escape(key)}\s*=\s*(.+)$")
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        match = pattern.match(stripped)
        if not match:
            continue
        raw = match.group(1).strip()
        if len(raw) >= 2 and raw[0] == raw[-1] and raw[0] in {'"', "'"}:
            return raw[1:-1]
        return raw
    return None


def read_http_port() -> int:
    value = read_settings_value("httpPort")
    if value and value.isdigit():
        return int(value)
    return DEFAULT_PORT


def library_dir() -> Optional[Path]:
    value = read_settings_value("libraryDir")
    if not value:
        return None
    path = Path(value)
    return path if path.is_dir() else None


def base_url() -> str:
    return f"http://127.0.0.1:{read_http_port()}/"


def activity_url() -> str:
    return urllib.parse.urljoin(base_url(), "activity")


def _hidden_photostructure_path(path: str) -> bool:
    return any(part.lower() == ".photostructure" for part in Path(path).parts)


def _entry_path(entry: dict[str, Any]) -> str:
    for key in ("path", "filename", "file", "dir", "directory"):
        value = entry.get(key)
        if isinstance(value, str) and value.strip():
            return value.strip()
    return ""


def _entry_reason(entry: dict[str, Any]) -> str:
    for key in ("details", "reason", "why", "message", "detail"):
        value = entry.get(key)
        if isinstance(value, str) and value.strip():
            return value.strip()
    return ""


PROBLEM_FILE_STATES = {
    "excluded",
    "excludeddir",
    "rejected",
    "unavailable",
    "blocklisted",
    "failed",
    "warning",
}


def _is_problem_entry(entry: dict[str, Any]) -> bool:
    state = str(entry.get("state") or entry.get("status") or "").lower()
    return state in PROBLEM_FILE_STATES


def _entry_is_dir(entry: dict[str, Any], path: str) -> bool:
    kind = str(entry.get("type") or "").lower()
    if kind in {"dir", "directory", "folder"}:
        return True
    if kind == "file":
        return False
    if entry.get("isDirectory") or entry.get("directory"):
        return True
    return path.endswith(("/", "\\")) or os.path.isdir(path)


TOTAL_FILES_RE = re.compile(r"—\s*(?P<total>\d+)\s+total files", re.I)


def _iter_report_entries(text: str):
    for line in text.splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            entry = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(entry, dict):
            yield entry


def _is_imports_complete(details: str) -> bool:
    return "file imports complete:" in details.lower()


def _imports_complete_is_clean(details: str) -> bool:
    lower = details.lower()
    return "no files skipped" in lower and "no errors" in lower


def _total_file_count(details: str) -> Optional[int]:
    match = TOTAL_FILES_RE.search(details)
    if match is None:
        return None
    return int(match.group("total"))


def _collect_excluded_from_text(
    text: str,
    seen: Optional[set[str]] = None,
    found: Optional[list[tuple[str, str, bool]]] = None,
) -> list[tuple[str, str, bool]]:
    if seen is None:
        seen = set()
    if found is None:
        found = []
    for entry in _iter_report_entries(text):
        if not _is_problem_entry(entry):
            continue
        path = _entry_path(entry)
        if not path or _hidden_photostructure_path(path):
            continue
        key = os.path.normcase(os.path.normpath(path))
        if key in seen:
            continue
        seen.add(key)
        found.append((path, _entry_reason(entry), _entry_is_dir(entry, path)))
    return found


def sync_report_files() -> list[Path]:
    lib = library_dir()
    if lib is None:
        return []
    root = lib / ".photostructure" / "sync-reports"
    if not root.is_dir():
        return []
    files = [p for p in root.rglob("*-sync-report.jsonl") if p.is_file()]
    files.sort(key=lambda p: p.stat().st_mtime, reverse=True)
    return files


def latest_imports_complete() -> Optional[tuple[int, str, dict[str, Any]]]:
    """Newest SyncDirectory 'File imports complete' note for a folder that had files."""
    best: Optional[tuple[int, str, dict[str, Any]]] = None
    for report in sync_report_files()[:40]:
        try:
            text = report.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        for entry in _iter_report_entries(text):
            if str(entry.get("from") or "") != "SyncDirectory":
                continue
            details = str(entry.get("details") or "")
            if not _is_imports_complete(details):
                continue
            total = _total_file_count(details)
            if total == 0:
                continue
            ts = entry.get("ts")
            if not isinstance(ts, (int, float)):
                continue
            stamp = int(ts)
            if best is None or stamp > best[0]:
                best = (stamp, text, entry)
    return best


def latest_excluded_items() -> list[tuple[str, str, bool]]:
    """Problem files from the newest scan-path 'File imports complete' report."""
    complete = latest_imports_complete()
    if complete is None:
        return []
    _ts, text, entry = complete
    details = str(entry.get("details") or "")
    if _imports_complete_is_clean(details):
        return []
    found = _collect_excluded_from_text(text)
    if found:
        return found
    path = _entry_path(entry) or "scan"
    return [(path, details, True)]


def http_ok(url: str, timeout: float = 2.0) -> bool:
    try:
        with urllib.request.urlopen(url, timeout=timeout) as resp:
            return 200 <= resp.status < 300
    except (urllib.error.URLError, TimeoutError, OSError):
        return False


def http_get(url: str, timeout: float = 10.0) -> tuple[int, bytes]:
    with urllib.request.urlopen(url, timeout=timeout) as resp:
        return resp.status, resp.read()


def http_post(url: str, timeout: float = 10.0) -> tuple[int, bytes]:
    req = urllib.request.Request(url, data=b"", method="POST")
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return resp.status, resp.read()
    except urllib.error.HTTPError as exc:
        return exc.code, exc.read() or b""


def http_reachable(url: str, timeout: float = 4.0) -> bool:
    """True when the server answers at all (even with 401/404). Certificates are not verified:
    this is only a "is it up" ping, never used to exchange data."""
    context = None
    if url.lower().startswith("https"):
        context = ssl.create_default_context()
        context.check_hostname = False
        context.verify_mode = ssl.CERT_NONE
    try:
        with urllib.request.urlopen(url, timeout=timeout, context=context):
            return True
    except urllib.error.HTTPError:
        return True
    except (urllib.error.URLError, TimeoutError, OSError, ValueError):
        return False


def fmt_size(n: int) -> str:
    size = float(n)
    for unit in ("B", "KB", "MB"):
        if size < 1024:
            return f"{int(size)} {unit}" if unit == "B" else f"{size:.1f} {unit}"
        size /= 1024
    return f"{size:.1f} GB"


def sha256_file(path: str, cancel: Optional[threading.Event] = None) -> Optional[str]:
    """SHA-256 of a local file, or None when it can't be read (or the run was cancelled)."""
    digest = hashlib.sha256()
    try:
        with open(path, "rb") as handle:
            while True:
                if cancel is not None and cancel.is_set():
                    return None
                block = handle.read(HASH_CHUNK)
                if not block:
                    return digest.hexdigest()
                digest.update(block)
    except OSError:
        return None


_SHA_LINE = re.compile(r"^(\\?)([0-9a-fA-F]{64}) [ *](.*)$")
_ESCAPES = {"n": "\n", "r": "\r", "\\": "\\"}


def parse_sha256sum(output: str) -> dict[str, str]:
    """`sha256sum` output -> {path: digest}. GNU escapes odd file names with a leading backslash."""
    found: dict[str, str] = {}
    for line in output.splitlines():
        match = _SHA_LINE.match(line)
        if not match:
            continue
        escaped, digest, name = match.groups()
        if escaped:
            name = re.sub(r"\\(.)", lambda m: _ESCAPES.get(m.group(1), m.group(0)), name)
        found[name] = digest.lower()
    return found


def parse_stat_sizes(output: str) -> dict[str, int]:
    """`stat -c '%s %n'` output -> {path: size in bytes}."""
    sizes: dict[str, int] = {}
    for line in output.splitlines():
        match = re.match(r"^(\d+) (.+)$", line)
        if match:
            sizes[match.group(2)] = int(match.group(1))
    return sizes


def find_tool(name: str, *, windows: Optional[bool] = None) -> Optional[str]:
    """Locate an executable, never picking one from the current folder.

    Python's shutil.which and Windows' own search look in the current folder first, so running this
    script from a folder that holds a fake ssh.exe would run it. Relative and empty PATH entries (which
    mean "the current folder") are skipped too, and on Windows the system's own OpenSSH comes first.
    """
    on_windows = os.name == "nt" if windows is None else windows
    directories: list[str] = []
    if on_windows:
        directories.append(os.path.join(os.environ.get("SystemRoot") or r"C:\Windows", "System32", "OpenSSH"))
    here = os.path.normcase(os.path.abspath(os.getcwd()))
    for entry in os.environ.get("PATH", "").split(os.pathsep):
        if not entry or not os.path.isabs(entry) or os.path.normcase(os.path.abspath(entry)) == here:
            continue
        directories.append(entry)
    suffixes = (".exe", ".cmd", "") if on_windows else ("",)
    for directory in directories:
        for suffix in suffixes:
            candidate = os.path.join(directory, name + suffix)
            if os.path.isfile(candidate) and (on_windows or os.access(candidate, os.X_OK)):
                return candidate
    return None


def first_line(text: str) -> str:
    for line in (text or "").splitlines():
        if line.strip():
            return line.strip()
    return ""


def split_args(text: str) -> list[str]:
    """Split shell-style text into arguments. Backslashes are kept so Windows paths survive."""
    lex = shlex.shlex(text, posix=True)
    lex.whitespace_split = True
    lex.escape = ""
    lex.commenters = ""
    return list(lex)


@dataclass
class RemoteConfig:
    """An optional second PhotoStructure server, reached over ssh and `docker exec`."""

    enabled: bool = False
    web_url: str = ""
    ssh_target: str = ""  # [user@]host, which may differ from the web address's host
    ssh_port: str = ""
    ssh_options: str = ""  # extra ssh arguments, e.g. -i C:\keys\id_ed25519 -J jump
    docker_cmd: str = "docker"
    container: str = "photostructure"
    user: str = ""  # puid:pgid for docker exec -u; empty means the container's default user
    command: str = "photostructure"

    @classmethod
    def from_dict(cls, data: Any) -> "RemoteConfig":
        cfg = cls()
        if isinstance(data, dict):
            for key, value in data.items():
                if key == "enabled":
                    cfg.enabled = bool(value)
                elif key in cls.__dataclass_fields__ and isinstance(value, str):
                    setattr(cfg, key, value.strip())
        return cfg

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    def normalized_url(self) -> str:
        url = self.web_url.strip()
        if url and "://" not in url:
            url = "http://" + url
        return url

    def web_problem(self) -> Optional[str]:
        url = self.normalized_url()
        if url and urllib.parse.urlparse(url).scheme not in ("http", "https"):
            return "The web address must start with http:// or https://."
        return None

    def problem(self) -> Optional[str]:
        """Why this configuration can't run commands, or None when it is complete."""
        target = self.ssh_target.strip()
        if not target:
            return "Enter the SSH address, for example user@host."
        if target.startswith("-"):
            return "The SSH address can't start with a dash."
        if re.search(r"\s", target):
            return "The SSH address can't contain spaces; put extra ssh arguments under SSH options."
        if self.ssh_port.strip() and not self.ssh_port.strip().isdigit():
            return "The SSH port must be a number."
        if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", self.container.strip()):
            return "Enter the Docker container name."
        if self.user.strip() and not re.fullmatch(r"[A-Za-z0-9_.-]+(:[A-Za-z0-9_.-]+)?", self.user.strip()):
            return "Run as should look like 1000:1000."
        for label, value in (
            ("SSH options", self.ssh_options),
            ("Docker command", self.docker_cmd),
            ("PhotoStructure command", self.command),
        ):
            try:
                split_args(value)
            except ValueError:
                return f"{label} has an unbalanced quote."
        if not split_args(self.docker_cmd):
            return "Enter the Docker command (usually docker)."
        if not split_args(self.command):
            return "Enter the PhotoStructure command (usually photostructure)."
        return None

    def ready(self) -> bool:
        return self.enabled and self.problem() is None


def remote_argv(cfg: RemoteConfig, args: list[str], *, raw: bool = False) -> list[str]:
    """ssh [-p port] [-i appkey] [options] host '<docker exec ... photostructure args>'

    ssh hands the last argument to the remote shell, so the remote command is quoted for a POSIX
    shell (the SQL in `list --where` contains quotes and parentheses). No -t/-i for docker: a TTY would
    corrupt the piped JSON. BatchMode makes a missing login fail fast instead of waiting for a password
    nobody can type; "Set up sign-in" is how a server gets the app's key. User-supplied ssh options come
    first so they can override the defaults (ssh keeps the first value it sees).

    With raw=True `args` run directly inside the container (stat, sha256sum) instead of being handed to
    photostructure.
    """
    argv = [find_tool("ssh") or "ssh"]
    if cfg.ssh_port.strip():
        argv += ["-p", cfg.ssh_port.strip()]
    key = app_key_path()
    if key.exists():
        argv += ["-i", str(key)]  # added to, not instead of, the user's own keys and agent
    argv += split_args(cfg.ssh_options)
    argv += ["-n", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10", cfg.ssh_target.strip()]
    remote = split_args(cfg.docker_cmd) + ["exec"]
    if cfg.user.strip():
        remote += ["-u", cfg.user.strip()]
    remote += [cfg.container.strip()] + ([] if raw else split_args(cfg.command)) + args
    # Non-interactive ssh skips login profiles, so docker (often /usr/local/bin) is missing from PATH
    # even though an interactive session finds it. Keep a login-like PATH unless the Docker command
    # already names a directory.
    cmd = shlex.join(remote)
    docker_bits = split_args(cfg.docker_cmd)
    if docker_bits and "/" not in docker_bits[0] and "\\" not in docker_bits[0]:
        cmd = "export PATH=/usr/local/bin:/usr/syno/bin:/usr/bin:/bin:$PATH; " + cmd
    argv.append(cmd)
    return argv


@dataclass
class RemoteCheck:
    ok: bool
    detail: str  # the PhotoStructure version when ok, otherwise a plain-English explanation
    kind: str = ""  # "login" = needs the one-time sign-in; "config", "nossh", "net", "docker", ... otherwise
    raw: str = ""  # the technical first line, for the log


def explain_remote_error(text: str) -> tuple[str, str]:
    """Turn ssh/docker error text into (kind, plain-English message)."""
    low = text.lower()
    rules: tuple[tuple[tuple[str, ...], str, str], ...] = (
        (("remote host identification has changed",), "hostchanged",
         "The server's identity changed since last time. If you didn't expect that, don't continue."),
        (("permission denied (", "permission denied, please try again", "no more authentication methods",
          "authentication failed", "host key verification failed"), "login",
         "The server needs a one-time sign-in. Choose “Set up sign-in” and enter its password once."),
        (("could not resolve hostname", "no such host is known", "name or service not known",
          "temporary failure in name resolution", "nodename nor servname"), "dns",
         "Can't find that server. Check the address."),
        (("connection refused",), "net", "The server refused the connection. Is SSH turned on there?"),
        (("timed out", "no route to host", "network is unreachable", "connection reset", "connection closed"), "net",
         "Can't reach the server. Check the address, your network or VPN."),
        (("permission denied while trying to connect to the docker",), "docker",
         "That account isn't allowed to use Docker. Try sudo docker as the Docker command (under Advanced)."),
        (("no such container",), "container",
         "There's no container with that name. Check the container name."),
        (("docker: command not found", "docker: not found", "'docker' is not recognized", "no such file or directory: 'docker'"), "docker",
         "Docker isn't on that account's PATH in a non-interactive session. Put the full path in Docker command (Advanced), e.g. /usr/local/bin/docker."),
        (("executable file not found", "photostructure: not found", "photostructure: command not found"), "command",
         "PhotoStructure wasn't found inside that container."),
        (("a password is required", "a terminal is required", "no tty present"), "sudo",
         "sudo wants a password. Use an account that's in the docker group instead of sudo."),
    )
    for needles, kind, message in rules:
        if any(n in low for n in needles):
            return kind, message
    return "other", first_line(text)[:200] or "The server did not answer."


def check_remote(cfg: RemoteConfig) -> RemoteCheck:
    """Run `photostructure --version` on the remote server."""
    problem = cfg.problem()
    if problem:
        return RemoteCheck(False, problem, "config")
    if find_tool("ssh") is None:
        return RemoteCheck(False, "ssh was not found. Install the OpenSSH client (Windows: Settings > Optional features).", "nossh")
    try:
        proc = subprocess.run(
            remote_argv(cfg, ["--version"]),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=REMOTE_VERSION_TIMEOUT_S,
            stdin=subprocess.DEVNULL,
            **popen_kwargs(),
        )
    except subprocess.TimeoutExpired:
        return RemoteCheck(False, "Timed out waiting for the server. Check the address, your network or VPN.", "net", "timeout")
    except OSError as exc:
        return RemoteCheck(False, str(exc), "other", str(exc))
    match = re.search(r"\d{4}\.\d+(?:\.\d+)?", proc.stdout or "")
    if proc.returncode == 0 and match:
        return RemoteCheck(True, match.group(0))
    both = (proc.stderr or "") + "\n" + (proc.stdout or "")
    kind, message = explain_remote_error(both)
    raw = first_line(proc.stderr) or first_line(proc.stdout) or f"exit code {proc.returncode}"
    return RemoteCheck(False, message, kind, raw[:200])


def app_key_path() -> Path:
    """The key this app creates for itself, so nobody has to make or manage one."""
    return settings_path().parent / "id_ed25519"


def signin_argv(cfg: RemoteConfig) -> list[str]:
    """ssh command that appends the app's public key to the server's authorized_keys (safe to repeat).
    The first connection is remembered automatically; the password is typed by the user, in ssh's own prompt."""
    # Safe to repeat, and it upgrades an older unrestricted line for the same key: drop both forms, add one.
    install = (
        "umask 077; mkdir -p ~/.ssh && chmod 700 ~/.ssh || exit 1; k=$(cat) || exit 1; f=~/.ssh/authorized_keys; "
        'touch "$f" && chmod 600 "$f" || exit 1; t="$f.new$$"; '
        f'grep -vxF -e "$k" -e "{KEY_OPTIONS} $k" "$f" > "$t"; '
        f'echo "{KEY_OPTIONS} $k" >> "$t" && cat "$t" > "$f" && rm -f "$t"'
    )
    argv = [find_tool("ssh") or "ssh"]
    if cfg.ssh_port.strip():
        argv += ["-p", cfg.ssh_port.strip()]
    argv += split_args(cfg.ssh_options)
    argv += ["-o", "StrictHostKeyChecking=accept-new", "-o", "ConnectTimeout=15", cfg.ssh_target.strip(), install]
    return argv


def ensure_app_key() -> Optional[str]:
    """Create the app's key pair if it doesn't exist yet. Returns an error message, or None."""
    key = app_key_path()
    pub = key.with_name(key.name + ".pub")
    if key.exists() and pub.exists():
        return None
    keygen = find_tool("ssh-keygen")
    if keygen is None:
        return "ssh-keygen was not found. Install the OpenSSH client."
    try:
        key.parent.mkdir(parents=True, exist_ok=True)
        if key.exists():  # private half survived but the public half is gone: derive it again
            proc = subprocess.run([keygen, "-y", "-f", str(key)], capture_output=True, text=True, timeout=30,
                                  stdin=subprocess.DEVNULL, **popen_kwargs())
            if proc.returncode == 0 and proc.stdout.strip():
                pub.write_text(proc.stdout.strip() + "\n", encoding="utf-8")
                return None
            return first_line(proc.stderr) or "Could not read the existing key."
        proc = subprocess.run(
            [keygen, "-q", "-t", "ed25519", "-N", "", "-C", f"keep-or-delete@{socket.gethostname()}", "-f", str(key)],
            capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL, **popen_kwargs(),
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return str(exc)
    if proc.returncode != 0 or not pub.exists():
        return first_line(proc.stderr) or "ssh-keygen failed."
    return None


def signout_argv(cfg: RemoteConfig) -> list[str]:
    """ssh command that removes the app's key from the server, signing in with that same key."""
    script = (
        'f=~/.ssh/authorized_keys; k=$(cat) || exit 1; [ -f "$f" ] || exit 0; t="$f.new$$"; '
        f'grep -vxF -e "$k" -e "{KEY_OPTIONS} $k" "$f" > "$t"; cat "$t" > "$f" || exit 1; rm -f "$t"; exit 0'
    )
    argv = [find_tool("ssh") or "ssh"]
    if cfg.ssh_port.strip():
        argv += ["-p", cfg.ssh_port.strip()]
    argv += ["-i", str(app_key_path())]
    argv += split_args(cfg.ssh_options)
    argv += ["-o", "BatchMode=yes", "-o", "ConnectTimeout=10", cfg.ssh_target.strip(), script]
    return argv


def remove_remote_key(cfg: RemoteConfig) -> tuple[bool, str]:
    """Take this computer's key off the server. Returns (ok, message)."""
    problem = cfg.problem()
    if problem:
        return False, problem
    key = app_key_path()
    pub = key.with_name(key.name + ".pub")
    if not key.exists() or not pub.exists():
        return True, "This computer has no sign-in key, so there is nothing to remove."
    if find_tool("ssh") is None:
        return False, "ssh was not found. Install the OpenSSH client."
    try:
        with open(pub, "rb") as handle:
            proc = subprocess.run(
                signout_argv(cfg), stdin=handle, capture_output=True, text=True, encoding="utf-8",
                errors="replace", timeout=REMOTE_VERSION_TIMEOUT_S, **popen_kwargs(),
            )
    except subprocess.TimeoutExpired:
        return False, "Timed out waiting for the server."
    except OSError as exc:
        return False, str(exc)
    if proc.returncode == 0:
        return True, "Removed. That server no longer accepts this computer's key."
    kind, message = explain_remote_error((proc.stderr or "") + "\n" + (proc.stdout or ""))
    if kind == "login":
        return True, "That server already doesn't accept this computer's key, so there is nothing to remove."
    return False, message


def start_signin_setup(cfg: RemoteConfig) -> tuple[Optional[subprocess.Popen], str]:
    """Open a console window where the user types the server's password once. Returns (process, error)."""
    problem = cfg.problem()
    if problem:
        return None, problem
    if find_tool("ssh") is None:
        return None, "ssh was not found. Install the OpenSSH client (Windows: Settings > Optional features)."
    error = ensure_app_key()
    if error:
        return None, "Could not create the sign-in key: " + error
    key = app_key_path()
    job = {"argv": signin_argv(cfg), "pub": str(key.with_name(key.name + ".pub")), "target": cfg.ssh_target.strip()}
    try:
        job_path = settings_path().parent / "signin-job.json"
        job_path.write_text(json.dumps(job), encoding="utf-8")
        exe = Path(sys.executable)
        if exe.name.lower() == "pythonw.exe":
            exe = exe.with_name("python.exe")  # the console needs a console-mode Python
        proc = subprocess.Popen(
            [str(exe), os.path.abspath(__file__), "--setup-signin", str(job_path)],
            creationflags=getattr(subprocess, "CREATE_NEW_CONSOLE", 0),
        )
    except OSError as exc:
        return None, str(exc)
    return proc, ""


def signin_console(job_path: str) -> int:
    """Runs inside the console window opened by start_signin_setup (python this_script --setup-signin job)."""
    try:
        job = json.loads(Path(job_path).read_text(encoding="utf-8"))
        argv, pub, target = job["argv"], job["pub"], job["target"]
    except (OSError, ValueError, KeyError) as exc:
        print(f"Could not read the setup details: {exc}")
        return 2
    print(f"Setting up automatic sign-in to {target}\n")
    print("If the server asks for a password, type it and press Enter.")
    print("Nothing appears while you type; that is normal. You only do this once.\n")
    try:
        with open(pub, "rb") as handle:
            code = subprocess.run(argv, stdin=handle).returncode
    except OSError as exc:
        print(f"Could not start ssh: {exc}")
        code = 1
    print()
    if code == 0:
        print("All set. This window closes by itself.")
        time.sleep(2)
        return 0
    print(f"Sign-in setup did not finish (ssh reported {code}). Check the password and the address, then try again.")
    try:
        input("Press Enter to close this window… ")
    except EOFError:
        pass
    return code


def settings_path() -> Path:
    base = os.environ.get("APPDATA") or os.environ.get("XDG_CONFIG_HOME") or str(Path.home() / ".config")
    return Path(base) / SETTINGS_DIR_NAME / "settings.json"


def load_settings() -> dict[str, Any]:
    try:
        data = json.loads(settings_path().read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    return data if isinstance(data, dict) else {}


def save_settings(data: dict[str, Any]) -> Optional[str]:
    """Write settings atomically. Returns an error message, or None on success."""
    path = settings_path()
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps(data, indent=2), encoding="utf-8")
        os.replace(tmp, path)
    except OSError as exc:
        return str(exc)
    return None


def combine_status(local: str, remote: str) -> str:
    """One overall status from the local and remote ones: any match (visual or exact) wins, because a copy
    exists somewhere; then any error (we can't be sure); then pending; otherwise no match."""
    if not remote or remote == REMOTE_NA:
        return STATUS_MATCH if local in MATCHING_STATUSES else local
    parts = (local, remote)
    if any(p in MATCHING_STATUSES for p in parts):
        return STATUS_MATCH
    if STATUS_ERROR in parts:
        return STATUS_ERROR
    if STATUS_PENDING in parts:
        return STATUS_PENDING
    return STATUS_NO_MATCH


def popen_kwargs() -> dict[str, Any]:
    kw: dict[str, Any] = {"shell": False}
    if os.name == "nt" and hasattr(subprocess, "CREATE_NO_WINDOW"):
        kw["creationflags"] = subprocess.CREATE_NO_WINDOW
    return kw


def start_argv() -> Optional[list[str]]:
    js = newest_photostructure_js()
    node = find_tool("node")
    if js is None or node is None:
        return None
    return [node, str(js)]


def local_photostructure_version() -> Optional[str]:
    argv = start_argv()
    if argv is None:
        which = find_tool("photostructure")
        if not which:
            return None
        argv = [which]
    try:
        proc = subprocess.run(
            argv + ["--version"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=20,
            **popen_kwargs(),
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    text = (proc.stdout or "").strip() or (proc.stderr or "").strip()
    match = re.search(r"\d{4}\.\d+(?:\.\d+)?", text)
    return match.group(0) if match else None


def parse_version(text: str) -> tuple[int, ...]:
    parts = re.findall(r"\d+", text)
    return tuple(int(p) for p in parts) if parts else ()


def version_newer(remote: str, local: str) -> bool:
    a = parse_version(remote)
    b = parse_version(local)
    if not a or not b:
        return False
    width = max(len(a), len(b))
    a += (0,) * (width - len(a))
    b += (0,) * (width - len(b))
    return a > b


_VERSION_CACHE: dict[str, Any] = {"local_t": 0.0, "npm_t": 0.0, "local": None, "remote": None}
_LOCAL_VERSION_CACHE_S = 60.0
_NPM_VERSION_CACHE_S = 24 * 3600.0


def cached_versions(*, force: bool = False, network: bool = True) -> tuple[Optional[str], Optional[str]]:
    now = time.monotonic()
    if force or not _VERSION_CACHE["local_t"] or now - float(_VERSION_CACHE["local_t"]) >= _LOCAL_VERSION_CACHE_S:
        _VERSION_CACHE["local"] = local_photostructure_version()
        _VERSION_CACHE["local_t"] = now
    if network and (
        force or not _VERSION_CACHE["npm_t"] or now - float(_VERSION_CACHE["npm_t"]) >= _NPM_VERSION_CACHE_S
    ):
        _VERSION_CACHE["remote"] = npm_stable_version()
        _VERSION_CACHE["npm_t"] = now
    return _VERSION_CACHE["local"], _VERSION_CACHE["remote"]


def npm_stable_version() -> Optional[str]:
    url = "https://registry.npmjs.org/photostructure/stable"
    try:
        with urllib.request.urlopen(url, timeout=8) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="replace"))
    except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError):
        return None
    ver = data.get("version") if isinstance(data, dict) else None
    return ver if isinstance(ver, str) and ver else None


def stable_update_available(*, force: bool = False, network: bool = True) -> bool:
    local, remote = cached_versions(force=force, network=network)
    if not local or not remote:
        return False
    return version_newer(remote, local)


def apply_theme_to_titlebar(root: tk.Misc) -> None:
    if sys.platform != "win32" or pywinstyles is None or sv_ttk is None:
        return
    version = sys.getwindowsversion()
    dark = sv_ttk.get_theme() == "dark"
    if version.major == 10 and version.build >= 22000:
        pywinstyles.change_header_color(root, "#1c1c1c" if dark else "#fafafa")
    elif version.major == 10:
        pywinstyles.apply_style(root, "dark" if dark else "normal")
        root.wm_attributes("-alpha", 0.99)
        root.wm_attributes("-alpha", 1)


def set_system_sleep_allowed(allowed: bool) -> None:
    if sys.platform != "win32" or ctypes is None:
        return
    es_continuous = 0x80000000
    es_system_required = 0x00000001
    es_display_required = 0x00000002
    flags = es_continuous
    if not allowed:
        flags |= es_system_required | es_display_required
    ctypes.windll.kernel32.SetThreadExecutionState(flags)


def set_enabled(widget: ttk.Button, enabled: bool) -> None:
    widget.state(["!disabled"] if enabled else ["disabled"])


def link_label(text: str) -> str:
    return "↗ " + text


def clip_text(text: str, limit: int = RAW_CLIP_CHARS) -> str:
    if len(text) <= limit:
        return text
    return text[:limit] + f"\n… ({len(text) - limit:,} more characters not shown)"


class _AutoHide:
    """Scroll callback that shows its scrollbar only while the content overflows.

    Tk calls this from inside redraw, so it stays trivial and never touches the geometry
    manager directly: a change of state is applied once, from an idle callback, and a flip
    that reverts itself before the idle callback runs costs nothing.
    """

    def __init__(self, bar: ttk.Scrollbar, row: int, column: int, sticky: str) -> None:
        self.bar = bar
        self.grid_opts = {"row": row, "column": column, "sticky": sticky}
        self.shown = False
        self.want = False
        self.job: Optional[str] = None

    def __call__(self, first: str, last: str) -> None:
        self.bar.set(first, last)
        want = float(first) > 0.0 or float(last) < 1.0
        if want == self.want:
            return
        self.want = want
        if self.job is None:
            self.job = self.bar.after_idle(self._apply)

    def _apply(self) -> None:
        self.job = None
        if self.want == self.shown:
            return
        self.shown = self.want
        if self.shown:
            self.bar.grid(**self.grid_opts)
        else:
            self.bar.grid_remove()


class _CellTip:
    """One shared tooltip window: appears after a short hover, hides on any move to another cell."""

    def __init__(self, root: tk.Misc) -> None:
        self.root = root
        self.win: Optional[tk.Toplevel] = None
        self.label: Optional[tk.Label] = None
        self.job: Optional[str] = None
        self.key: Any = None

    def hide(self) -> None:
        if self.job is not None:
            self.root.after_cancel(self.job)
            self.job = None
        if self.win is not None and self.win.winfo_viewable():
            self.win.withdraw()
        self.key = None

    def schedule(self, key: Any, text: str, x: int, y: int, bg: str, fg: str) -> None:
        if key == self.key:
            return  # still on the same cell: already pending or showing
        self.hide()
        self.key = key
        self.job = self.root.after(TIP_DELAY_MS, lambda: self._show(text, x, y, bg, fg))

    def _show(self, text: str, x: int, y: int, bg: str, fg: str) -> None:
        self.job = None
        if self.win is None:
            self.win = tk.Toplevel(self.root)
            self.win.withdraw()
            self.win.overrideredirect(True)
            try:
                self.win.attributes("-topmost", True)
            except tk.TclError:
                pass
            self.label = tk.Label(self.win, justify="left", wraplength=640, padx=8, pady=4, borderwidth=1, relief="solid")
            self.label.pack()
        assert self.label is not None
        self.label.configure(text=text, background=bg, foreground=fg)
        self.win.update_idletasks()
        w, h = self.win.winfo_reqwidth(), self.win.winfo_reqheight()
        screen_w, screen_h = self.win.winfo_screenwidth(), self.win.winfo_screenheight()
        px = max(0, min(x + 14, screen_w - w - 4))
        py = y + 20 if y + 20 + h <= screen_h else max(0, y - h - 8)
        self.win.geometry(f"+{px}+{py}")
        self.win.deiconify()
        self.win.lift()


def make_scrolled(parent: tk.Widget, factory: Any, *, x: bool = False, y: bool = True, **kwargs: Any) -> tuple[Any, ttk.Frame]:
    frame = ttk.Frame(parent)
    widget = factory(frame, **kwargs)
    widget.grid(row=0, column=0, sticky="nsew")
    if y:
        yscroll = ttk.Scrollbar(frame, orient="vertical", command=widget.yview)
        widget.configure(yscrollcommand=_AutoHide(yscroll, 0, 1, "ns"))
    if x:
        xscroll = ttk.Scrollbar(frame, orient="horizontal", command=widget.xview)
        widget.configure(xscrollcommand=_AutoHide(xscroll, 1, 0, "ew"))
    frame.rowconfigure(0, weight=1)
    frame.columnconfigure(0, weight=1)
    return widget, frame


def make_toolbar(parent: tk.Widget) -> ttk.Frame:
    row = ttk.Frame(parent)
    row.pack(fill="x")
    return row


def progress_states_from_sse_obj(obj: Any) -> Optional[list[str]]:
    if not isinstance(obj, dict):
        return None
    payload: Any = obj
    channel = obj.get("channel")
    if channel is not None and channel != "progress":
        return None
    if channel == "progress" and isinstance(obj.get("data"), dict):
        payload = obj["data"]
    states = payload.get("states") if isinstance(payload, dict) else None
    if not isinstance(states, list):
        return None
    names: list[str] = []
    for item in states:
        if isinstance(item, dict):
            names.append(str(item.get("state") or item.get("status") or ""))
        else:
            names.append(str(item))
    return names


class ProgressSse:
    """Keep one /sse/all?channels=progress stream open and parse snapshots."""

    def __init__(self, host: str, port: int) -> None:
        self.host = host
        self.port = port
        self.conn: Optional[http.client.HTTPConnection] = None
        self.resp: Optional[http.client.HTTPResponse] = None
        self.buf = ""
        self.connected = False
        self.last_states: Optional[list[str]] = None

    def close(self) -> None:
        try:
            if self.conn is not None:
                self.conn.close()
        except OSError:
            pass
        self.conn = None
        self.resp = None

    def _connect(self) -> None:
        self.close()
        conn = http.client.HTTPConnection(self.host, self.port, timeout=2.0)
        conn.request(
            "GET",
            "/sse/all?channels=progress",
            headers={"Accept": "text/event-stream", "Cache-Control": "no-cache"},
        )
        self.resp = conn.getresponse()
        self.conn = conn
        if self.resp.status == 200:
            self.connected = True

    def pump(self) -> None:
        if self.resp is None:
            try:
                self._connect()
            except (OSError, http.client.HTTPException, TimeoutError):
                return
        assert self.resp is not None
        try:
            chunk = self.resp.read(4096)
        except socket.timeout:
            return
        except (OSError, http.client.HTTPException, TimeoutError):
            self.close()
            return
        if not chunk:
            return
        self.buf += chunk.decode("utf-8", errors="replace")
        while True:
            split = re.split(r"\r?\n\r?\n", self.buf, maxsplit=1)
            if len(split) < 2:
                break
            block, self.buf = split
            if ": connected" in block or block.strip() == ": connected":
                self.connected = True
            data_lines = [
                line[5:].lstrip() for line in block.splitlines() if line.startswith("data:")
            ]
            if not data_lines:
                continue
            try:
                obj = json.loads("\n".join(data_lines))
            except json.JSONDecodeError:
                continue
            states = progress_states_from_sse_obj(obj)
            if states is not None:
                self.connected = True
                self.last_states = states


DRIVE_REMOVABLE = 2
DRIVE_FIXED = 3
DRIVE_REMOTE = 4
DRIVE_CDROM = 5
FOF_ALLOWUNDO = 0x40
FOF_NOCONFIRMATION = 0x10
FOF_WANTNUKEWARNING = 0x4000  # warn when Windows will permanently destroy instead of recycle
AUTO_OPEN_EXTS = frozenset(
    {
        ".jpg", ".jpeg", ".jpe", ".jfif", ".png", ".gif", ".webp", ".tif", ".tiff", ".bmp",
        ".heic", ".heif", ".avif", ".dng", ".cr2", ".cr3", ".nef", ".arw", ".rw2", ".orf",
        ".raf", ".sr2", ".pef", ".raw", ".mp4", ".m4v", ".mov", ".avi", ".mkv", ".webm",
        ".mpg", ".mpeg", ".3gp",
    }
)
PREVIEW_FORMATS = ("JPEG", "PNG", "GIF", "WEBP", "TIFF", "BMP", "ICO", "PPM", "MPO", "JPEG2000")


def explorer_exe() -> str:
    return str(Path(os.environ.get("SystemRoot") or r"C:\Windows") / "explorer.exe")


def drive_may_skip_recycle(path: str) -> bool:
    """True when Windows often permanently deletes instead of recycling (network, USB, unknown)."""
    native = os.path.abspath(path)
    if native.startswith("\\\\") or native.startswith("//"):
        return True
    if os.name != "nt" or ctypes is None:
        return False
    root = os.path.splitdrive(native)[0]
    if not root:
        return True
    drive = root if root.endswith("\\") else root + "\\"
    try:
        kind = int(ctypes.windll.kernel32.GetDriveTypeW(drive))
    except (AttributeError, ValueError, OSError):
        return True
    return kind != DRIVE_FIXED


def recycle_may_be_permanent(paths: list[str]) -> bool:
    return any(drive_may_skip_recycle(p) for p in paths)


def recycle_candidates(
    results: dict[str, FileResult],
    paths: list[str],
    *,
    must_exist: bool = True,
) -> tuple[list[str], list[str], list[str]]:
    """Split requested deletes into (safe_to_recycle, library_copies, last_remaining_copies).

    Library-listed files stay. A file also stays when every local match is in the same delete
    set and there is no remote match — otherwise two evaluated copies of one photo would
    recycle each other and leave zero copies.
    """
    existing: list[str] = []
    for path in paths:
        result = results.get(path)
        if result is None:
            continue
        if must_exist and not os.path.exists(path):
            continue
        existing.append(path)
    library = [p for p in existing if results[p].listed_self]
    candidates = [p for p in existing if not results[p].listed_self]
    safe: list[str] = []
    last_remaining: list[str] = []
    for path in candidates:
        if _has_kept_copy(results[path], candidates):
            safe.append(path)
        else:
            last_remaining.append(path)
    return safe, library, last_remaining


def _has_kept_copy(result: FileResult, deleting: list[str]) -> bool:
    if result.remote_matches:
        return True
    for match in result.matches:
        if any(same_file(match, doomed) for doomed in deleting):
            continue
        return True
    return False


def recycle_files(paths: list[str], *, hwnd: Any = None) -> tuple[bool, str]:
    if not paths:
        return True, ""
    if ctypes is None:
        return False, "Recycle Bin is unavailable on this Python build."
    FO_DELETE = 3

    class SHFILEOPSTRUCTW(ctypes.Structure):
        _fields_ = [
            ("hwnd", wintypes.HWND),
            ("wFunc", wintypes.UINT),
            ("pFrom", wintypes.LPCWSTR),
            ("pTo", wintypes.LPCWSTR),
            ("fFlags", wintypes.USHORT),
            ("fAnyOperationsAborted", wintypes.BOOL),
            ("hNameMappings", wintypes.LPVOID),
            ("lpszProgressTitle", wintypes.LPCWSTR),
        ]

    joined = "\0".join(paths) + "\0\0"
    from_buf = ctypes.create_unicode_buffer(joined)
    op = SHFILEOPSTRUCTW()
    op.hwnd = hwnd
    op.wFunc = FO_DELETE
    op.pFrom = ctypes.cast(from_buf, wintypes.LPCWSTR)
    op.pTo = None
    # WANTNUKEWARNING partially overrides NOCONFIRMATION when Windows will destroy, not recycle.
    # SILENT is omitted so that warning can appear. ALLOWUNDO still requests the Recycle Bin.
    op.fFlags = FOF_ALLOWUNDO | FOF_NOCONFIRMATION | FOF_WANTNUKEWARNING
    op.fAnyOperationsAborted = False
    op.hNameMappings = None
    op.lpszProgressTitle = None
    result = ctypes.windll.shell32.SHFileOperationW(ctypes.byref(op))
    if result != 0 or op.fAnyOperationsAborted:
        return False, f"Recycle Bin returned {result}"
    return True, ""


def should_skip_file(path: Path) -> bool:
    return path.name.lower() in SKIP_FILE_NAMES


def iter_files_from_root(root: Path):
    if root.is_file():
        if not should_skip_file(root):
            try:
                yield str(root.resolve())
            except OSError:
                return
        return
    if not root.is_dir():
        return
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [d for d in dirnames if d.lower() not in SKIP_DIR_NAMES]
        for name in filenames:
            path = Path(dirpath) / name
            if should_skip_file(path):
                continue
            try:
                if path.is_file():
                    yield str(path.resolve())
            except OSError:
                continue


def collect_files_from_root(root: Path) -> list[str]:
    return list(iter_files_from_root(root))


def argv_char_len(argv: list[str]) -> int:
    return sum(len(a) + 1 for a in argv)


def batch_paths(
    prefix: list[str],
    paths: list[str],
    max_items: Optional[int] = None,
) -> list[list[str]]:
    batches: list[list[str]] = []
    current: list[str] = []
    for path in paths:
        trial = prefix + current + [path]
        over_chars = current and argv_char_len(trial) > CMD_CHAR_LIMIT
        over_count = bool(max_items and current and len(current) >= max_items)
        if over_chars or over_count:
            batches.append(current)
            current = [path]
        else:
            current.append(path)
    if current:
        batches.append(current)
    return batches


@dataclass
class FileResult:
    path: str
    status: str = STATUS_PENDING
    exit_code: Optional[int] = None
    elapsed: Optional[float] = None
    matches: list[str] = field(default_factory=list)
    hashes: dict[str, Optional[str]] = field(default_factory=dict)
    info_stdout: str = ""
    info_stderr: str = ""
    list_stdout: str = ""
    list_stderr: str = ""
    command: str = ""
    error: str = ""
    exists: bool = True
    listed_self: bool = False
    # Optional remote server. `status` stays the overall status (filters, counts and delete use it);
    # these hold the per-server parts. remote_status is empty when no remote server was in play.
    local_status: str = ""
    remote_status: str = ""
    remote_matches: list[str] = field(default_factory=list)
    remote_exit_code: Optional[int] = None
    remote_list_stdout: str = ""
    remote_list_stderr: str = ""
    remote_command: str = ""
    remote_error: str = ""
    # The exact check: which matches are byte-identical to this file, and for the others, why not.
    exact_matches: list[str] = field(default_factory=list)  # subset of `matches`
    remote_exact_matches: list[str] = field(default_factory=list)  # subset of `remote_matches`
    match_notes: dict[str, str] = field(default_factory=dict)  # local match path -> "exact: ..." / "visual only: ..."
    remote_match_notes: dict[str, str] = field(default_factory=dict)
    exact_log: str = ""
    query_mode: str = ""
    where_clause: str = ""

    @property
    def name(self) -> str:
        return os.path.basename(self.path)

    @property
    def parent(self) -> str:
        return os.path.dirname(self.path)

    @property
    def total_matches(self) -> int:
        return len(self.matches) + len(self.remote_matches)

    @property
    def any_match(self) -> bool:
        return bool(self.matches or self.remote_matches)

    def categories(self) -> set[str]:
        """Which of the four 'delete all matched' groups this file belongs to (see DELETE_CATEGORIES)."""
        if self.status != STATUS_MATCH:
            return set()
        found: set[str] = set()
        if self.exact_matches:
            found.add("local_exact")
        elif self.matches:
            found.add("local_visual")
        if self.remote_exact_matches:
            found.add("remote_exact")
        elif self.remote_matches:
            found.add("remote_visual")
        return found


def status_text(result: FileResult) -> str:
    """What the Status column shows: this server's result ("exact match", "visual match", "no match"...),
    or "local / remote" when a remote server was used. The overall status (match) never shows on its own."""
    if result.status == STATUS_DELETED:
        return result.status
    local = result.local_status or result.status
    return f"{local} / {result.remote_status}" if result.remote_status else local


class KeepOrDeleteApp:
    def __init__(self, root: tk.Tk) -> None:
        self.root = root
        self.root.title("Keep or Delete with PhotoStructure")
        self.root.geometry("1200x720")
        self.root.minsize(820, 520)
        self.ui_queue: queue.Queue[tuple[str, Any]] = queue.Queue()
        self.cancel_event = threading.Event()
        self.worker: Optional[threading.Thread] = None
        self.busy = False
        self.roots: list[str] = []
        self.results: dict[str, FileResult] = {}
        self.order: list[str] = []
        self.filter_var = tk.StringVar(value=FILTER_ALL)
        self.mode_var = tk.StringVar(value=MODE_ROTATED)
        self.library_wait_var = tk.BooleanVar(value=True)
        self.stop_on_close_var = tk.BooleanVar(value=True)
        self.log_visible = tk.BooleanVar(value=False)
        self.detail_visible = tk.BooleanVar(value=False)
        self.status_var = tk.StringVar(value="Add files or a folder, then Ask PhotoStructure.")
        self.summary_var = tk.StringVar(value="0 files · 0 with a match · 0 with no match · 0 error")
        self.log_lines: deque[str] = deque(maxlen=LOG_MAX_LINES)
        self.selected_path: Optional[str] = None
        self.row_ids: dict[str, str] = {}  # tree iid -> path
        self.path_iid: dict[str, str] = {}  # path -> tree iid, for visible rows only
        self._iid_seq = 0
        self.counts: Counter[str] = Counter()  # status -> number of results
        self.category_counts: Counter[str] = Counter()  # DELETE_CATEGORIES key -> number of files
        self._hash_cache: dict[str, tuple[int, int, str]] = {}  # path -> (size, mtime_ns, sha256)
        self.match_tip_text: dict[str, str] = {}  # matches-tree iid -> why it is exact / visual only
        self.delete_buttons: dict[str, ttk.Button] = {}
        self.sort_column = "status"
        self.sort_reverse = False
        self.ps_running = False
        self.ps_starting = False
        self.ps_version = ""
        self._ps_state_at = 0.0
        self.update_available = False
        self.update_prompt = threading.Event()
        self.update_prompt_yes = False
        self._boot_lock = threading.Lock()
        self._boot_thread: Optional[threading.Thread] = None
        self._boot_ready = threading.Event()
        self._boot_started_ps = False
        self._exclude_scanned = False
        self._exclude_text = ""
        self._preview_photo: Any = None
        self._preview_seq = 0
        self._preview_path: Optional[str] = None
        self._preview_resize_job: Optional[str] = None
        self._preview_size: tuple[int, int] = (0, 0)
        self._theme = "light"
        self._pending_theme: Optional[str] = None
        self._theme_job: Optional[str] = None
        self._preview_src: Optional[tuple[str, Any]] = None  # (path, decoded ~1600px image)
        self._preview_shown = False
        self._detail_shown = False
        self._tree_font: Optional[tkfont.Font] = None
        self._preview_wrap = 0
        self._tip = _CellTip(self.root)
        self._detail_layout: Optional[tuple[bool, bool, bool]] = None  # (preview, text, matches)
        self.options_menu: Optional[tk.Menu] = None
        self._cursor_cache: dict[Any, str] = {}
        self._btn_state: Optional[tuple[Any, ...]] = None
        self._page = "files"
        self._result_tab_enabled = False
        self._step_tabs: dict[str, tuple[ttk.Frame, ttk.Label, tk.Frame]] = {}
        self._built = False
        self.bench_enabled = os.environ.get("KOD_BENCH") == "1"
        self.log: Optional[tk.Text] = None
        self.log_win: Optional[tk.Toplevel] = None
        self.raw_text: Optional[tk.Text] = None
        self.raw_win: Optional[tk.Toplevel] = None
        self.summary_text: Optional[tk.Text] = None
        # Optional remote server (ssh + docker exec). Benchmarks always start without one.
        self.remote = RemoteConfig() if self.bench_enabled else RemoteConfig.from_dict(load_settings().get("remote"))
        self._run_remote: Optional[RemoteConfig] = None  # snapshot used by the run in progress
        self.remote_prompt = threading.Event()
        self.remote_prompt_yes = False
        self._remote_state: tuple[str, str] = ("unchecked", "")
        self._remote_checking = False
        self._remote_win: Optional[tk.Toplevel] = None
        self._remote_test_label: Optional[ttk.Label] = None
        self._remote_widgets: dict[str, Any] = {}
        self._offer_signin = False  # after Save: offer the one-time sign-in if the server needs it
        self.match_remote: set[str] = set()  # iids in the matches tree that live on the remote server
        self._dot_kinds: dict[Any, str] = {}  # status dot label -> "on" | "warn" | "off"
        self._style()
        self._build()
        self.root.protocol("WM_DELETE_WINDOW", self.on_close)
        self.root.bind("<Control-l>", self._toggle_log_shortcut)
        self.root.after(100, self._drain_queue)
        if not self.bench_enabled:
            self.root.after(200, self._poll_photostructure_state)
            self._start_theme_listener()

    def _theme_colors(self) -> tuple[str, str]:
        if self._theme == "dark":
            return "#1c1c1c", "#fafafa"
        return "#fafafa", "#1c1c1c"

    def _style(self) -> None:
        theme = "light"
        if darkdetect is not None:
            detected = darkdetect.theme()
            if detected:
                theme = detected.lower()
        self._apply_theme(theme)

    def _start_theme_listener(self) -> None:
        if darkdetect is None:
            return

        def on_theme(theme: str) -> None:
            self.ui_queue.put(("theme", (theme or "").lower()))

        threading.Thread(target=darkdetect.listener, args=(on_theme,), daemon=True).start()

    def _apply_theme(self, theme: str) -> None:
        name = (theme or "light").lower()
        if name not in {"dark", "light"}:
            return
        if name == self._theme and self._built:
            return
        self._ensure_sv_theme()
        if sv_ttk is not None:
            if sv_ttk.get_theme() != name:
                sv_ttk.set_theme(name)
        elif name != self._theme:
            style = ttk.Style(self.root)
            if "clam" in style.theme_names():
                style.theme_use("clam")
        self._theme = name
        bg, fg = self._theme_colors()
        selected_bg = "#292929" if name == "dark" else "#cce8ff"
        trough = "#2b2b2b" if name == "dark" else "#e5e5e5"
        self.root.configure(background=bg)
        style = ttk.Style(self.root)
        style.configure("TFrame", background=bg)
        style.configure("TLabel", background=bg, foreground=fg)
        style.configure("TCheckbutton", background=bg, foreground=fg)
        style.configure("TLabelframe", background=bg)
        style.configure("TLabelframe.Label", background=bg, foreground=fg)
        style.configure("TCombobox", foreground=fg, fieldbackground=bg, background=bg)
        style.map("TCombobox", foreground=[("readonly", fg), ("disabled", "#757575")])
        # The text caret: some Sun Valley builds leave it black, which is invisible on the dark theme.
        for entry_style in ("TEntry", "TCombobox", "TSpinbox"):
            style.configure(entry_style, insertcolor=fg)
        style.configure("Treeview", background=bg, foreground=fg, fieldbackground=bg)
        style.map("Treeview", background=[("selected", selected_bg)], foreground=[("selected", fg)])
        style.configure("Heading", background=bg, foreground=fg)
        style.configure("Treeview.Heading", background=bg, foreground=fg)
        style.map("Heading", foreground=[("active", fg), ("pressed", fg)])
        style.configure("Roots.Treeview", background=bg, foreground=fg, fieldbackground=bg)
        style.layout("Roots.Treeview.Heading", [])
        style.configure("Warn.TFrame", background="#fff3cd")
        style.configure("Warn.TLabel", background="#fff3cd", foreground="#6b4f00")
        style.configure("Preview.TFrame", background="#1e1e1e")
        style.configure("Preview.TLabel", background="#1e1e1e", foreground="#c8c8c8")
        bar = "#57c8ff" if name == "dark" else "#005fb8"
        self._style_progressbar(style, trough, bar)
        apply_theme_to_titlebar(self.root)
        for text in (self.summary_text, self.log, self.raw_text):
            if text is not None:
                self._style_text(text)
        for win in (self.log_win, self.raw_win):
            if win is not None:
                self._theme_window(win)
        self._style_menu()
        self.root.after_idle(self._style_menu)  # after the theme's own handler has run
        for dot, kind in self._dot_kinds.items():
            self._set_dot(dot, kind)
        if self._built:
            self._sync_nav()

    def _ensure_sv_theme(self) -> None:
        if getattr(self.root, "_sv_ttk_loaded", False):
            return
        if SV_GIF_TCL.is_file():
            self.root.tk.call("source", str(SV_GIF_TCL))
            self.root._sv_ttk_loaded = True  # type: ignore[attr-defined]

    def _style_progressbar(self, style: ttk.Style, trough: str, bar: str) -> None:
        for element, source in (
            ("Dark.Progressbar.trough", "clam"),
            ("Dark.Progressbar.pbar", "clam"),
        ):
            try:
                style.element_create(element, "from", source)
            except tk.TclError:
                pass
        style.layout(
            "Dark.Horizontal.TProgressbar",
            [
                (
                    "Dark.Progressbar.trough",
                    {
                        "sticky": "nswe",
                        "children": [("Dark.Progressbar.pbar", {"side": "left", "sticky": "ns"})],
                    },
                )
            ],
        )
        style.configure(
            "Dark.Horizontal.TProgressbar",
            troughcolor=trough,
            background=bar,
            lightcolor=trough,
            darkcolor=bar,
            bordercolor=trough,
            thickness=6,
        )

    def _dot_color(self, kind: str) -> str:
        return {"on": "#3fb950" if self._theme == "dark" else "#1a7f37", "warn": "#d29922", "off": "#8b8b8b"}[kind]

    def _hint_color(self) -> str:
        return "#9a9a9a" if self._theme == "dark" else "#6e6e6e"

    def _set_dot(self, label: ttk.Label, kind: str) -> None:
        """Colour a status dot. The widget option is used on purpose: Sun Valley ignores the
        foreground of a ttk style on labels, but honours the widget's own foreground."""
        self._dot_kinds[label] = kind
        label.configure(foreground=self._dot_color(kind))

    def _style_menu(self) -> None:
        """Colour the Options popup like the rest of the theme.

        Sun Valley recolours Tk menus itself everywhere except Windows and macOS, so on Windows the
        popup would stay a light native menu in dark mode. These values mirror what the theme uses.
        """
        menu = self.options_menu
        if menu is None:
            return
        fg = self._theme_colors()[1]
        menu.configure(
            background="#292929" if self._theme == "dark" else "#e7e7e7",
            foreground=fg,
            activebackground="#2f60d8",
            activeforeground="#ffffff",
            selectcolor=fg,
            disabledforeground="#8b8b8b",
            relief="solid",
            borderwidth=1,
            activeborderwidth=0,
        )

    def _open_options_menu(self) -> None:
        menu, btn = self.options_menu, self.options_btn
        if menu is None:
            return
        menu.update_idletasks()
        x = max(0, btn.winfo_rootx() + btn.winfo_width() - menu.winfo_reqwidth())
        try:
            menu.tk_popup(x, btn.winfo_rooty() + btn.winfo_height())
        finally:
            menu.grab_release()

    def _theme_window(self, win: tk.Toplevel) -> None:
        win.configure(background=self._theme_colors()[0])
        try:
            apply_theme_to_titlebar(win)
        except Exception:
            pass

    def _style_text(self, widget: tk.Text) -> None:
        bg, fg = self._theme_colors()
        widget.configure(background=bg, foreground=fg, insertbackground=fg, relief="flat", borderwidth=0)

    def _build(self) -> None:
        body = ttk.Frame(self.root)
        body.pack(fill="both", expand=True)
        self._body = body
        body.columnconfigure(0, weight=1)
        body.rowconfigure(3, weight=1)

        # Row 0: one-line server bar. Rarely used settings live in the Options menu.
        top = ttk.Frame(body)
        top.grid(row=0, column=0, sticky="ew")
        header = ttk.Frame(top, padding=(8, 8, 8, 0))
        header.pack(fill="x")
        # Remote server bar: only packed while a remote server is enabled (see _apply_remote_ui).
        # Start/Stop/Update above keep applying to the local server only.
        self.remote_bar = ttk.Frame(top, padding=(8, 6, 8, 0))
        self.remote_dot = ttk.Label(self.remote_bar, text="●")
        self._set_dot(self.remote_dot, "off")
        self.remote_dot.pack(side="left")
        self.remote_label = ttk.Label(self.remote_bar, text="", anchor="w")
        self.remote_label.pack(side="left", padx=(4, 8))
        self.remote_open_btn = ttk.Button(self.remote_bar, text="Open remote", command=self.open_remote)
        self.remote_open_btn.pack(side="left")
        self.remote_signin_btn = ttk.Button(self.remote_bar, text="Set up sign-in…", command=self.signin_from_bar)
        self.ps_dot = ttk.Label(header, text="●")
        self._set_dot(self.ps_dot, "off")
        self.ps_dot.pack(side="left")
        self.ps_state_label = ttk.Label(header, text="Local: not connected", anchor="w")
        self.ps_state_label.pack(side="left", padx=(4, 8))
        self.open_local_btn = ttk.Button(header, text="Open local", command=self.open_local)
        self.open_local_btn.pack(side="left")
        self.update_btn = ttk.Button(header, text="Update", command=self.update_photostructure)
        self.update_btn.pack(side="left", padx=2)
        self.start_btn = ttk.Button(header, text="Start and open", command=self.start_and_open)
        self.start_btn.pack(side="left", padx=(2, 0), before=self.update_btn)
        self.options_btn = ttk.Button(header, text="Options ▾", command=self._open_options_menu)
        self.options_btn.pack(side="right")
        menu = tk.Menu(self.options_btn, tearoff=False)
        menu.add_command(label="Compare", state="disabled")
        menu.add_radiobutton(label=MODE_ROTATED, variable=self.mode_var, value=MODE_ROTATED)
        menu.add_radiobutton(label=MODE_EXACT, variable=self.mode_var, value=MODE_EXACT)
        menu.add_separator()
        menu.add_checkbutton(label="Sync library before asking", variable=self.library_wait_var)
        menu.add_checkbutton(label="Stop web server when closing this tool", variable=self.stop_on_close_var)
        menu.add_separator()
        menu.add_checkbutton(label="Show status log (Ctrl+L)", variable=self.log_visible, command=self._toggle_log)
        menu.add_separator()
        menu.add_command(label="Local PhotoStructure server", state="disabled")
        menu.add_command(label="Start", command=self.start_photostructure)
        menu.add_command(label="Stop", command=self.stop_photostructure)
        menu.add_command(label="Update", command=self.update_photostructure)
        menu.add_command(label="Open", command=self.open_local)
        menu.add_separator()
        menu.add_command(label="Remote server…", command=self.open_remote_dialog)
        menu.add_command(label="Check remote server now", command=self.check_remote_async)
        self.options_menu = menu
        self._style_menu()

        # Row 1: warning banner, one short line so it never needs re-wrapping on resize.
        self.exclude_frame = ttk.Frame(body, style="Warn.TFrame", padding=(10, 6))
        self.exclude_label = ttk.Label(
            self.exclude_frame, text="", style="Warn.TLabel", anchor="w", cursor="hand2"
        )
        self.exclude_label.pack(fill="x")
        self.exclude_label.bind("<Button-1>", self._open_activity)
        self.exclude_frame.bind("<Button-1>", self._open_activity)
        self.exclude_frame.grid(row=1, column=0, sticky="ew", padx=8, pady=(8, 0))
        self.exclude_frame.grid_remove()

        # Row 2: Select / Result as underline tabs (same background as the rest of the window).
        nav = ttk.Frame(body, padding=(8, 8, 8, 0))
        nav.grid(row=2, column=0, sticky="ew")
        self._add_step_tab(nav, "files", "Step 1: Select")
        self._add_step_tab(nav, "results", "Step 3: Result")

        # Row 3: two pages in one cell. Only the active page is mapped.
        pages = ttk.Frame(body)
        pages.grid(row=3, column=0, sticky="nsew", padx=8, pady=(4, 8))
        pages.columnconfigure(0, weight=1)
        pages.rowconfigure(0, weight=1)

        # ---- Files page
        files_page = ttk.Frame(pages)
        files_page.grid(row=0, column=0, sticky="nsew")
        files_page.columnconfigure(0, weight=1)
        files_page.rowconfigure(2, weight=1)
        picker = ttk.Frame(files_page)
        picker.grid(row=0, column=0, sticky="ew")
        ttk.Button(picker, text="Add folders", command=self.add_folders).pack(side="left")
        ttk.Button(picker, text="Add files", command=self.add_files).pack(side="left", padx=(6, 0))
        ttk.Button(picker, text="Remove selected", command=self.remove_root).pack(side="left", padx=6)
        self.ask_slot = ttk.Frame(picker)
        self.ask_slot.pack(side="left", padx=(6, 0))
        self.ask_btn = ttk.Button(
            self.ask_slot, text="Step 2: Ask PhotoStructure", width=ASK_BTN_CHARS, command=self.evaluate
        )
        self.ask_btn.pack(side="left")
        self.cancel_btn = ttk.Button(self.ask_slot, text="Cancel Ask", width=ASK_BTN_CHARS, command=self.cancel)
        ttk.Label(picker, textvariable=self.mode_var).pack(side="right")
        ttk.Label(picker, text="Compare:").pack(side="right", padx=(0, 4))
        ttk.Label(files_page, text="Selected roots; double-click to open").grid(
            row=1, column=0, sticky="w", pady=(8, 2)
        )
        self.roots_list, roots_frame = make_scrolled(
            files_page,
            ttk.Treeview,
            columns=("root",),
            show="headings",
            selectmode="extended",
            style="Roots.Treeview",
            x=True,
        )
        roots_frame.grid(row=2, column=0, sticky="nsew")
        self.roots_list.heading("root", text="")
        self.roots_list.column("#0", width=0, minwidth=0, stretch=False)
        self.roots_list.column("root", minwidth=100, stretch=True)
        self.roots_list.bind("<Double-1>", self.on_root_activate)
        self._bind_tree_hover(self.roots_list, {"#1"}, {"#1"})

        # ---- Results page
        results_page = ttk.Frame(pages)
        results_page.grid(row=0, column=0, sticky="nsew")
        results_page.columnconfigure(0, weight=1)
        results_page.rowconfigure(1, weight=1)
        bar = ttk.Frame(results_page)
        bar.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, 6))
        ttk.Label(bar, text="Filter:").pack(side="left", padx=(0, 4))
        self.filter_combo = ttk.Combobox(
            bar,
            textvariable=self.filter_var,
            values=self._filter_values(),
            state="readonly",
            width=20,
        )
        self.filter_combo.pack(side="left", padx=(0, 16))
        ttk.Label(bar, textvariable=self.summary_var).pack(side="left")
        ttk.Checkbutton(
            bar, text="Details", variable=self.detail_visible, command=self._toggle_detail
        ).pack(side="right")
        self.retry_errors_btn = ttk.Button(bar, text="Step 4: Retry files with errors", command=self.retry_errors)
        self.retry_errors_btn.pack(side="right", padx=(0, 8))
        self.ask_slot_results = ttk.Frame(bar)
        self.ask_slot_results.pack(side="right", padx=(0, 6))
        self.ask_btn_results = ttk.Button(
            self.ask_slot_results, text="Step 2: Ask PhotoStructure", width=ASK_BTN_CHARS, command=self.evaluate
        )
        self.ask_btn_results.pack(side="left")
        self.cancel_btn_results = ttk.Button(
            self.ask_slot_results, text="Cancel Ask", width=ASK_BTN_CHARS, command=self.cancel
        )
        cols = ("status", "name", "matches", "folder")
        self.tree, tree_frame = make_scrolled(
            results_page, ttk.Treeview, columns=cols, show="headings", selectmode="extended", height=8, x=True
        )
        tree_frame.grid(row=1, column=0, sticky="nsew")
        self.tree.heading("status", text="Status", command=lambda: self.sort_by("status"))
        self.tree.heading("name", text="File; double-click to open", command=lambda: self.sort_by("name"))
        self.tree.heading("matches", text="Matches", command=lambda: self.sort_by("matches"))
        self.tree.heading("folder", text="Folder; double-click to show in Explorer", command=lambda: self.sort_by("folder"))
        # No horizontal scrollbar: name and folder share the spare width and shrink to their minimums.
        self.tree.column("status", width=90, minwidth=70, stretch=False)
        self.tree.column("name", width=320, minwidth=120, stretch=True)
        self.tree.column("matches", width=80, minwidth=56, stretch=False, anchor="center")
        self.tree.column("folder", width=400, minwidth=120, stretch=True)
        self.tree.bind("<<TreeviewSelect>>", self.on_select_row)
        self.tree.bind("<Double-1>", self.on_result_click)
        self._bind_tree_hover(self.tree, {"#2", "#4"}, {"#2", "#4"})

        # Optional fixed-width details panel (no nested panedwindows to redistribute on resize).
        detail = ttk.Frame(results_page, width=DETAIL_PANEL_W, padding=(8, 0, 0, 0))
        detail.grid_propagate(False)
        detail.columnconfigure(0, weight=1)
        detail.rowconfigure(4, weight=1)
        self.detail_frame = detail
        head = ttk.Frame(detail)
        head.grid(row=0, column=0, sticky="ew", pady=(0, 4))
        self.detail_title = ttk.Label(head, text="Selected file")
        self.detail_title.pack(side="left")
        ttk.Button(head, text="Raw output…", command=self.open_raw_output).pack(side="right")
        self.preview_frame = ttk.Frame(detail, style="Preview.TFrame", height=160)
        self.preview_frame.pack_propagate(False)
        self.preview_label = ttk.Label(self.preview_frame, text="", style="Preview.TLabel", anchor="center")
        self.preview_label.pack(fill="both", expand=True)
        self.preview_frame.bind("<Configure>", self._on_preview_configure)
        self.preview_frame.grid(row=1, column=0, sticky="nsew", pady=(0, 6))
        self.summary_text, summary_frame = make_scrolled(detail, tk.Text, wrap="word", height=7, width=10)
        self._style_text(self.summary_text)
        self._summary_frame = summary_frame
        summary_frame.grid(row=2, column=0, sticky="nsew")
        self._match_label = ttk.Label(detail, text="Library matches")
        self._match_label.grid(row=3, column=0, sticky="w", pady=(8, 2))
        self.match_tree, match_frame = make_scrolled(
            detail,
            ttk.Treeview,
            columns=("kind", "file", "folder"),
            show="headings",
            selectmode="browse",
            height=6,
            x=True,
        )
        self._match_frame = match_frame
        match_frame.grid(row=4, column=0, sticky="nsew")
        self.match_tree.heading("kind", text="Match")
        self.match_tree.heading("file", text="File; double-click to open")
        self.match_tree.heading("folder", text="Folder; double-click to show")
        self.match_tree.column("kind", width=64, minwidth=56, stretch=False)
        self.match_tree.column("file", width=140, minwidth=80, stretch=True)
        self.match_tree.column("folder", width=160, minwidth=80, stretch=True)
        self.match_tree.bind("<Double-1>", self.on_match_click)
        self._bind_tree_hover(self.match_tree, {"#2", "#3"}, {"#2", "#3"}, tip_text=self._match_tip)
        self.match_paths: dict[str, str] = {}
        self._apply_detail_layout(False, True, False)
        detail.grid(row=1, column=1, sticky="nsew")
        detail.grid_remove()

        self._pages = {"files": files_page, "results": results_page}
        results_page.grid_remove()

        # Recycle actions sit on the Result page (exact first: those are the safe ones).
        footer = ttk.Frame(results_page, padding=(0, 8, 0, 0))
        footer.grid(row=2, column=0, columnspan=2, sticky="ew")
        footer.columnconfigure(1, weight=1)
        group = ttk.LabelFrame(footer, text="Send non-PhotoStructure files to the Recycle Bin (library copies stay)", padding=(8, 2, 8, 6))
        group.grid(row=0, column=0, sticky="nw")
        self.delete_buttons = {}
        for key, label, tip in DELETE_CATEGORIES:
            row, col = DELETE_GRID[key]
            button = ttk.Button(group, text=label, width=DELETE_BTN_CHARS, command=lambda k=key: self.delete_category(k))
            button.grid(row=row, column=col, padx=(6 if col else 0, 0), pady=(0 if row == 0 else 4, 0), sticky="ew")
            self._attach_tip(button, tip)
            self.delete_buttons[key] = button
        self.delete_selected_btn = ttk.Button(
            group, text="Highlighted only", command=self.delete_selected_matched
        )
        self.delete_selected_btn.grid(row=0, column=0, rowspan=2, sticky="nsew", padx=(0, 0), pady=0)
        self._attach_tip(
            self.delete_selected_btn,
            "Send the non-PhotoStructure files highlighted in the results table to the Recycle Bin. "
            "PhotoStructure library copies are kept.",
        )
        ttk.Label(footer, textvariable=self.status_var, width=1, anchor="nw").grid(
            row=0, column=1, sticky="new", padx=12, pady=(10, 0)
        )

        # Row 4: progress bar in a row of its own that is always present (never packed/unpacked).
        self.eval_progress = ttk.Progressbar(body, mode="determinate", style="Dark.Horizontal.TProgressbar")
        self.eval_progress.grid(row=4, column=0, sticky="ew", padx=8, pady=(6, 8))

        self._sync_nav()
        self._apply_remote_ui()
        self._update_action_buttons()
        self.filter_var.trace_add("write", lambda *_: self.refresh_table())
        self._built = True
        if not self.bench_enabled:
            self._ensure_boot_started()
            threading.Thread(target=self._queue_excluded_warning, daemon=True).start()
            if self.remote.ready():
                self.root.after(600, self.check_remote_async)

    def _add_step_tab(self, parent: ttk.Frame, name: str, text: str) -> None:
        cell = ttk.Frame(parent, padding=(12, 4, 12, 0))
        cell.pack(side="left")
        label = ttk.Label(cell, text=text, cursor="hand2")
        label.pack()
        bar = tk.Frame(cell, height=2, borderwidth=0, highlightthickness=0)
        bar.pack(fill="x", pady=(8, 0))
        for widget in (cell, label, bar):
            widget.bind("<Button-1>", lambda _e, n=name: self._on_step_click(n))
        self._step_tabs[name] = (cell, label, bar)

    def _on_step_click(self, name: str) -> None:
        if name == "results" and not self._result_tab_enabled:
            return
        self._show_page(name)

    def _show_page(self, name: str) -> None:
        if name == self._page:
            self._sync_nav()
            return
        self._tip.hide()
        self._pages[self._page].grid_remove()
        self._pages[name].grid()
        self._page = name
        self._sync_nav()

    def _sync_nav(self) -> None:
        if not self._step_tabs:
            return
        bg, fg = self._theme_colors()
        accent = "#57c8ff" if self._theme == "dark" else "#005fb8"
        muted = "#8a8a8a" if self._theme == "dark" else "#8a8a8a"
        for name, (_cell, label, bar) in self._step_tabs.items():
            enabled = name != "results" or self._result_tab_enabled
            on = name == self._page
            if not enabled:
                color = muted
            elif on:
                color = fg
            else:
                color = muted
            label.configure(foreground=color, cursor="hand2" if enabled else "arrow")
            bar.configure(background=accent if on else bg)

    # ------------------------------------------------------------------ remote server
    def _pending_result(self, path: str) -> FileResult:
        return FileResult(
            path=path,
            local_status=STATUS_PENDING,
            remote_status=STATUS_PENDING if self._run_remote is not None else "",
        )

    def _snapshot_remote(self) -> tuple[bool, Optional[RemoteConfig]]:
        """The remote settings for a run: (True, copy) or (True, None) when it is off. Returns
        (False, None) after telling the user when it is on but incomplete."""
        cfg = self.remote
        if not cfg.enabled:
            return True, None
        problem = cfg.problem()
        if problem:
            messagebox.showwarning(
                "Remote server",
                f"The remote server is turned on but can't be used:\n\n{problem}\n\n"
                "Fix it in Options > Remote server…, or turn it off.",
            )
            return False, None
        return True, RemoteConfig(**cfg.to_dict())

    def _ensure_remote_ready(self) -> bool:
        """Worker thread: confirm the remote server answers before hashing starts. When it doesn't,
        ask whether to continue with the local server only. Returns False to abort the run."""
        remote = self._run_remote
        if remote is None:
            return True
        self.ui_queue.put(("status", "Checking the remote server…"))
        result = check_remote(remote)
        if result.ok:
            self.ui_queue.put(("remote_ssh_ok", result.detail))
            return True
        self.ui_queue.put(("remote_state", ("login" if result.kind == "login" else "fail", result.detail)))
        if result.raw:
            self.ui_queue.put(("status", f"Remote server: {result.raw}"))
        self.remote_prompt.clear()
        self.remote_prompt_yes = False
        self.ui_queue.put(("ask_remote_failed", result.detail))
        while not self.remote_prompt.wait(timeout=0.2):
            if self.cancel_event.is_set():
                self.ui_queue.put(("status", "Cancelled."))
                return False
        if not self.remote_prompt_yes:
            self.ui_queue.put(("status", "Cancelled: the remote server could not be reached."))
            return False
        self._run_remote = None
        self.ui_queue.put(("status", "Continuing with the local server only."))
        return True

    def _apply_remote_ui(self) -> None:
        cfg = self.remote
        if cfg.enabled:
            if not self.remote_bar.winfo_manager():
                self.remote_bar.pack(fill="x")
            set_enabled(self.remote_open_btn, bool(cfg.normalized_url()) and cfg.web_problem() is None)
            self._set_remote_state(*self._remote_state)
        else:
            self.remote_bar.pack_forget()
        self.tree.heading("status", text="Local / Remote" if cfg.enabled else "Status")
        values = self._filter_values()  # the remote filters exist only while a remote server is on
        self.filter_combo.configure(values=values)
        if self.filter_var.get() not in values:
            self.filter_var.set(FILTER_ALL)
        for key in ("remote_exact", "remote_visual"):  # the remote delete actions only exist while a remote server is on
            if key in self.delete_buttons:
                self.delete_buttons[key].grid() if cfg.enabled else self.delete_buttons[key].grid_remove()

    def _set_remote_state(self, state: str, detail: str = "") -> None:
        self._remote_state = (state, detail)
        host = self.remote.ssh_target.split("@")[-1] or "remote"
        version = f"PhotoStructure {detail}" if detail else "connected"
        text, kind = {
            "unchecked": (f"Remote {host}: not checked yet", "off"),
            "checking": (f"Remote {host}: checking…", "warn"),
            "ok": (f"Remote {host}: connected · {version}", "on"),
            "web_down": (f"Remote {host}: connected · {version} · web page not reachable", "warn"),
            "login": (f"Remote {host}: needs a one-time sign-in", "warn"),
            "signin": (detail, "warn"),
            "fail": (f"Remote {host}: {detail}", "off"),
        }.get(state, (f"Remote {host}", "off"))
        self.remote_label.configure(text=text)
        self._set_dot(self.remote_dot, kind)
        if state == "login":
            if not self.remote_signin_btn.winfo_manager():
                self.remote_signin_btn.pack(side="right", padx=(0, 4))
        else:
            self.remote_signin_btn.pack_forget()

    def check_remote_async(self) -> None:
        cfg = self.remote
        if not cfg.enabled:
            messagebox.showinfo("Remote server", "Turn the remote server on first (Options > Remote server…).")
            return
        if self._remote_checking:
            return
        self._remote_checking = True
        self._set_remote_state("checking")

        def work() -> None:
            result = check_remote(cfg)
            if not result.ok:
                state = "login" if result.kind == "login" else "fail"
                self.ui_queue.put(("remote_state", (state, result.detail)))
                if result.raw:
                    self.ui_queue.put(("status", f"Remote server: {result.raw}"))
                return
            url = cfg.normalized_url()
            web_ok = True
            if url and cfg.web_problem() is None:
                web_ok = http_reachable(url)
            self.ui_queue.put(("remote_state", ("ok" if web_ok else "web_down", result.detail)))

        threading.Thread(target=work, daemon=True).start()

    def open_remote(self) -> None:
        cfg = self.remote
        url = cfg.normalized_url()
        if not url or cfg.web_problem():
            messagebox.showinfo("Remote server", "Set the remote web address in Options > Remote server….")
            return
        webbrowser.open(url)

    def _signin_report(self, message: str) -> None:
        if self._remote_test_label is not None:
            self._remote_test_label.configure(text=message)
        if self.remote.enabled:
            self._set_remote_state("signin", message)

    def start_signin(self, cfg: RemoteConfig) -> None:
        """One-time sign-in: a console window where the user types the server password; the app then
        installs its own key, remembers the server, and re-checks the connection by itself."""
        proc, error = start_signin_setup(cfg)
        if proc is None:
            self._signin_report(error)
            return
        self._signin_report("A window opened: enter the server's password there (typing stays hidden).")

        def poll() -> None:
            code = proc.poll()
            if code is None:
                self.root.after(500, poll)
                return
            if code != 0:
                self._signin_report("Sign-in setup didn't finish. Choose Set up sign-in to try again.")
                if self.remote.enabled:
                    self._set_remote_state("login")
                return
            self._signin_report("Signed in. Checking the connection…")
            threading.Thread(
                target=lambda: self.ui_queue.put(("signin_done", (cfg, check_remote(cfg)))), daemon=True
            ).start()

        self.root.after(500, poll)

    def start_signout(self, cfg: RemoteConfig) -> None:
        threading.Thread(
            target=lambda: self.ui_queue.put(("signout_done", (cfg, *remove_remote_key(cfg)))), daemon=True
        ).start()

    def _sync_signout_button(self) -> None:
        button = self._remote_widgets.get("buttons", {}).get("signout")
        if button is not None:
            set_enabled(button, app_key_path().exists())

    def signin_from_bar(self) -> None:
        self.start_signin(RemoteConfig(**{**self.remote.to_dict(), "enabled": True}))

    def _offer_signin_now(self) -> None:
        if messagebox.askyesno(
            "Remote server",
            "This server needs a one-time sign-in.\n\nSet it up now? A window opens where you type the "
            "server's password once. After that, no password or key file is needed.",
        ):
            self.signin_from_bar()

    def open_remote_dialog(self) -> None:
        if self._remote_win is not None:
            self._remote_win.lift()
            return
        win = tk.Toplevel(self.root)
        win.title("Remote PhotoStructure server")
        win.transient(self.root)
        win.resizable(False, False)
        win.geometry(f"+{self.root.winfo_rootx() + 80}+{self.root.winfo_rooty() + 60}")
        self._theme_window(win)
        self._remote_win = win
        cfg = self.remote
        enabled = tk.BooleanVar(value=cfg.enabled)
        names = ("web_url", "ssh_target", "container", "user", "ssh_port", "ssh_options", "docker_cmd", "command")
        values = {name: tk.StringVar(value=getattr(cfg, name)) for name in names}
        entries: dict[str, ttk.Entry] = {}
        hint_color = self._hint_color()
        frame = ttk.Frame(win, padding=14)
        frame.pack(fill="both", expand=True)
        frame.columnconfigure(1, weight=1)
        toggle = ttk.Checkbutton(frame, text="Also ask a remote PhotoStructure server", variable=enabled)
        toggle.grid(row=0, column=0, columnspan=2, sticky="w", pady=(0, 6))

        def add_rows(parent: ttk.Frame, first_row: int, rows: tuple[tuple[str, str, int, str], ...]) -> int:
            row = first_row
            for label, name, width, hint in rows:
                ttk.Label(parent, text=label).grid(row=row, column=0, sticky="w", padx=(0, 12), pady=(6, 0))
                entries[name] = ttk.Entry(parent, textvariable=values[name], width=width)
                entries[name].grid(row=row, column=1, sticky="w", pady=(6, 0))
                ttk.Label(parent, text=hint, foreground=hint_color, wraplength=500).grid(row=row + 1, column=1, sticky="w")
                row += 2
            return row

        row = add_rows(
            frame,
            1,
            (
                ("Web address", "web_url", 46, "What Open remote opens, e.g. http://192.168.1.20 or https://photos.example.ts.net:1787"),
                ("Server login", "ssh_target", 46, "Your login on that server: user@address, e.g. admin@192.168.1.20"),
                ("Container name", "container", 24, "The PhotoStructure container on that server"),
                ("Run as (optional)", "user", 14, "Usually empty. Some setups use a user id like 1000:1000."),
            ),
        )
        advanced_open = tk.BooleanVar(value=bool(cfg.ssh_port or cfg.ssh_options or cfg.docker_cmd != "docker" or cfg.command != "photostructure"))
        advanced_btn = ttk.Button(frame, text="", style="TButton")
        advanced_btn.grid(row=row, column=0, sticky="w", pady=(10, 0))
        advanced = ttk.Frame(frame)
        advanced.columnconfigure(1, weight=1)
        advanced.grid(row=row + 1, column=0, columnspan=2, sticky="ew")
        end = add_rows(
            advanced,
            0,
            (
                ("SSH port", "ssh_port", 8, "Only if the server doesn't use the standard port 22"),
                ("SSH options", "ssh_options", 46, "Extra ssh arguments for special setups, e.g. -J jump-host"),
                ("Docker command", "docker_cmd", 20, "docker, sudo docker, podman, or a full path like /usr/local/bin/docker"),
                ("PhotoStructure command", "command", 24, "Usually photostructure"),
            ),
        )
        preview = ttk.Label(advanced, text="", foreground=hint_color, wraplength=560, justify="left")
        preview.grid(row=end, column=0, columnspan=2, sticky="w", pady=(8, 0))

        def sync_advanced() -> None:
            if advanced_open.get():
                advanced.grid()
                advanced_btn.configure(text="Advanced ▾")
            else:
                advanced.grid_remove()
                advanced_btn.configure(text="Advanced ▸")

        def toggle_advanced() -> None:
            advanced_open.set(not advanced_open.get())
            sync_advanced()

        advanced_btn.configure(command=toggle_advanced)
        sync_advanced()
        row += 2
        ttk.Label(
            frame,
            text="First time? Choose Set up sign-in: a window asks for the server's password once. "
            "The app then signs in by itself, with no key files to manage.",
            foreground=hint_color,
            wraplength=580,
            justify="left",
        ).grid(row=row, column=0, columnspan=2, sticky="w", pady=(12, 0))
        result = ttk.Label(frame, text="", wraplength=580, justify="left")
        result.grid(row=row + 1, column=0, columnspan=2, sticky="w", pady=(6, 0))
        self._remote_test_label = result
        buttons = ttk.Frame(frame)
        buttons.grid(row=row + 2, column=0, columnspan=2, sticky="ew", pady=(12, 0))

        def collect() -> RemoteConfig:
            return RemoteConfig(enabled=bool(enabled.get()), **{n: values[n].get().strip() for n in names})

        def refresh_preview(*_: Any) -> None:
            candidate = collect()
            problem = candidate.problem()
            if problem:
                preview.configure(text=problem)
            else:
                shown = remote_argv(candidate, ["list", "--dump", "--where", "<sql>"])
                preview.configure(text="Runs: " + subprocess.list2cmdline(shown))

        def close() -> None:
            win.destroy()
            self._remote_win = None
            self._remote_test_label = None
            self._remote_widgets = {}

        def test() -> None:
            candidate = collect()
            candidate.enabled = True
            problem = candidate.problem()
            if problem:
                result.configure(text=problem)
                return
            result.configure(text="Testing…")
            threading.Thread(
                target=lambda: self.ui_queue.put(("remote_test", check_remote(candidate))), daemon=True
            ).start()

        def signin() -> None:
            candidate = collect()
            candidate.enabled = True
            problem = candidate.problem()
            if problem:
                result.configure(text=problem)
                return
            self.start_signin(candidate)

        def save() -> None:
            candidate = collect()
            candidate.web_url = candidate.normalized_url()
            problem = (candidate.problem() if candidate.enabled else None) or candidate.web_problem()
            if problem:
                result.configure(text=problem)
                return
            self.remote = candidate
            data = load_settings()
            data["remote"] = candidate.to_dict()
            error = save_settings(data)
            close()
            if error:
                messagebox.showwarning(
                    "Remote server", f"The settings could not be saved:\n{error}\n\nThey apply until you close this tool."
                )
            self._remote_state = ("unchecked", "")
            self._apply_remote_ui()
            if candidate.enabled:
                self._offer_signin = True
                self.check_remote_async()

        def signout() -> None:
            candidate = collect()
            candidate.enabled = True
            problem = candidate.problem()
            if problem:
                result.configure(text=problem)
                return
            if not app_key_path().exists():
                result.configure(text="Nothing to remove: this computer has no sign-in key yet.")
                return
            if not messagebox.askyesno(
                "Remove sign-in",
                f"Remove this computer's sign-in from {candidate.ssh_target}?\n\n"
                "The app can't use that server again until you set up sign-in once more.",
            ):
                return
            result.configure(text="Removing…")
            self.start_signout(candidate)

        signin_btn = ttk.Button(buttons, text="Set up sign-in…", command=signin)
        signin_btn.pack(side="left")
        signout_btn = ttk.Button(buttons, text="Remove sign-in…", command=signout)
        signout_btn.pack(side="left", padx=8)
        test_btn = ttk.Button(buttons, text="Test connection", command=test)
        test_btn.pack(side="left")
        cancel_btn = ttk.Button(buttons, text="Cancel", command=close)
        cancel_btn.pack(side="right")
        save_btn = ttk.Button(buttons, text="Save", command=save)
        save_btn.pack(side="right", padx=8)
        for var in values.values():
            var.trace_add("write", refresh_preview)
        refresh_preview()
        win.protocol("WM_DELETE_WINDOW", close)
        self._remote_widgets = {
            "entries": entries,
            "enabled": toggle,
            "advanced": advanced,
            "advanced_btn": advanced_btn,
            "preview": preview,
            "result": result,
            "buttons": {"signin": signin_btn, "signout": signout_btn, "test": test_btn, "save": save_btn, "cancel": cancel_btn},
        }
        self._sync_signout_button()

    # ------------------------------------------------------------------ exact check (file contents)
    def _attach_tip(self, widget: tk.Widget, text: str) -> None:
        def enter(event: Any) -> None:
            bg, fg = self._tip_colors()
            self._tip.schedule((str(widget),), text, event.x_root, event.y_root, bg, fg)

        widget.bind("<Enter>", enter, add="+")
        widget.bind("<Leave>", lambda _e: self._tip.hide(), add="+")
        widget.bind("<ButtonPress>", lambda _e: self._tip.hide(), add="+")

    def _match_tip(self, row: str, column: str) -> Optional[str]:
        return self.match_tip_text.get(row) if column == "#1" else None

    def _cached_sha(self, path: str, size: int, mtime_ns: int) -> Optional[str]:
        """SHA-256 of a local file, remembered per (size, mtime) so a file is read at most once per run."""
        hit = self._hash_cache.get(path)
        if hit is not None and hit[0] == size and hit[1] == mtime_ns:
            return hit[2]
        digest = sha256_file(path, self.cancel_event)
        if digest is not None:
            self._hash_cache[path] = (size, mtime_ns, digest)
        return digest

    def _verify_local(self, path: str, matches: list[str]) -> tuple[list[str], dict[str, str]]:
        """Which local library matches are byte-identical to `path`? Returns (exact paths, notes per match).

        Cheap first: a library file whose size differs can't be identical, so nothing is read for it, and
        `path` itself is only hashed once a candidate of the same size exists."""
        notes: dict[str, str] = {}
        try:
            src = os.stat(path)
        except OSError:
            return [], {m: "visual only: couldn't read the evaluated file" for m in matches}
        exact: list[str] = []
        src_sha: Optional[str] = None
        for m in matches:
            try:
                st = os.stat(m)
            except OSError:
                notes[m] = "visual only: library file not found on this computer"
                continue
            if st.st_size != src.st_size:
                notes[m] = f"visual only: different size ({fmt_size(src.st_size)} vs {fmt_size(st.st_size)})"
                continue
            if src_sha is None:
                src_sha = self._cached_sha(path, src.st_size, src.st_mtime_ns)
                if src_sha is None:
                    return [], {k: notes.get(k, "visual only: couldn't read the evaluated file") for k in matches}
            digest = self._cached_sha(m, st.st_size, st.st_mtime_ns)
            if digest is None:
                notes[m] = "visual only: couldn't read the library file"
            elif digest == src_sha:
                exact.append(m)
                notes[m] = "exact: identical file (SHA-256 matches)"
            else:
                notes[m] = "visual only: same size but different content"
        return exact, notes

    def _remote_run_paths(self, remote: RemoteConfig, command: list[str], paths: list[str]) -> tuple[str, str, int]:
        """Run `command <paths...>` inside the remote container, in batches that stay under the command limit."""
        budget = CMD_CHAR_LIMIT - argv_char_len(remote_argv(remote, command, raw=True))
        batches: list[list[str]] = []
        current: list[str] = []
        used = 0
        for p in paths:
            cost = len(shlex.quote(p)) + 1
            if current and used + cost > budget:
                batches.append(current)
                current, used = [], 0
            current.append(p)
            used += cost
        if current:
            batches.append(current)
        outs: list[str] = []
        errs: list[str] = []
        worst = 0
        for batch in batches:
            if self.cancel_event.is_set():
                break
            code, out, err = self._run_cmd(remote_argv(remote, command + batch, raw=True))
            outs.append(out)
            errs.append(err)
            if code != 0:
                worst = code
        return "\n".join(outs), "\n".join(errs), worst

    def _verify_remote(
        self, remote: RemoteConfig, items: list[tuple[str, list[str]]]
    ) -> list[tuple[list[str], dict[str, str]]]:
        """Which remote library matches are byte-identical to the evaluated files? One entry per item.

        Two cheap steps keep the remote server from reading files it doesn't have to: one batched `stat`
        for sizes (a different size can't be identical), then one batched `sha256sum` for only the
        candidates whose size matches. Both run inside the container through docker exec."""
        stats: dict[str, os.stat_result] = {}
        for path, _matches in items:
            try:
                stats[path] = os.stat(path)
            except OSError:
                pass
        unique = list(dict.fromkeys(m for _p, ms in items for m in ms))
        out, _err, _code = self._remote_run_paths(remote, ["stat", "-c", "%s %n"], unique)
        sizes = parse_stat_sizes(out)
        candidates: list[list[str]] = []
        notes_per_item: list[dict[str, str]] = []
        for path, ms in items:
            notes: dict[str, str] = {}
            cands: list[str] = []
            st = stats.get(path)
            for m in ms:
                size = sizes.get(m)
                if st is None:
                    notes[m] = "visual only: couldn't read the evaluated file"
                elif size is None and sizes:
                    notes[m] = "visual only: remote file not found"
                elif size is not None and size != st.st_size:
                    notes[m] = f"visual only: different size ({fmt_size(st.st_size)} vs {fmt_size(size)})"
                else:
                    cands.append(m)  # same size, or sizes unavailable (then the hash decides)
            candidates.append(cands)
            notes_per_item.append(notes)
        need = list(dict.fromkeys(m for cands in candidates for m in cands))
        shas: dict[str, str] = {}
        failure = ""
        if need and not self.cancel_event.is_set():
            out, err, code = self._remote_run_paths(remote, ["sha256sum"], need)
            shas = parse_sha256sum(out)
            if code != 0 and not shas:
                failure = first_line(err) or f"exit code {code}"
        results: list[tuple[list[str], dict[str, str]]] = []
        for (path, _ms), cands, notes in zip(items, candidates, notes_per_item):
            exact: list[str] = []
            src_sha: Optional[str] = None
            if cands:
                st = stats[path]
                src_sha = self._cached_sha(path, st.st_size, st.st_mtime_ns)
            for m in cands:
                digest = shas.get(m)
                if src_sha is None:
                    notes[m] = "visual only: couldn't read the evaluated file"
                elif digest is None:
                    notes[m] = "visual only: the remote server couldn't hash it" + (f" ({failure})" if failure else "")
                elif digest == src_sha:
                    exact.append(m)
                    notes[m] = "exact: identical file (SHA-256 matches)"
                else:
                    notes[m] = "visual only: same size but different content"
            results.append((exact, notes))
        return results

    def run_benchmark(self) -> None:
        """KOD_BENCH=1: fill the UI with fake results, time window resizes and a result flood."""
        import random

        rows = int(os.environ.get("KOD_BENCH_ROWS", "2000"))
        flood = int(os.environ.get("KOD_BENCH_FLOOD", "1000"))
        rnd = random.Random(1)

        def fake(i: int, status: Optional[str] = None) -> FileResult:
            st = status or rnd.choices(
                [STATUS_MATCH, STATUS_NO_MATCH, STATUS_ERROR, STATUS_PENDING], [30, 60, 5, 5]
            )[0]
            r = FileResult(path=f"C:/bench/folder{i % 40}/IMG_{i:05d}.jpg", status=st)
            if st == STATUS_MATCH:
                r.matches = [f"D:/library/2020/IMG_{i:05d}_{k}.jpg" for k in range(rnd.randint(1, 3))]
            r.info_stdout, r.list_stdout = "x" * 4000, "y" * 4000
            return r

        def resize_ms(widths: Any = range(900, 1500, 10)) -> float:
            self.root.update()
            started = time.perf_counter()
            for w in widths:
                self.root.geometry(f"{w}x760")
                self.root.update()
            return (time.perf_counter() - started) / len(widths) * 1000

        stalls: list[float] = []
        original_drain = KeepOrDeleteApp._drain_queue

        def timed_drain(app: "KeepOrDeleteApp") -> None:
            started = time.perf_counter()
            original_drain(app)
            stalls.append((time.perf_counter() - started) * 1000)

        KeepOrDeleteApp._drain_queue = timed_drain  # type: ignore[method-assign]

        items = [fake(i) for i in range(rows)]
        self.results = {r.path: r for r in items}
        self.order = [r.path for r in items]
        self._recount()
        self.refresh_table()
        self._update_summary()
        self.root.geometry("1200x760")
        self.root.update()
        out: dict[str, float] = {}
        self._show_page("files")
        out["files page"] = resize_ms()
        self._show_page("results")
        out["results page"] = resize_ms()
        first = next(p for p in self.order if self.results[p].status == STATUS_MATCH)
        self.tree.selection_set(self.path_iid[first])
        self.tree.focus(self.path_iid[first])
        self.detail_visible.set(True)
        self._toggle_detail()
        self.on_select_row()
        self.root.update()
        out["results page, details open"] = resize_ms()

        for p in list(self.results):
            self.results[p] = FileResult(path=p)
        self._recount()
        self.refresh_table()
        self._update_summary()
        self.root.update()
        stalls.clear()
        for i in range(flood):
            self.ui_queue.put(("result", fake(i, rnd.choice([STATUS_MATCH, STATUS_NO_MATCH]))))
        started = time.perf_counter()
        while not self.ui_queue.empty() and time.perf_counter() - started < 300:
            self.root.update()
            time.sleep(0.001)
        self.root.update()
        total = (time.perf_counter() - started) * 1000
        print(f"== KOD_BENCH rows={rows} flood={flood} (refactored)")
        for name, value in out.items():
            print(f"  resize step, {name:30s}: {value:8.1f} ms")
        print(
            f"  flood of {flood} results: total {total:8.0f} ms, "
            f"longest UI stall {max(stalls):8.1f} ms, drain calls {len(stalls)}",
            flush=True,
        )
        self.root.destroy()

    def on_close(self) -> None:
        running = http_ok(base_url())
        if self.stop_on_close_var.get():
            if running:
                try:
                    http_post(base_url() + "admin/shutdown", timeout=5)
                except (urllib.error.URLError, TimeoutError, OSError) as exc:
                    self.log_status(f"Shutdown request failed: {exc}")
        elif running:
            messagebox.showinfo(
                "PhotoStructure is still running",
                "PhotoStructure is still running. You can stop it from the webpage sidebar using Shut down.",
            )
        set_system_sleep_allowed(True)
        self.root.destroy()

    def _set_busy(self, busy: bool) -> None:
        self.busy = busy
        set_system_sleep_allowed(not busy)

    def log_status(self, message: str) -> None:
        self.status_var.set(message)
        self.log_lines.append(message)
        if self.log is not None:
            self.log.insert("end", message + "\n")
            self.log.see("end")

    def _toggle_log(self) -> None:
        if self.log_visible.get():
            self._open_log()
        else:
            self._close_log()

    def _toggle_log_shortcut(self, _event: Any = None) -> str:
        self.log_visible.set(not self.log_visible.get())
        self._toggle_log()
        return "break"

    def _open_log(self) -> None:
        if self.log_win is not None:
            self.log_win.lift()
            return
        win = tk.Toplevel(self.root)
        win.title("Status log")
        win.geometry("760x300")
        win.minsize(360, 160)
        win.bind("<Control-l>", self._toggle_log_shortcut)
        win.protocol("WM_DELETE_WINDOW", self._close_log)
        text, frame = make_scrolled(win, tk.Text, wrap="word", height=8)
        frame.pack(fill="both", expand=True, padx=4, pady=4)
        self._style_text(text)
        if self.log_lines:
            text.insert("1.0", "\n".join(self.log_lines) + "\n")
        text.see("end")
        self.log, self.log_win = text, win
        self._theme_window(win)

    def _close_log(self) -> None:
        if self.log_win is not None:
            self.log_win.destroy()
        self.log = None
        self.log_win = None
        self.log_visible.set(False)

    def _toggle_detail(self) -> None:
        if self.detail_visible.get():
            self._show_detail_pane()
            self.show_detail(self.selected_path)
        else:
            self._hide_detail_pane()

    def _show_detail_pane(self) -> None:
        if self._detail_shown:
            return
        self.detail_frame.grid()
        self._detail_shown = True

    def _hide_detail_pane(self) -> None:
        if not self._detail_shown:
            return
        self.detail_frame.grid_remove()
        self._detail_shown = False

    def _hide_eval_progress(self) -> None:
        self.eval_progress.stop()
        self.eval_progress.configure(mode="determinate", value=0)

    def _bounce_eval_progress(self) -> None:
        if str(self.eval_progress.cget("mode")) != "indeterminate":
            self.eval_progress.stop()
            self.eval_progress.configure(mode="indeterminate")
            self.eval_progress.start(PROGRESS_BOUNCE_MS)

    def _reset_eval_progress(self, total: int) -> None:
        self._bounce_eval_progress()
        self.eval_progress.configure(maximum=max(total, 1), value=0)

    def _queue_eval_progress(
        self, value: int, total: int, text: str, hashed: int = 0
    ) -> None:
        self.ui_queue.put(
            (
                "progress",
                {
                    "value": value,
                    "max": max(total, 1),
                    "text": text,
                    "hashed": hashed,
                },
            )
        )

    def _apply_eval_progress(self, payload: dict[str, Any]) -> None:
        text = str(payload.get("text") or "")
        if text:
            self.status_var.set(text)
        total = max(int(payload.get("max") or 1), 1)
        value = max(0, min(int(payload.get("value") or 0), total))
        hashed = max(0, int(payload.get("hashed") or 0))
        if hashed < min(INFO_BATCH_FILES, total):
            self._bounce_eval_progress()
            return
        self.eval_progress.stop()
        self.eval_progress.configure(mode="determinate", maximum=total, value=value)

    def _append_roots(self, added: list[str]) -> None:
        for path in added:
            if path not in self.roots:
                self.roots.append(path)
                self.roots_list.insert("", "end", values=(link_label(path),))
        self._fit_column(self.roots_list, "root", [link_label(r) for r in self.roots], 100, cap=900)

    def _ensure_boot_started(self) -> None:
        with self._boot_lock:
            if self._boot_thread is not None and self._boot_thread.is_alive():
                return
            if self._boot_ready.is_set() and http_ok(base_url()):
                return
            self._boot_ready.clear()
            self._boot_thread = threading.Thread(target=self._background_boot, daemon=True)
            self._boot_thread.start()

    def _start_photostructure_process(self) -> bool:
        argv = start_argv()
        if argv is None:
            self.ui_queue.put(("status", "PhotoStructure was not found. Use Update."))
            return False
        try:
            subprocess.Popen(argv, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, **popen_kwargs())
        except OSError as exc:
            self.ui_queue.put(("status", f"Could not start PhotoStructure: {exc}"))
            return False
        self._boot_started_ps = True
        self.ui_queue.put(("ps_starting", True))
        return True

    def _wait_until_healthy(self, cancel: Optional[threading.Event] = None) -> bool:
        health = base_url() + "api/health/checks"
        while True:
            if cancel is not None and cancel.is_set():
                return False
            if http_ok(health, timeout=3.0):
                return True
            time.sleep(0.5)

    def _background_boot(self) -> None:
        try:
            url = base_url()
            if not http_ok(url):
                self.ui_queue.put(("status", "Preparing PhotoStructure…"))
                self.ui_queue.put(("ps_starting", True))
                if not self._start_photostructure_process():
                    self.ui_queue.put(("ps_starting", False))
                    return
                if not self._wait_until_healthy():
                    self.ui_queue.put(("ps_starting", False))
                    return
            self.ui_queue.put(("status", "PhotoStructure is ready."))
            self._refresh_ps_state()
        except Exception as exc:
            self.ui_queue.put(("status", f"Could not prepare PhotoStructure: {exc}"))
        finally:
            self._boot_ready.set()

    def add_files(self) -> None:
        files = filedialog.askopenfilenames(title="Choose files")
        self._append_roots([os.path.abspath(p) for p in files])

    def add_folders(self) -> None:
        folder = filedialog.askdirectory(title="Choose folder")
        if folder:
            self._append_roots([os.path.abspath(folder)])

    def remove_root(self) -> None:
        children = list(self.roots_list.get_children())
        selected = set(self.roots_list.selection())
        indexes = [i for i, iid in enumerate(children) if iid in selected]
        indexes.reverse()
        for idx in indexes:
            self.roots_list.delete(children[idx])
            del self.roots[idx]
        self._fit_column(self.roots_list, "root", [link_label(r) for r in self.roots], 100, cap=900)

    def queued_files(self) -> list[str]:
        return self._scan_queued_files(report_progress=False)

    def _scan_queued_files(self, report_progress: bool = True) -> list[str]:
        seen: set[str] = set()
        files: list[str] = []
        started = time.monotonic()
        last_report = started
        announced = False
        if report_progress:
            self.ui_queue.put(("status", "Looking for files to evaluate…"))
        for root in self.roots:
            for path in iter_files_from_root(Path(root)):
                if self.cancel_event.is_set():
                    return files
                key = normalize_path(path)
                if key in seen:
                    continue
                seen.add(key)
                files.append(path)
                now = time.monotonic()
                if report_progress and now - started >= SCAN_PROGRESS_S and now - last_report >= SCAN_PROGRESS_S:
                    announced = True
                    last_report = now
                    message = f"Found {len(files)} file(s) so far…"
                    self.ui_queue.put(("status", message))
        if report_progress:
            if files:
                self.ui_queue.put(
                    ("status", f"Found {len(files)} file(s) to evaluate.")
                )
            elif announced:
                self.ui_queue.put(("status", "No files found in the selected roots."))
        return files

    def evaluate(self) -> None:
        if self.busy:
            messagebox.showinfo("Ask PhotoStructure", "A run is already in progress.")
            return
        if not self.roots:
            messagebox.showinfo("Ask PhotoStructure", "Add files or a folder first.")
            return
        resolved = resolve_photostructure()
        if resolved is None:
            self.log_status("PhotoStructure was not found. Use Update.")
            return
        mode = self.mode_var.get()
        wait_library = bool(self.library_wait_var.get())
        ok, remote = self._snapshot_remote()
        if not ok:
            return
        self._run_remote = remote
        self.cancel_event.clear()
        self.update_prompt.clear()
        self.update_prompt_yes = False
        self._set_busy(True)
        self._bounce_eval_progress()
        self.status_var.set("Looking for files to evaluate…")
        self._update_action_buttons()
        self.worker = threading.Thread(
            target=self._run_evaluate,
            args=(resolved, mode, wait_library),
            daemon=True,
        )
        self.worker.start()

    def cancel(self) -> None:
        if not self.busy:
            return
        self.cancel_event.set()
        self.ui_queue.put(("status", "Cancel requested…"))

    def _run_evaluate(self, resolved: ResolvedCmd, mode: str, wait_library: bool) -> None:
        finish = True
        try:
            files = self._scan_queued_files()
            if self.cancel_event.is_set():
                self.ui_queue.put(("status", "Cancelled."))
                return
            if not files:
                self.ui_queue.put(("no_files", None))
                finish = False
                return
            self.ui_queue.put(("files_ready", files))
            if self._software_update_available():
                self.update_prompt.clear()
                self.ui_queue.put(("ask_update_before_eval", None))
                while not self.update_prompt.wait(timeout=0.2):
                    if self.cancel_event.is_set():
                        self.ui_queue.put(("status", "Cancelled."))
                        return
                if self.update_prompt_yes:
                    if not self._install_update(stop_if_running=True):
                        self.ui_queue.put(("status", "Update did not finish; evaluation continues."))
                    resolved = resolve_photostructure() or resolved
            if wait_library:
                wait = self._wait_for_library(resolved)
                if wait == "failed":
                    self.ui_queue.put(("ask_failed", True))
                    finish = False
                    return
                if wait is not True:
                    return
            else:
                self._ensure_boot_started()
                boot = self._boot_thread
                if boot is not None:
                    while boot.is_alive():
                        if self.cancel_event.is_set():
                            self.ui_queue.put(("status", "Cancelled."))
                            return
                        boot.join(0.2)
                self._queue_excluded_warning()
            if self.cancel_event.is_set():
                self.ui_queue.put(("status", "Cancelled."))
                return
            if not self._ensure_remote_ready():
                return
            self.ui_queue.put(("status", f"Hashing {len(files)} file(s)…"))
            self._run_hash_check(resolved, files, mode)
        except Exception as exc:
            self.ui_queue.put(("status", f"Evaluation failed: {exc}"))
        finally:
            if finish:
                self.ui_queue.put(("done", None))

    def _wait_for_library(self, resolved: ResolvedCmd) -> Any:
        url = base_url()
        self._ensure_boot_started()
        boot = self._boot_thread
        if boot is not None:
            while boot.is_alive():
                if self.cancel_event.is_set():
                    self.ui_queue.put(("status", "Cancelled."))
                    return False
                boot.join(0.2)
        started_here = self._boot_started_ps
        if not http_ok(url):
            self.ui_queue.put(("status", "Starting PhotoStructure…"))
            if not self._start_photostructure_process():
                return False
            started_here = True
            if not self._wait_until_healthy(self.cancel_event):
                self.ui_queue.put(("status", "Cancelled."))
                return False
        if self.cancel_event.is_set():
            self.ui_queue.put(("status", "Cancelled."))
            return False
        self.ui_queue.put(("status", "PhotoStructure is syncing the library…"))
        if not self._post_library_sync():
            return False
        parsed = urllib.parse.urlparse(url)
        host = parsed.hostname or "127.0.0.1"
        port = parsed.port or read_http_port()
        sse = ProgressSse(host, port)
        seen_nonempty = False
        ignored_first_empty = False
        seen_processing = False
        connected_at: Optional[float] = None
        sync_requested_at = time.monotonic()
        last_names: list[str] = []
        try:
            while not self.cancel_event.is_set():
                sse.pump()
                if sse.connected and connected_at is None:
                    connected_at = time.monotonic()
                snapshot = sse.last_states
                if snapshot is not None:
                    names = [s.lower() for s in snapshot]
                    if started_here and not names and not seen_nonempty and not ignored_first_empty:
                        ignored_first_empty = True
                        sse.last_states = None
                        time.sleep(0.2)
                        continue
                    last_names = names
                    if names:
                        seen_nonempty = True
                else:
                    names = last_names
                processing = any(s == "processing" for s in names)
                paused = any(s == "paused" for s in names)
                unfinished = [s for s in names if s not in {"done", ""}]
                if processing:
                    seen_processing = True
                if paused and not processing:
                    self.ui_queue.put(("status", "PhotoStructure sync is paused"))
                    time.sleep(0.3)
                    continue
                if processing:
                    self.ui_queue.put(("status", "PhotoStructure is syncing the library…"))
                    time.sleep(0.3)
                    continue
                waiting_for_sync_to_start = (
                    not seen_processing and time.monotonic() - sync_requested_at < 20
                )
                idle_ready = False
                if waiting_for_sync_to_start:
                    idle_ready = False
                elif seen_nonempty and not processing and not paused:
                    only_failed = unfinished and all(s == "failed" for s in unfinished)
                    if only_failed:
                        return "failed"
                    idle_ready = True
                elif snapshot is None and connected_at is not None and not processing and not paused:
                    idle_ready = True
                if idle_ready:
                    self.ui_queue.put(("status", "Library sync finished"))
                    self._queue_excluded_warning()
                    return True
                time.sleep(0.2)
        finally:
            sse.close()
        self.ui_queue.put(("status", "Cancelled."))
        return False

    def _list_dump_for_groups(
        self,
        resolved: ResolvedCmd,
        groups: list[tuple[str, str]],
        remote: Optional[RemoteConfig] = None,
    ) -> tuple[int, list[dict[str, Any]], str, str, str]:
        """Run `photostructure list --dump --where ...` for the groups, in batches that stay under the
        command-length limit. With `remote`, the same command runs on the remote server through
        ssh + docker exec instead of on this machine."""
        dump_objs: list[dict[str, Any]] = []
        list_outs: list[str] = []
        list_errs: list[str] = []
        list_displays: list[str] = []
        list_code = 0
        list_prefix = resolved.argv_prefix + ["list", "--dump", "--where"]

        def build(where: str) -> list[str]:
            if remote is not None:
                return remote_argv(remote, ["list", "--dump", "--where", where])
            return list_prefix + [where]

        where_batches: list[list[str]] = []
        current_groups: list[str] = []
        for _path, group in groups:
            trial = " OR ".join(current_groups + [group])
            if current_groups and argv_char_len(build(trial)) > CMD_CHAR_LIMIT:
                where_batches.append(current_groups)
                current_groups = [group]
            else:
                current_groups.append(group)
        if current_groups:
            where_batches.append(current_groups)
        for batch in where_batches:
            if self.cancel_event.is_set():
                return 1, dump_objs, "\n".join(list_outs), "Cancelled", "\n\n".join(list_displays)
            where = " OR ".join(batch)
            list_argv = build(where)
            list_displays.append(subprocess.list2cmdline(list_argv))
            code, out, err = self._run_cmd(list_argv)
            list_outs.append(out)
            list_errs.append(err)
            if code != 0:
                list_code = code
            for item in parse_json_stream(out):
                if isinstance(item, dict):
                    dump_objs.append(item)
                elif isinstance(item, list):
                    dump_objs.extend(x for x in item if isinstance(x, dict))
        return (
            list_code,
            dump_objs,
            "\n".join(list_outs),
            "\n".join(list_errs),
            "\n\n".join(list_displays),
        )

    def _run_hash_check(self, resolved: ResolvedCmd, files: list[str], mode: str) -> None:
        remote = self._run_remote  # files are hashed here; only the library lookup also runs remotely
        remote_na = REMOTE_NA if remote is not None else ""
        self._hash_cache = {}
        info_prefix = resolved.argv_prefix + [
            "info",
            "--filter", "pHash",
            "--filter", "rHash",
            "--filter", "wHash",
            "--filter", "pHash0",
            "--filter", "rHash0",
            "--filter", "wHash0",
            "--no-color",
        ]
        t0 = time.perf_counter()
        info_batches = batch_paths(info_prefix, files, max_items=INFO_BATCH_FILES)
        total = len(files)
        work: queue.Queue[Optional[dict[str, Any]]] = queue.Queue(maxsize=1)
        progress = {"hashing": (0, 0), "matching": (0, 0), "done": 0, "hashed": 0}
        lock = threading.Lock()

        def publish_progress() -> None:
            with lock:
                hashing = progress["hashing"]
                matching = progress["matching"]
                done = progress["done"]
                hashed = progress["hashed"]
            parts: list[str] = []
            if matching[1]:
                parts.append(f"matching {matching[0]}–{matching[1]}")
            if hashing[1]:
                parts.append(f"hashing {hashing[0]}–{hashing[1]}")
            if not parts:
                parts.append(f"evaluated {done}")
            self._queue_eval_progress(
                done, total, f"{'; '.join(parts)} of {total}…", hashed=hashed
            )

        def hasher() -> None:
            hashed = 0
            try:
                for batch in info_batches:
                    if self.cancel_event.is_set():
                        break
                    lo = hashed + 1
                    hi = hashed + len(batch)
                    with lock:
                        progress["hashing"] = (lo, hi)
                    publish_progress()
                    info_code, out, err = self._run_cmd(info_prefix + batch)
                    records_by_path: dict[str, dict[str, Any]] = {}
                    for rec in flatten_info_records(parse_json_stream(out)):
                        path = record_path(rec)
                        if path:
                            records_by_path[normalize_path(path)] = rec
                    file_hashes: dict[str, dict[str, Optional[str]]] = {}
                    groups: list[tuple[str, str]] = []
                    info_cmd = subprocess.list2cmdline(info_prefix + ["<paths>"])
                    for path in batch:
                        rec = records_by_path.get(normalize_path(path))
                        hashes = extract_hash_fields(rec) if rec else {}
                        file_hashes[path] = hashes
                        if rec is None or not all(is_valid_hash(hashes.get(k)) for k in HASH_KEYS):
                            self.ui_queue.put(
                                (
                                    "result",
                                    FileResult(
                                        path=path,
                                        status=STATUS_ERROR,
                                        local_status=STATUS_ERROR,
                                        remote_status=remote_na,
                                        exit_code=info_code if rec is None else 1,
                                        elapsed=time.perf_counter() - t0,
                                        hashes=hashes,
                                        info_stdout=json.dumps(rec, indent=2) if rec else out,
                                        info_stderr=err,
                                        command=info_cmd,
                                        error="Missing or invalid pHash, rHash, or wHash",
                                    ),
                                )
                            )
                            continue
                        group = where_group(mode, hashes)
                        if group is None:
                            self.ui_queue.put(
                                (
                                    "result",
                                    FileResult(
                                        path=path,
                                        status=STATUS_ERROR,
                                        local_status=STATUS_ERROR,
                                        remote_status=remote_na,
                                        exit_code=1,
                                        elapsed=time.perf_counter() - t0,
                                        hashes=hashes,
                                        info_stdout=json.dumps(rec, indent=2),
                                        info_stderr=err,
                                        command=info_cmd,
                                        error="Could not build a WHERE group for this file",
                                    ),
                                )
                            )
                            continue
                        groups.append((path, group))
                    item = {
                        "lo": lo,
                        "hi": hi,
                        "size": len(batch),
                        "groups": groups,
                        "file_hashes": file_hashes,
                        "records_by_path": records_by_path,
                        "info_code": info_code,
                        "info_err": err,
                    }
                    while True:
                        if self.cancel_event.is_set():
                            return
                        try:
                            work.put(item, timeout=0.2)
                            break
                        except queue.Full:
                            continue
                    hashed += len(batch)
                    with lock:
                        progress["hashed"] = hashed
                    publish_progress()
            finally:
                with lock:
                    progress["hashing"] = (0, 0)
                try:
                    work.put(None, timeout=30)
                except queue.Full:
                    pass

        def matcher() -> None:
            while True:
                try:
                    item = work.get(timeout=0.2)
                except queue.Empty:
                    if self.cancel_event.is_set():
                        return
                    continue
                if item is None:
                    return
                lo = int(item["lo"])
                hi = int(item["hi"])
                groups: list[tuple[str, str]] = item["groups"]
                with lock:
                    progress["matching"] = (lo, hi)
                publish_progress()
                empty: tuple[int, list[dict[str, Any]], str, str, str] = (0, [], "", "", "")
                local_res = empty
                remote_res = empty
                if groups:
                    if self.cancel_event.is_set():
                        return
                    remote_box: list[tuple[int, list[dict[str, Any]], str, str, str]] = []
                    remote_thread: Optional[threading.Thread] = None
                    if remote is not None:

                        def ask_remote(batch_groups: list[tuple[str, str]] = groups) -> None:
                            try:
                                remote_box.append(self._list_dump_for_groups(resolved, batch_groups, remote))
                            except Exception as exc:  # never let the remote lookup kill the run
                                remote_box.append((1, [], "", f"{type(exc).__name__}: {exc}", ""))

                        # The remote lookup runs at the same time as the local one.
                        remote_thread = threading.Thread(target=ask_remote, daemon=True)
                        remote_thread.start()
                    local_res = self._list_dump_for_groups(resolved, groups)
                    if remote_thread is not None:
                        remote_thread.join()
                        remote_res = remote_box[0] if remote_box else (1, [], "", "Remote lookup did not finish", "")
                list_code, dump_objs, list_out, list_err, list_display = local_res
                r_code, r_dump, r_out, r_err, r_display = remote_res
                elapsed = time.perf_counter() - t0
                file_hashes = item["file_hashes"]
                records_by_path = item["records_by_path"]
                info_code = item["info_code"]
                info_err = item["info_err"]
                entries: list[dict[str, Any]] = []
                for path, _group in groups:
                    hashes = file_hashes[path]
                    rec = records_by_path.get(normalize_path(path))
                    matches: list[str] = []
                    listed_self = False
                    for obj in dump_objs:
                        if not dump_matches_mode(obj, mode, hashes):
                            continue
                        dump_path = record_path(obj)
                        if not dump_path:
                            continue
                        if same_file(path, dump_path):
                            listed_self = True
                            continue
                        if dump_path not in matches:
                            matches.append(dump_path)
                    remote_matches: list[str] = []
                    if remote is not None:
                        for obj in r_dump:
                            if not dump_matches_mode(obj, mode, hashes):
                                continue
                            dump_path = record_path(obj)
                            if dump_path and dump_path not in remote_matches:
                                remote_matches.append(dump_path)
                    entries.append(
                        {
                            "path": path, "hashes": hashes, "rec": rec, "matches": matches,
                            "remote_matches": remote_matches, "listed_self": listed_self,
                            "exact": [], "remote_exact": [], "notes": {}, "remote_notes": {},
                            "where": _group,
                        }
                    )
                # Exact check: do the contents match too? Only files that already matched visually are looked at.
                checking = [e for e in entries if e["matches"] or e["remote_matches"]]
                if checking and not self.cancel_event.is_set():
                    self.ui_queue.put(("status", f"Comparing file contents for {len(checking)} visual match(es)…"))
                    for e in checking:
                        if e["matches"]:
                            e["exact"], e["notes"] = self._verify_local(e["path"], e["matches"])
                    remote_rows = [e for e in checking if e["remote_matches"]]
                    if remote is not None and remote_rows:
                        verified = self._verify_remote(remote, [(e["path"], e["remote_matches"]) for e in remote_rows])
                        for e, (exact, notes) in zip(remote_rows, verified):
                            e["remote_exact"], e["remote_notes"] = exact, notes
                if self.cancel_event.is_set():
                    return
                ok = list_code == 0 and info_code == 0
                for e in entries:
                    if not ok:
                        local_status = STATUS_ERROR
                        error = "info or list exited with an error"
                    elif e["exact"]:
                        local_status = STATUS_EXACT
                        error = ""
                    elif e["matches"]:
                        local_status = STATUS_VISUAL
                        error = ""
                    else:
                        local_status = STATUS_NO_MATCH
                        error = ""
                    remote_status = ""
                    remote_error = ""
                    if remote is not None:
                        if r_code != 0:
                            remote_status = STATUS_ERROR
                            remote_error = "Remote list failed: " + (first_line(r_err) or f"exit code {r_code}")
                        elif e["remote_exact"]:
                            remote_status = STATUS_EXACT
                        elif e["remote_matches"]:
                            remote_status = STATUS_VISUAL
                        else:
                            remote_status = STATUS_NO_MATCH
                    log_lines: list[str] = []
                    if e["matches"]:
                        log_lines.append("Local library:")
                        log_lines += [f"  {m} -> {e['notes'].get(m, 'not checked')}" for m in e["matches"]]
                    if e["remote_matches"]:
                        log_lines.append("Remote library:")
                        log_lines += [f"  {m} -> {e['remote_notes'].get(m, 'not checked')}" for m in e["remote_matches"]]
                    self.ui_queue.put(
                        (
                            "result",
                            FileResult(
                                path=e["path"],
                                status=combine_status(local_status, remote_status),
                                local_status=local_status,
                                remote_status=remote_status,
                                exit_code=list_code if ok else (info_code or list_code),
                                elapsed=elapsed,
                                matches=e["matches"],
                                remote_matches=e["remote_matches"],
                                exact_matches=e["exact"],
                                remote_exact_matches=e["remote_exact"],
                                match_notes=e["notes"],
                                remote_match_notes=e["remote_notes"],
                                exact_log="\n".join(log_lines),
                                hashes=e["hashes"],
                                info_stdout=json.dumps(e["rec"], indent=2) if e["rec"] else "",
                                info_stderr=info_err,
                                list_stdout=list_out,
                                list_stderr=list_err,
                                command=list_display,
                                remote_exit_code=r_code if remote is not None else None,
                                remote_list_stdout=r_out,
                                remote_list_stderr=r_err,
                                remote_command=r_display,
                                remote_error=remote_error,
                                error=error,
                                listed_self=e["listed_self"],
                                query_mode=mode,
                                where_clause=e["where"],
                            ),
                        )
                    )
                with lock:
                    progress["done"] += int(item["size"])
                    progress["matching"] = (0, 0)
                publish_progress()

        hash_thread = threading.Thread(target=hasher, daemon=True)
        match_thread = threading.Thread(target=matcher, daemon=True)
        hash_thread.start()
        match_thread.start()
        hash_thread.join()
        match_thread.join()
        if self.cancel_event.is_set():
            self.ui_queue.put(("status", "Cancelled."))

    def _run_cmd(self, argv: list[str]) -> tuple[int, str, str]:
        try:
            proc = subprocess.Popen(
                argv,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                encoding="utf-8",
                errors="replace",
                **popen_kwargs(),
            )
        except OSError as exc:
            return 1, "", str(exc)
        out_box: list[str] = []
        err_box: list[str] = []

        def _read(stream: Any, dest: list[str]) -> None:
            dest.append(stream.read() or "")

        t_out = threading.Thread(target=_read, args=(proc.stdout, out_box), daemon=True)
        t_err = threading.Thread(target=_read, args=(proc.stderr, err_box), daemon=True)
        t_out.start()
        t_err.start()
        while proc.poll() is None:
            if self.cancel_event.is_set():
                proc.terminate()
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                t_out.join(timeout=2)
                t_err.join(timeout=2)
                return 1, "".join(out_box), "Cancelled"
            time.sleep(0.1)
        t_out.join()
        t_err.join()
        return proc.returncode or 0, "".join(out_box), "".join(err_box)

    def _drain_queue(self) -> None:
        """Handle queued worker messages, but never hold the UI thread for more than a few ms."""
        deadline = time.perf_counter() + DRAIN_BUDGET_S
        summary_dirty = False
        backlog = False
        while True:
            try:
                kind, payload = self.ui_queue.get_nowait()
            except queue.Empty:
                break
            try:
                if self._handle_ui_message(kind, payload):
                    summary_dirty = True
            except Exception:
                traceback.print_exc()
            if time.perf_counter() >= deadline:
                backlog = not self.ui_queue.empty()
                break
        if summary_dirty:
            self._update_summary()
        self.root.after(DRAIN_BUSY_MS if backlog else DRAIN_IDLE_MS, self._drain_queue)

    def _handle_ui_message(self, kind: str, payload: Any) -> bool:
        """Apply one message. Returns True when the summary line needs refreshing."""
        if kind == "status":
            self.log_status(str(payload))
        elif kind == "result":
            self._apply_result(payload)
            return True
        elif kind == "ask_failed":
            if messagebox.askyesno(
                "Library errors",
                "PhotoStructure reported failed library work. Ask anyway?",
            ):
                resolved = resolve_photostructure()
                files = list(self.order)
                mode = self.mode_var.get()
                if resolved and files:
                    self._set_busy(True)
                    self.cancel_event.clear()
                    self.worker = threading.Thread(
                        target=self._run_hash_only,
                        args=(resolved, files, mode),
                        daemon=True,
                    )
                    self.worker.start()
            else:
                self._set_busy(False)
                self._hide_eval_progress()
                self.log_status("Evaluation skipped because library work failed.")
        elif kind == "progress":
            self._apply_eval_progress(payload)
        elif kind == "preview":
            self._apply_preview(payload)
        elif kind == "files_ready":
            files = list(payload)
            self.results = {p: self._pending_result(p) for p in files}
            self.order = files
            self._recount()
            self._reset_eval_progress(len(files))
            self.refresh_table()
            self._update_summary()
            self._update_action_buttons()
            self._show_page("results")
        elif kind == "no_files":
            self._set_busy(False)
            self._hide_eval_progress()
            self._update_action_buttons()
            messagebox.showinfo("Ask PhotoStructure", "No files were found in the selected roots.")
        elif kind == "done":
            self._set_busy(False)
            self.log_status("Evaluation complete.")
            self._hide_eval_progress()
            self.status_var.set("Evaluation complete.")
            self.refresh_table()
            self._select_default_row()
            self._update_action_buttons()
        elif kind == "ps_starting":
            self.ps_starting = bool(payload)
            if payload:
                self.ps_running = False
            self._update_action_buttons()
        elif kind == "ps_state":
            running, available, version, checked_at = payload
            if checked_at < self._ps_state_at:
                return False
            self._ps_state_at = checked_at
            self.update_available = bool(available)
            if version:
                self.ps_version = version
            if running:
                self.ps_starting = False
                self.ps_running = True
            elif not self.ps_starting:
                self.ps_running = False
            self._update_action_buttons()
        elif kind == "ask_update_before_eval":
            self.update_prompt_yes = bool(
                messagebox.askyesno(
                    "Update PhotoStructure",
                    "A PhotoStructure update is available. Update before asking?",
                )
            )
            self.update_prompt.set()
        elif kind == "open_browser":
            webbrowser.open(base_url())
        elif kind == "exclude_warn":
            self._show_excluded_warning(payload)
        elif kind == "remote_state":
            state, detail = payload
            self._remote_checking = False
            self._set_remote_state(state, detail)
            if state in ("fail", "login"):
                self.log_status(f"Remote server: {detail}")
            offer, self._offer_signin = self._offer_signin, False
            if state == "login" and offer:
                self._offer_signin_now()
        elif kind == "remote_ssh_ok":
            self._remote_checking = False
            if self._remote_state[0] != "web_down":
                self._set_remote_state("ok", str(payload))
        elif kind == "signout_done":
            cfg, ok, message = payload
            if self._remote_test_label is not None:
                self._remote_test_label.configure(text=message)
            self.log_status(f"Remote sign-in: {message}")
            if ok and self.remote.enabled and self.remote.ssh_target == cfg.ssh_target:
                self._set_remote_state("login")
            key = app_key_path()
            if ok and key.exists() and messagebox.askyesno(
                "Remove sign-in",
                "Also delete this computer's key file?\n\nChoose Yes only if you are removing sign-in from every "
                "server. Any other server you set up would stop working until you set it up again.",
            ):
                for path in (key, key.with_name(key.name + ".pub")):
                    try:
                        path.unlink()
                    except OSError:
                        pass
                if self._remote_test_label is not None:
                    self._remote_test_label.configure(text=message + " The key file on this computer was deleted too.")
            self._sync_signout_button()
        elif kind == "remote_test":
            if self._remote_test_label is not None:
                self._remote_test_label.configure(
                    text=f"Connected. PhotoStructure {payload.detail}." if payload.ok else payload.detail
                )
            if not payload.ok and payload.raw:
                self.log_status(f"Remote server: {payload.raw}")
        elif kind == "signin_done":
            cfg, result = payload
            if self._remote_test_label is not None:
                self._remote_test_label.configure(
                    text=f"Signed in. Connected to PhotoStructure {result.detail}." if result.ok else result.detail
                )
            if self.remote.enabled and self.remote.ssh_target == cfg.ssh_target:
                self._remote_checking = False
                state = "ok" if result.ok else ("login" if result.kind == "login" else "fail")
                self._set_remote_state(state, result.detail)
            if not result.ok and result.raw:
                self.log_status(f"Remote server: {result.raw}")
        elif kind == "ask_remote_failed":
            self.remote_prompt_yes = bool(
                messagebox.askyesno(
                    "Remote server",
                    f"The remote server could not be reached:\n\n{payload}\n\nContinue with the local server only?",
                )
            )
            self.remote_prompt.set()
        elif kind == "theme":
            self._schedule_theme(str(payload))
        return False

    def _schedule_theme(self, theme: str) -> None:
        self._pending_theme = theme
        if self._theme_job is not None:
            self.root.after_cancel(self._theme_job)
        self._theme_job = self.root.after(THEME_DEBOUNCE_MS, self._flush_theme)

    def _flush_theme(self) -> None:
        self._theme_job = None
        theme = self._pending_theme
        self._pending_theme = None
        if theme:
            self._apply_theme(theme)

    def error_paths(self) -> list[str]:
        return [p for p in self.order if self.results.get(p) and self.results[p].status == STATUS_ERROR]

    def retry_errors(self) -> None:
        if self.busy:
            messagebox.showinfo("Retry", "A run is already in progress.")
            return
        paths = [p for p in self.error_paths() if os.path.exists(p)]
        missing = len(self.error_paths()) - len(paths)
        if not paths:
            messagebox.showinfo("Retry", "There are no remaining error files to retry.")
            return
        resolved = resolve_photostructure()
        if resolved is None:
            self.log_status("PhotoStructure was not found. Use Update.")
            return
        ok, remote = self._snapshot_remote()
        if not ok:
            return
        self._run_remote = remote
        self.cancel_event.clear()
        self._set_busy(True)
        self._reset_eval_progress(len(paths))
        for path in paths:
            self.results[path] = self._pending_result(path)
        self._recount()
        self.refresh_table()
        self._update_summary()
        self._update_action_buttons()
        if missing:
            self.log_status(f"Skipping {missing} missing error file(s).")
        self.log_status(f"Retrying {len(paths)} file(s) with errors…")
        self.worker = threading.Thread(
            target=self._run_hash_only,
            args=(resolved, paths, self.mode_var.get()),
            daemon=True,
        )
        self.worker.start()

    def _run_hash_only(self, resolved: ResolvedCmd, files: list[str], mode: str) -> None:
        try:
            if not self._ensure_remote_ready():
                return
            self.ui_queue.put(("status", f"Hashing {len(files)} file(s)…"))
            self._run_hash_check(resolved, files, mode)
        except Exception as exc:
            self.ui_queue.put(("status", f"Evaluation failed: {exc}"))
        finally:
            self.ui_queue.put(("done", None))

    def _filter_values(self) -> tuple[str, ...]:
        groups = [label for key, label, _tip in DELETE_CATEGORIES if self.remote.enabled or key.startswith("local")]
        return (FILTER_ALL, FILTER_MATCHES, *groups, FILTER_NONE, FILTER_ERRORS)

    def _passes_filter(self, result: FileResult) -> bool:
        filt = self.filter_var.get()
        if filt == FILTER_MATCHES:
            return result.status == STATUS_MATCH
        if filt == FILTER_NONE:
            return result.status == STATUS_NO_MATCH
        if filt == FILTER_ERRORS:
            return result.status == STATUS_ERROR
        group = FILTER_GROUPS.get(filt)
        if group is not None:
            return group in result.categories()
        return True

    def _visible_paths(self) -> list[str]:
        paths = [p for p in self.order if self._passes_filter(self.results[p])]
        return self._sorted_paths(paths)

    def _sort_key(self, path: str) -> Any:
        result = self.results[path]
        if self.sort_column == "status":
            return status_text(result).lower()
        if self.sort_column == "name":
            return result.name.lower()
        if self.sort_column == "matches":
            if result.status == STATUS_PENDING:
                return -1
            return result.total_matches
        if self.sort_column == "folder":
            return result.parent.lower()
        return result.name.lower()

    def _sorted_paths(self, paths: list[str]) -> list[str]:
        return sorted(paths, key=self._sort_key, reverse=self.sort_reverse)

    def sort_by(self, column: str) -> None:
        if self.sort_column == column:
            self.sort_reverse = not self.sort_reverse
        else:
            self.sort_column = column
            self.sort_reverse = False
        self.refresh_table()

    def _row_values(self, result: FileResult) -> tuple[Any, ...]:
        return (
            status_text(result),
            link_label(result.name),
            "—" if result.status == STATUS_PENDING else result.total_matches,
            link_label(result.parent),
        )

    def _insert_row(self, path: str, result: FileResult) -> tuple[Any, ...]:
        self._iid_seq += 1
        iid = f"r{self._iid_seq}"
        values = self._row_values(result)
        self.row_ids[iid] = path
        self.path_iid[path] = iid
        self.tree.insert("", "end", iid=iid, values=values)
        return values

    def refresh_table(self) -> None:
        """Rebuild and re-sort every row. Used for filter/sort changes and at the end of a run;
        single results arriving mid-run go through _apply_result instead."""
        previously = set(self.selected_paths())
        children = self.tree.get_children()
        if children:
            self.tree.delete(*children)
        self.row_ids = {}
        self.path_iid = {}
        names: list[str] = []
        folders: list[str] = []
        statuses: set[str] = set()
        for path in self._visible_paths():
            values = self._insert_row(path, self.results[path])
            statuses.add(values[0])
            names.append(values[1])
            folders.append(values[3])
        self._fit_status_column(statuses)
        self._fit_column(self.tree, "name", names, 120)
        self._fit_column(self.tree, "folder", folders, 140)
        self._tip.hide()
        to_select = [iid for iid, path in self.row_ids.items() if path in previously]
        if to_select:
            self.tree.selection_set(to_select)
            self.tree.see(to_select[0])
            self.selected_path = self.row_ids[to_select[0]]
        self._update_summary()

    def _fit_status_column(self, statuses: set[str]) -> None:
        """Size the Status column for the longest status text it can show, including the heading, so a row
        that changes from "pending / pending" to "visual match / visual match" never needs a wider column."""
        heading = "Local / Remote" if self.remote.enabled else "Status"
        sample = set(statuses) | {heading, STATUS_NO_MATCH, STATUS_VISUAL, STATUS_EXACT}
        if self.remote.enabled:
            sample |= {f"{a} / {a}" for a in (STATUS_NO_MATCH, STATUS_VISUAL, STATUS_EXACT)}
        width = max(70, max(self._text_px(t) for t in sample) + COL_PAD_PX)
        self.tree.column("status", width=width, minwidth=width, stretch=False)

    def _recount(self) -> None:
        self.counts = Counter(r.status for r in self.results.values())
        self.category_counts = Counter(c for r in self.results.values() for c in r.categories())

    def _count(self, result: FileResult, sign: int) -> None:
        self.counts[result.status] += sign
        for category in result.categories():
            self.category_counts[category] += sign

    def _apply_result(self, result: FileResult) -> None:
        """Store one result and update its row in place. No rebuild, no re-sort."""
        old = self.results.get(result.path)
        if old is None:
            return  # not part of the current run
        self._count(old, -1)
        self.results[result.path] = result
        self._count(result, +1)
        iid = self.path_iid.get(result.path)
        visible = self._passes_filter(result)
        if iid is not None and visible:
            self.tree.item(iid, values=self._row_values(result))
        elif iid is not None:
            self.tree.delete(iid)
            del self.path_iid[result.path]
            self.row_ids.pop(iid, None)
        elif visible:
            self._insert_row(result.path, result)
        if self.selected_path == result.path:
            self.show_detail(result.path)

    def _select_default_row(self) -> None:
        visible = self._visible_paths()
        preferred: Optional[str] = None
        for path in visible:
            if self.results[path].status in {STATUS_MATCH, STATUS_ERROR}:
                preferred = path
                break
        if preferred is None and visible:
            preferred = visible[0]
        iid = self.path_iid.get(preferred) if preferred else None
        if iid is None:
            return
        self.tree.selection_set(iid)
        self.tree.focus(iid)
        self.tree.see(iid)
        self.selected_path = preferred
        self.show_detail(preferred)

    def _update_summary(self) -> None:
        c = self.counts
        shown = f" · showing {len(self.path_iid)}" if self.filter_var.get() != FILTER_ALL else ""
        self.summary_var.set(
            f"{len(self.order)} files · {c[STATUS_MATCH]} with a match · "
            f"{c[STATUS_NO_MATCH]} with no match · {c[STATUS_ERROR]} error{shown}"
        )
        self._update_action_buttons()

    def selected_paths(self) -> list[str]:
        return [self.row_ids[iid] for iid in self.tree.selection() if iid in self.row_ids]

    def on_select_row(self, _event: Any = None) -> None:
        paths = self.selected_paths()
        if not paths:
            self.selected_path = None
            self.show_detail(None)
            self._update_action_buttons()
            return
        focus = self.tree.focus()
        path = self.row_ids.get(focus) if focus in self.row_ids else None
        if path not in paths:
            path = paths[0]
        self.selected_path = path
        self.show_detail(path)
        self._update_action_buttons()

    @staticmethod
    def _detail_sections(result: Optional[FileResult]) -> tuple[bool, bool, bool]:
        """Which parts of the details panel apply: (preview, "Selected file" text, "Library matches")."""
        if result is None:
            return (False, True, False)
        if result.status == STATUS_MATCH:
            return (True, False, True)
        if result.status == STATUS_ERROR:
            return (True, True, False)
        if result.status == STATUS_NO_MATCH:
            return (True, True, False)
        if result.status == STATUS_DELETED:
            return (False, True, False)  # the file is gone, so there is nothing to preview
        return (True, False, False)  # pending

    def _apply_detail_layout(self, preview: bool, text: bool, matches: bool) -> None:
        layout = (preview, text, matches)
        if layout == self._detail_layout:
            return
        self._detail_layout = layout
        if text:
            self.detail_title.pack(side="left")
        else:
            self.detail_title.pack_forget()
        for shown, widgets in (
            (preview, (self.preview_frame,)),
            (text, (self._summary_frame,)),
            (matches, (self._match_label, self._match_frame)),
        ):
            for widget in widgets:
                widget.grid() if shown else widget.grid_remove()
        self._preview_shown = preview
        # Spare height goes to the last visible section: the preview grows when it is alone.
        self.detail_frame.rowconfigure(1, weight=1 if preview and not matches else 0)
        self.detail_frame.rowconfigure(2, weight=1 if text and not preview and not matches else 0)
        self.detail_frame.rowconfigure(4, weight=1 if matches else 0)

    def show_detail(self, path: Optional[str]) -> None:
        if not self.detail_visible.get():
            return
        self._show_detail_pane()
        result = self.results.get(path) if path else None
        preview, text, matches = self._detail_sections(result)
        self._apply_detail_layout(preview, text, matches)
        self._update_preview(path, preview)
        if text:
            self._fill_summary(result)
        if matches:
            self._fill_matches(result)
        self._refresh_raw(result)

    def _fill_summary(self, result: Optional[FileResult]) -> None:
        text = self.summary_text
        assert text is not None
        text.delete("1.0", "end")
        if result is None:
            text.insert("1.0", "No file selected.")
            return
        lines = [f"Path: {result.path}", f"Status: {status_text(result)}"]
        if result.remote_status and result.status != STATUS_DELETED:
            lines.append(f"Local server: {result.local_status or result.status}")
            lines.append(f"Remote server: {result.remote_status}")
        if result.elapsed is not None:
            lines.append(f"Elapsed: {result.elapsed:.2f}s")
        if result.any_match:
            detail = f" ({len(result.matches)} local, {len(result.remote_matches)} remote)" if result.remote_status else ""
            lines.append(f"Library matches: {result.total_matches}{detail}")
        elif result.status == STATUS_NO_MATCH:
            lines.append("No library file has this picture's hashes.")
            if result.listed_self:
                lines.append("The listing included this same file; that is not counted as a match.")
            rotated = result.query_mode != MODE_EXACT
            lines.append(
                "Lookup is exact on "
                + ("pHash0, rHash0, and wHash0 (Match rotated)." if rotated else "pHash, rHash, and wHash (Match unrotated only).")
            )
            lines.append("A similar file with different hashes (for example a JPEG of the same scene) is not a match.")
            keys = HASH0_KEYS if rotated and any(result.hashes.get(k) for k in HASH0_KEYS) else HASH_KEYS
            lines.append("Hashes used:")
            for key in keys:
                lines.append(f"  {key}: {result.hashes.get(key) or ''}")
        elif result.status == STATUS_DELETED:
            lines.append("This file was sent to the Recycle Bin.")
        if result.error:
            lines.append(f"Error: {result.error}")
        if result.remote_error:
            lines.append(f"Remote error: {result.remote_error}")
        text.insert("1.0", "\n".join(lines))

    def _fill_matches(self, result: Optional[FileResult]) -> None:
        children = self.match_tree.get_children()
        if children:
            self.match_tree.delete(*children)
        self.match_paths = {}
        self.match_remote = set()
        self.match_tip_text = {}
        files: list[str] = []
        folders: list[str] = []
        if result is not None:
            # Exact matches first: they are the ones that are safe to rely on.
            local = sorted(result.matches, key=lambda m: m not in result.exact_matches)
            for index, m in enumerate(local):
                iid = f"match-{index}"
                exact = m in result.exact_matches
                self.match_paths[iid] = m
                self.match_tip_text[iid] = result.match_notes.get(m) or ("exact: identical file" if exact else "visual only")
                files.append(link_label(os.path.basename(m)))
                folders.append(link_label(os.path.dirname(m)))
                self.match_tree.insert("", "end", iid=iid, values=("exact" if exact else "visual", files[-1], folders[-1]))
            remote = sorted(result.remote_matches, key=lambda m: m not in result.remote_exact_matches)
            for index, m in enumerate(remote):
                # Remote paths are inside the other server's container: they can't be opened here,
                # so they carry no link arrow, and a double-click copies the path instead.
                iid = f"rmatch-{index}"
                exact = m in result.remote_exact_matches
                self.match_paths[iid] = m
                self.match_remote.add(iid)
                self.match_tip_text[iid] = result.remote_match_notes.get(m) or ("exact: identical file" if exact else "visual only")
                files.append(posixpath.basename(m))
                folders.append("remote: " + posixpath.dirname(m))
                self.match_tree.insert("", "end", iid=iid, values=("exact" if exact else "visual", files[-1], folders[-1]))
        self._fit_column(self.match_tree, "file", files, 80)
        self._fit_column(self.match_tree, "folder", folders, 80)

    def _related_list_notes(self, result: FileResult) -> list[str]:
        """Library rows from this Ask batch that share a filename stem but not this file's hashes."""
        stem = path_stem(result.path)
        if not stem:
            return []
        seen: set[str] = set()
        notes: list[str] = []
        sources = [("local", result.list_stdout)]
        if result.remote_status:
            sources.append(("remote", result.remote_list_stdout))
        for label, stdout in sources:
            for obj in iter_list_rows(stdout):
                dump_path = record_path(obj)
                if not dump_path or path_stem(dump_path) != stem:
                    continue
                if dump_path in result.matches or dump_path in result.remote_matches:
                    continue
                if same_file(result.path, dump_path):
                    continue
                key = f"{label}:{dump_path}"
                if key in seen:
                    continue
                seen.add(key)
                notes.append(f"  {label}: {dump_path}")
                notes.extend(format_hash_compare(result.hashes, obj))
        return notes

    def _raw_text_for(self, result: Optional[FileResult]) -> str:
        if result is None:
            return "No file selected."
        mode = result.query_mode or MODE_ROTATED
        rotated = mode != MODE_EXACT
        lines = [
            f"Path: {result.path}",
            f"Status: {status_text(result)}",
            f"Lookup: {'pHash0 + rHash0 + wHash0 (Match rotated)' if rotated else 'pHash + rHash + wHash (Match unrotated only)'}",
            f"Exit code: {result.exit_code}",
            f"Elapsed: {result.elapsed:.2f}s" if result.elapsed is not None else "Elapsed:",
        ]
        if result.error:
            lines.append(f"Error: {result.error}")
        if result.remote_error:
            lines.append(f"Remote error: {result.remote_error}")
        lines.append("")
        lines.append("This file's hashes:")
        for key in HASH_KEYS + HASH0_KEYS:
            lines.append(f"  {key}: {result.hashes.get(key) or ''}")
        if result.where_clause:
            lines.extend(["", "List WHERE for this file only:", result.where_clause])
        local_rows = iter_list_rows(result.list_stdout)
        own_local = [obj for obj in local_rows if dump_matches_mode(obj, mode, result.hashes)]
        lines.extend(
            [
                "",
                f"Local list: {len(local_rows)} row(s) in this Ask batch, {len(own_local)} with this file's hashes.",
                json.dumps(own_local, indent=2) if own_local else "[]",
            ]
        )
        if result.remote_status:
            remote_rows = iter_list_rows(result.remote_list_stdout)
            own_remote = [obj for obj in remote_rows if dump_matches_mode(obj, mode, result.hashes)]
            lines.extend(
                [
                    "",
                    f"Remote list: {len(remote_rows)} row(s) in this Ask batch, {len(own_remote)} with this file's hashes.",
                    f"Remote status: {result.remote_status}  exit {result.remote_exit_code}",
                    json.dumps(own_remote, indent=2) if own_remote else "[]",
                ]
            )
        related = self._related_list_notes(result)
        if related:
            lines.extend(
                [
                    "",
                    "Same filename stem in this batch's library list (not a match — hashes differ):",
                    *related,
                ]
            )
        if result.matches:
            lines.append("")
            lines.append("Match paths (local):")
            lines.extend(f"  {m}" for m in result.matches)
        if result.remote_matches:
            lines.append("Match paths (remote):")
            lines.extend(f"  {m}" for m in result.remote_matches)
        if result.status == STATUS_NO_MATCH:
            lines.extend(
                [
                    "",
                    "No library file has this picture's hashes.",
                ]
            )
            if result.listed_self:
                lines.append("The listing included this same file; that is not counted as a match.")
            if not related:
                lines.append("A similar file with different hashes is not a match.")
        elif result.status == STATUS_DELETED:
            lines.extend(["", "This file was sent to the Recycle Bin."])
        if result.exact_log:
            lines.extend(["", "Exact check (same size, then SHA-256 of the contents):", result.exact_log])
        info_err = stderr_for_file(result.info_stderr, result.path)
        list_err = stderr_for_file(result.list_stderr, result.path)
        lines.extend(
            [
                "",
                "info for this file:",
                clip_text(result.info_stdout) or "(empty)",
                "",
                "info stderr mentioning this file:",
                clip_text(info_err) or "(none)",
                "",
                "list stderr mentioning this file:",
                clip_text(list_err) or "(none)",
                "",
                "Commands (shared with other files in this Ask batch; their list rows are omitted here):",
                result.command or "(none)",
            ]
        )
        if result.remote_command:
            lines.extend(["", "Remote list command:", result.remote_command])
        remote_err = stderr_for_file(result.remote_list_stderr, result.path) if result.remote_status else ""
        if remote_err:
            lines.extend(["", "remote list stderr mentioning this file:", clip_text(remote_err)])
        return "\n".join(lines)

    def _refresh_raw(self, result: Optional[FileResult]) -> None:
        if self.raw_text is None:
            return
        if self.raw_win is not None:
            name = os.path.basename(result.path) if result else "Raw output"
            self.raw_win.title(f"Raw output — {name}")
        self.raw_text.delete("1.0", "end")
        self.raw_text.insert("1.0", self._raw_text_for(result))

    def open_raw_output(self) -> None:
        if self.raw_win is not None:
            self.raw_win.lift()
            self._refresh_raw(self.current_result())
            return
        win = tk.Toplevel(self.root)
        name = os.path.basename(self.selected_path) if self.selected_path else "Raw output"
        win.title(f"Raw output — {name}")
        win.geometry("900x600")
        win.minsize(420, 240)
        win.protocol("WM_DELETE_WINDOW", self._close_raw)
        text, frame = make_scrolled(win, tk.Text, wrap="word", height=24)
        frame.pack(fill="both", expand=True, padx=4, pady=4)
        self._style_text(text)
        self.raw_text, self.raw_win = text, win
        self._theme_window(win)
        self._refresh_raw(self.current_result())

    def _close_raw(self) -> None:
        if self.raw_win is not None:
            self.raw_win.destroy()
        self.raw_text = None
        self.raw_win = None

    def _on_preview_configure(self, event: Any = None) -> None:
        if event is not None and event.widget is not self.preview_frame:
            return
        # Wrap messages ("File not found", errors) to the panel instead of clipping them on one line.
        wrap = max(self.preview_frame.winfo_width() - 24, 80)
        if wrap != self._preview_wrap:
            self._preview_wrap = wrap
            self.preview_label.configure(wraplength=wrap)
        if not self._preview_path:
            return
        if self._preview_resize_job is not None:
            self.root.after_cancel(self._preview_resize_job)
        self._preview_resize_job = self.root.after(
            PREVIEW_RESIZE_MS, lambda: self._update_preview(self._preview_path)
        )

    def _update_preview(self, path: Optional[str], show: bool = True) -> None:
        if not show or not path:
            # Nothing to preview: cancel any in-flight decode and drop the cached image.
            self._preview_seq += 1
            self._preview_path = None
            self._preview_photo = None
            self._preview_src = None
            self._preview_size = (0, 0)
            self.preview_label.configure(image="", text="")
            return
        width = max(self.preview_frame.winfo_width(), 320)
        height = max(self.preview_frame.winfo_height(), 120)
        if (
            path == self._preview_path
            and (width, height) == self._preview_size
            and self._preview_photo is not None
        ):
            return
        self._preview_seq += 1
        seq = self._preview_seq
        self._preview_path = path
        self._preview_size = (width, height)
        self.preview_label.configure(image="", text="Loading preview…")
        threading.Thread(
            target=self._decode_preview,
            args=(seq, path, width, height),
            daemon=True,
        ).start()

    def _decode_preview(self, seq: int, path: str, width: int, height: int) -> None:
        try:
            from PIL import Image, ImageOps

            src = self._preview_src
            if src is None or src[0] != path:
                # Decode once (JPEG draft mode skips most of the work), then resample from this
                # small cached copy whenever the panel size changes.
                with Image.open(path, formats=PREVIEW_FORMATS) as image:
                    try:
                        image.draft("RGB", (PREVIEW_SOURCE_PX, PREVIEW_SOURCE_PX))
                    except Exception:
                        pass
                    image = ImageOps.exif_transpose(image).convert("RGB")
                    image.thumbnail(
                        (PREVIEW_SOURCE_PX, PREVIEW_SOURCE_PX), Image.Resampling.BILINEAR, reducing_gap=2.0
                    )
                    src = (path, image.copy())
                self._preview_src = src
            image = src[1].copy()
            image.thumbnail((max(width - 8, 32), max(height - 8, 32)), Image.Resampling.BILINEAR)
            payload = (seq, path, image, "")
        except Exception as exc:
            payload = (seq, path, None, self._preview_error_text(exc))
        self.ui_queue.put(("preview", payload))

    @staticmethod
    def _preview_error_text(exc: Exception) -> str:
        if isinstance(exc, FileNotFoundError):
            return "File not found"
        if isinstance(exc, PermissionError):
            return "Permission denied"
        if type(exc).__name__ == "UnidentifiedImageError":
            return "This file type can't be previewed"
        detail = str(exc).strip()
        return f"Can't preview this file\n{detail[:160]}" if detail else "Can't preview this file"

    def _apply_preview(self, payload: tuple[Any, ...]) -> None:
        seq, path, image, error = payload
        if seq != self._preview_seq or path != self._preview_path:
            return
        if image is None:
            self._preview_photo = None
            self.preview_label.configure(image="", text=error or "Can't preview this file")
            return
        try:
            from PIL import ImageTk
        except ImportError:
            self._preview_photo = None
            self.preview_label.configure(image="", text="Pillow is not installed")
            return
        photo = ImageTk.PhotoImage(image)
        self._preview_photo = photo
        self.preview_label.configure(image=photo, text="")

    def current_result(self) -> Optional[FileResult]:
        if not self.selected_path:
            return None
        return self.results.get(self.selected_path)

    def _matched_existing(self, result: FileResult) -> bool:
        return result.status == STATUS_MATCH and result.any_match and os.path.exists(result.path)

    def _show_exclusive(self, first: ttk.Button, second: ttk.Button, *, show_second: bool) -> None:
        shown, hidden = (second, first) if show_second else (first, second)
        hidden.pack_forget()
        if not shown.winfo_manager():
            shown.pack(side="left")

    def _update_action_buttons(self) -> None:
        selected_matched = any(
            self._matched_existing(self.results[p]) for p in self.selected_paths() if p in self.results
        )
        cc = self.category_counts
        state = (
            self.busy,
            self.ps_running,
            self.ps_starting,
            self.ps_version,
            self.update_available,
            selected_matched,
            self.counts[STATUS_ERROR] > 0,
            bool(self.order),
            tuple(cc[key] for key, _label, _tip in DELETE_CATEGORIES),
        )
        if state == self._btn_state:
            return  # nothing visible would change; skip the widget calls
        self._btn_state = state
        busy, running, starting, version, update_available, sel_matched, any_error, has_results = state[:8]
        for key, label, _tip in DELETE_CATEGORIES:
            button = self.delete_buttons[key]
            button.configure(text=f"{label} ({cc[key]})")
            set_enabled(button, cc[key] > 0)
        set_enabled(self.delete_selected_btn, sel_matched)
        set_enabled(self.retry_errors_btn, (not busy) and any_error)
        set_enabled(self.update_btn, update_available)
        set_enabled(self.open_local_btn, running)
        self._result_tab_enabled = has_results
        self._sync_nav()
        self._show_exclusive(self.ask_btn, self.cancel_btn, show_second=busy)
        self._show_exclusive(self.ask_btn_results, self.cancel_btn_results, show_second=busy)
        if running or starting:
            self.start_btn.pack_forget()
        elif not self.start_btn.winfo_manager():
            self.start_btn.pack(side="left", padx=(2, 0), before=self.update_btn)
        menu = self.options_menu
        if menu is not None:
            menu.entryconfigure("Start", state="disabled" if running or starting else "normal")
            menu.entryconfigure("Stop", state="normal" if running else "disabled")
            menu.entryconfigure("Open", state="normal" if running else "disabled")
            menu.entryconfigure("Update", state="normal" if update_available else "disabled")
        if running:
            self._set_dot(self.ps_dot, "on")
            ver = f"PhotoStructure {version}" if version else "connected"
            self.ps_state_label.configure(text=f"Local: connected · {ver}")
        elif starting:
            self._set_dot(self.ps_dot, "warn")
            self.ps_state_label.configure(text="Local: Starting")
        else:
            self._set_dot(self.ps_dot, "off")
            self.ps_state_label.configure(text="Local: not connected")

    def _set_cursor(self, widget: Any, cursor: str) -> None:
        if self._cursor_cache.get(widget) != cursor:
            self._cursor_cache[widget] = cursor
            widget.configure(cursor=cursor)

    def _bind_tree_hover(
        self,
        tree: ttk.Treeview,
        link_cols: set[str],
        tip_cols: set[str],
        tip_text: Optional[Callable[[str, str], Optional[str]]] = None,
    ) -> None:
        tree.bind("<Motion>", lambda e: self._on_tree_motion(tree, e, link_cols, tip_cols, tip_text), add="+")
        tree.bind("<Leave>", lambda _e: self._tip.hide(), add="+")
        tree.bind("<ButtonPress>", lambda _e: self._tip.hide(), add="+")
        tree.bind("<MouseWheel>", lambda _e: self._tip.hide(), add="+")
        tree.bind("<Shift-MouseWheel>", self._on_tree_shift_wheel)

    def _on_tree_shift_wheel(self, event: Any) -> str:
        self._tip.hide()
        steps = int(-1 * (event.delta / 120)) if event.delta else 0
        if steps:
            event.widget.xview_scroll(steps, "units")
        return "break"

    def _text_px(self, text: str) -> int:
        if self._tree_font is None:
            spec = ttk.Style(self.root).lookup("Treeview", "font") or "TkDefaultFont"
            try:
                self._tree_font = tkfont.Font(root=self.root, font=spec)
            except tk.TclError:
                self._tree_font = tkfont.nametofont("TkDefaultFont")
        return int(self._tree_font.measure(text))

    def _fit_column(self, tree: ttk.Treeview, column: str, texts: list[str], floor: int, cap: int = COL_FIT_CAP_PX) -> None:
        """Make a column's minimum width fit its longest text, so a too-wide table scrolls sideways
        instead of squeezing names. Only the longest few strings are measured, so this stays cheap."""
        width = floor
        if texts:
            longest = heapq.nlargest(40, set(texts), key=len)
            width = max(self._text_px(t) for t in longest) + COL_PAD_PX
        fit = max(floor, min(cap, width))
        tree.column(column, minwidth=fit, width=max(int(tree.column(column, "width")), fit))

    def _tip_colors(self) -> tuple[str, str]:
        return ("#292929" if self._theme == "dark" else "#e7e7e7"), self._theme_colors()[1]

    def _on_tree_motion(
        self,
        tree: ttk.Treeview,
        event: Any,
        link_cols: set[str],
        tip_cols: set[str],
        tip_text: Optional[Callable[[str, str], Optional[str]]] = None,
    ) -> None:
        row = tree.identify_row(event.y)
        column = tree.identify_column(event.x)
        self._set_cursor(tree, "hand2" if row and column in link_cols else "")
        if row and tip_text is not None:
            custom = tip_text(row, column)  # a cell with its own explanation, shown whether or not it is cut off
            if custom:
                bg, fg = self._tip_colors()
                self._tip.schedule((str(tree), row, column), custom, event.x_root, event.y_root, bg, fg)
                return
        if not row or column not in tip_cols:
            self._tip.hide()
            return
        values = tree.item(row, "values")
        index = int(column[1:]) - 1
        if index >= len(values):
            self._tip.hide()
            return
        text = str(values[index])
        if self._text_px(text) + COL_PAD_PX <= int(tree.column(column, "width")):
            self._tip.hide()  # fully visible, nothing to explain
            return
        full = text[2:] if text.startswith("↗ ") else text
        bg, fg = self._tip_colors()
        self._tip.schedule((str(tree), row, column), full, event.x_root, event.y_root, bg, fg)

    def _open_path(self, path: str) -> None:
        ext = os.path.splitext(path)[1].lower()
        if ext not in AUTO_OPEN_EXTS:
            if not messagebox.askyesno(
                "Open",
                f"{os.path.basename(path)} is not a typical photo or video.\n\nOpen it anyway?",
                default="no",
            ):
                return
        try:
            os.startfile(path)  # type: ignore[attr-defined]
        except OSError as exc:
            messagebox.showerror("Open", str(exc))

    def on_result_click(self, event: Any) -> None:
        iid = self.tree.identify_row(event.y)
        column = self.tree.identify_column(event.x)
        if not iid:
            return
        path = self.row_ids.get(iid)
        if not path:
            return
        if column == "#2":
            self._open_path(path)
        elif column == "#4":
            self._reveal(path)

    def on_root_activate(self, _event: Any = None) -> None:
        sel = self.roots_list.selection()
        if not sel:
            return
        children = list(self.roots_list.get_children())
        path = self.roots[children.index(sel[0])]
        if os.path.isdir(path):
            self._reveal(path)
        else:
            self._open_path(path)

    def on_match_click(self, event: Any) -> None:
        iid = self.match_tree.identify_row(event.y)
        column = self.match_tree.identify_column(event.x)
        if not iid or column == "#1":  # the Match column only explains; it opens nothing
            return
        path = self.match_paths.get(iid)
        if not path:
            return
        self.match_tree.selection_set(iid)
        if iid in self.match_remote:
            self.root.clipboard_clear()
            self.root.clipboard_append(path)
            self.log_status(f"Copied remote path: {path}")
            return
        if column == "#3":
            self._reveal(path)
            return
        self._open_path(path)

    def _reveal(self, path: str) -> None:
        native = os.path.normpath(path)
        explorer = explorer_exe()
        if ctypes is not None:
            params = f'/select,"{native}"'
            rc = ctypes.windll.shell32.ShellExecuteW(None, "open", explorer, params, None, 1)
            if rc > 32:
                return
        try:
            subprocess.Popen([explorer, "/select,", native], **popen_kwargs())
        except OSError as exc:
            messagebox.showerror("Explorer", str(exc))

    def delete_selected_matched(self) -> None:
        paths = [
            p
            for p in self.selected_paths()
            if p in self.results and self._matched_existing(self.results[p])
        ]
        self._confirm_and_recycle(paths, title="Send highlighted non-PhotoStructure files to the Recycle Bin")

    def delete_category(self, key: str) -> None:
        """Delete every evaluated file in one of the four DELETE_CATEGORIES groups, after confirming."""
        label, explanation = next((lab, tip) for k, lab, tip in DELETE_CATEGORIES if k == key)
        paths = [r.path for r in self.results.values() if key in r.categories() and os.path.exists(r.path)]
        extra = ["", f"{label}: {explanation}"]
        visual = key.endswith("_visual")
        local = key.startswith("local")
        if visual:
            extra += ["", "These match by appearance only. Check that the library copy is as good as your file first."]
            other = "remote_exact" if local else "local_exact"
            elsewhere = [p for p in paths if other in self.results[p].categories()]
            if elsewhere:
                extra += ["", f"{len(elsewhere)} of these also have an exact copy on the {'remote' if local else 'local'} server."]
        extra += ["", "For example:"] + [f"  {os.path.basename(p)}" for p in paths[:5]]
        if len(paths) > 5:
            extra.append(f"  …and {len(paths) - 5} more")
        self._confirm_and_recycle(
            paths,
            title=f"Delete: {label}",
            extra_lines=extra,
            warn_visual=visual,
        )

    def _confirm_and_recycle(
        self,
        paths: list[str],
        *,
        title: str,
        extra_lines: Optional[list[str]] = None,
        warn_visual: Optional[bool] = None,
    ) -> None:
        if not paths:
            return
        safe, library, last_remaining = recycle_candidates(self.results, paths)
        skipped = len(library) + len(last_remaining)
        if not safe:
            bits = []
            if library:
                bits.append(f"{len(library)} library cop{'y' if len(library) == 1 else 'ies'}")
            if last_remaining:
                bits.append(
                    f"{len(last_remaining)} that would leave no remaining copy"
                )
            messagebox.showinfo(
                title,
                "Nothing will be sent to the Recycle Bin.\n\nKept: " + " and ".join(bits) + ".",
            )
            return
        exact = [p for p in safe if self.results[p].exact_matches or self.results[p].remote_exact_matches]
        visual = len(safe) - len(exact)
        if warn_visual is None:
            warn_visual = visual > 0
        lines = [
            f"Send {len(safe)} non-PhotoStructure file(s) to the Recycle Bin?",
            "PhotoStructure library copies are kept.",
        ]
        if skipped:
            lines.append(
                f"{skipped} file(s) will be kept: library copies, or files whose only remaining copy is also in this delete."
            )
        remote_only = [p for p in safe if not self.results[p].matches and self.results[p].remote_matches]
        if remote_only:
            lines.append(f"{len(remote_only)} of these have a match only on the remote server.")
        lines.append(f"{len(exact)} have an exact (identical) copy in a library.")
        if visual:
            lines.append(f"{visual} match by appearance only: the library file is not identical.")
        if recycle_may_be_permanent(safe):
            lines += [
                "",
                "Windows may permanently delete files on a network or removable drive instead of sending them to the Recycle Bin.",
            ]
            warn_visual = True
        if extra_lines:
            lines.extend(extra_lines)
        if not messagebox.askyesno(
            title,
            "\n".join(lines),
            icon="warning" if warn_visual else "question",
            default="no",
        ):
            return
        self._delete_paths(safe)

    def _delete_paths(self, paths: list[str]) -> None:
        hwnd = None
        try:
            hwnd = int(self.root.winfo_id())
        except (tk.TclError, TypeError, ValueError):
            pass
        ok, err = recycle_files(paths, hwnd=hwnd)
        if not ok:
            messagebox.showerror("Delete", err or "Delete failed.")
            return
        for path in paths:
            result = self.results.get(path)
            if result is None:
                continue
            result.status = STATUS_DELETED
            result.matches = []
            result.remote_matches = []
            result.exists = False
        self._recount()
        self.refresh_table()
        self._update_summary()
        if self.selected_path:
            self.show_detail(self.selected_path)

    def _poll_photostructure_state(self) -> None:
        threading.Thread(target=self._refresh_ps_state, daemon=True).start()
        self.root.after(4000, self._poll_photostructure_state)

    def _refresh_ps_state(self) -> None:
        checked_at = time.monotonic()
        running = http_ok(base_url())
        local, _remote = cached_versions(network=True)
        self.ui_queue.put(("ps_state", (running, stable_update_available(network=False), local or "", checked_at)))
        self._queue_excluded_warning()

    def _software_update_available(self) -> bool:
        return stable_update_available(force=True)

    def open_local(self) -> None:
        webbrowser.open(base_url())

    def start_photostructure(self, *, open_when_ready: bool = False) -> None:
        if self.ps_running or self.ps_starting:
            if open_when_ready and self.ps_running:
                self.open_local()
            return
        self.ps_starting = True
        self._update_action_buttons()

        def work() -> None:
            if not http_ok(base_url()):
                self.ui_queue.put(("status", "Starting PhotoStructure…"))
                if not self._start_photostructure_process():
                    self.ui_queue.put(("ps_starting", False))
                    return
                deadline = time.monotonic() + 60
                while time.monotonic() < deadline:
                    if http_ok(base_url()):
                        break
                    time.sleep(0.4)
                else:
                    self.ui_queue.put(("ps_starting", False))
                    self.ui_queue.put(("status", "PhotoStructure did not become ready in time."))
                    return
            self._refresh_ps_state()
            if open_when_ready:
                self.ui_queue.put(("open_browser", None))

        threading.Thread(target=work, daemon=True).start()

    def start_and_open(self) -> None:
        self.start_photostructure(open_when_ready=True)

    def _shutdown_photostructure(self) -> bool:
        url = base_url()
        try:
            http_post(url + "admin/shutdown", timeout=10)
        except (urllib.error.URLError, TimeoutError, OSError) as exc:
            self.ui_queue.put(("status", f"Shutdown request failed: {exc}"))
            return False
        deadline = time.monotonic() + 60
        while time.monotonic() < deadline:
            if not http_ok(url, timeout=1.5):
                self.ui_queue.put(("status", "PhotoStructure has stopped."))
                return True
            time.sleep(0.5)
        self.ui_queue.put(("status", "PhotoStructure is still answering on the port."))
        return False

    def _invalidate_boot(self) -> None:
        self._boot_ready.clear()
        self._boot_started_ps = False
        self._exclude_scanned = False

    def _queue_excluded_warning(self) -> None:
        try:
            items = latest_excluded_items()
        except Exception:
            items = []
        self._exclude_scanned = True
        self.ui_queue.put(("exclude_warn", items))

    def _open_activity(self, _event: Any = None) -> None:
        webbrowser.open(activity_url())

    def _show_excluded_warning(self, items: list[tuple[str, str, bool]]) -> None:
        if not items:
            if self._exclude_text:
                self.exclude_frame.grid_remove()
                self._exclude_text = ""
            return
        n_files = sum(1 for _path, _reason, is_dir in items if not is_dir)
        n_dirs = sum(1 for _path, _reason, is_dir in items if is_dir)
        parts: list[str] = []
        if n_files:
            parts.append(f"{n_files} file" + ("s" if n_files != 1 else ""))
        if n_dirs:
            parts.append(f"{n_dirs} folder" + ("s" if n_dirs != 1 else ""))
        what = " and ".join(parts) if parts else "items"
        url = activity_url()
        text = f"PhotoStructure skipped or failed {what} during library sync. Click to open System Activity."
        if text == self._exclude_text:
            return
        self._exclude_text = text
        self.exclude_label.configure(text=text)
        self.exclude_frame.grid()
        self.log_status(f"PhotoStructure skipped or failed {what}. Open {url} for details.")

    def stop_photostructure(self) -> None:
        def work() -> None:
            self._invalidate_boot()
            self._shutdown_photostructure()

        threading.Thread(target=work, daemon=True).start()

    def _post_library_sync(self) -> bool:
        url = base_url() + "admin/sync/force-restart"
        deadline = time.monotonic() + 90
        last_status: Optional[int] = None
        while time.monotonic() < deadline:
            if self.cancel_event.is_set():
                self.ui_queue.put(("status", "Cancelled."))
                return False
            try:
                status, _body = http_post(url, timeout=15)
            except (urllib.error.URLError, TimeoutError, OSError) as exc:
                last_status = None
                self.ui_queue.put(("status", "Waiting for PhotoStructure before syncing…"))
                time.sleep(0.8)
                continue
            last_status = status
            if 200 <= status < 300:
                self.ui_queue.put(("status", "PhotoStructure is syncing all scanned folders."))
                return True
            if status in {502, 503, 504}:
                self.ui_queue.put(("status", "PhotoStructure is starting; waiting to sync…"))
                time.sleep(0.8)
                continue
            self.ui_queue.put(("status", f"Sync request returned HTTP {status}."))
            return False
        if last_status is None:
            self.ui_queue.put(("status", "Sync request failed: PhotoStructure did not become ready."))
        else:
            self.ui_queue.put(("status", f"Sync request failed: HTTP {last_status}"))
        return False

    def _install_update(self, stop_if_running: bool) -> bool:
        npx = find_tool("npx")
        if not npx:
            self.ui_queue.put(("status", "npx.cmd was not found."))
            return False
        if stop_if_running and http_ok(base_url()):
            if not self._shutdown_photostructure():
                self.ui_queue.put(("status", "Update cancelled because PhotoStructure is still running."))
                return False
        argv = [npx, "--yes", "--prefer-online", "photostructure@stable"]
        self.ui_queue.put(("status", "Updating PhotoStructure…"))
        try:
            proc = subprocess.Popen(
                argv,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                encoding="utf-8",
                errors="replace",
                **popen_kwargs(),
            )
        except OSError as exc:
            self.ui_queue.put(("status", f"Update failed: {exc}"))
            return False
        assert proc.stdout is not None
        for line in proc.stdout:
            if self.cancel_event.is_set():
                proc.terminate()
                self.ui_queue.put(("status", "Update cancelled."))
                return False
            self.ui_queue.put(("status", line.rstrip()))
        code = proc.wait()
        self.ui_queue.put(("status", f"Update finished with exit {code}"))
        return code == 0

    def update_photostructure(self) -> None:
        if not self.update_available:
            return
        running = http_ok(base_url())
        if running:
            if not messagebox.askyesno(
                "Update PhotoStructure",
                "PhotoStructure is running. Stop it so the update can replace files it is using?",
            ):
                return
        elif not messagebox.askyesno("Update PhotoStructure", "Download and install photostructure@stable?"):
            return

        def work() -> None:
            self._install_update(stop_if_running=running)

        threading.Thread(target=work, daemon=True).start()


def main() -> None:
    if len(sys.argv) >= 3 and sys.argv[1] == "--setup-signin":
        raise SystemExit(signin_console(sys.argv[2]))
    root = tk.Tk()
    app = KeepOrDeleteApp(root)
    if app.bench_enabled:
        root.after(300, app.run_benchmark)
    root.mainloop()


if __name__ == "__main__":
    main()
