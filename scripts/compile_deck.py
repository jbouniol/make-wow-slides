#!/usr/bin/env python3
"""Compile, patch, upgrade, or serve a modular /make-wow-slides deck (Option D).

Modes:
- Build (default): ``compile_deck.py --src <deck_dir> --out <Name.html>``
- Patch one slide: ``compile_deck.py --patch-slide <Name.html> --id <id> [--html F] [--css F] [--js F]``
- Upgrade runtime: ``compile_deck.py --upgrade <Old.html> [--out <New.html>] [--runtime-dir <dir>]``
- Serve locally:   ``--serve [PORT]`` (default 8765, strictly 127.0.0.1; also works with ``--html <Name.html>``)

Python 3.10+ stdlib only (optional PNG->WebP conversion via
``uv run --no-project --with pillow`` when ``--optimize-images`` is passed).
"""

from __future__ import annotations

import argparse
import base64
import html as html_lib
import http.server
import json
import mimetypes
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.parse
from functools import partial
from html.parser import HTMLParser
from pathlib import Path
from typing import Any

_SCRIPT_DIR = str(Path(__file__).resolve().parent)
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

from unpack_deck import (
    META_COMMENT_RE,
    SLIDE_CSS_BLOCK_RE,
    SLIDE_HTML_BLOCK_RE,
    SLIDE_JS_BLOCK_RE,
    UnpackError,
    parse_meta_comment,
    safe_resolve_under,
    unpack_html,
    validate_slide_id,
)

DEFAULT_RUNTIME_DIR = Path(__file__).resolve().parent.parent / "runtime"
REQUIRED_RUNTIME_FILES = (
    "shell.html",
    "base.css",
    "motion.css",
    "print.css",
    "engine.js",
    "presenter.html",
    "presenter.css",
    "presenter.js",
)

EXTRA_MIME_TYPES: dict[str, str] = {
    ".webp": "image/webp",
    ".woff2": "font/woff2",
    ".woff": "font/woff",
    ".ttf": "font/ttf",
    ".otf": "font/otf",
    ".svg": "image/svg+xml",
    ".avif": "image/avif",
    ".png": "image/png",
    ".jpg": "image/jpeg",
    ".jpeg": "image/jpeg",
    ".gif": "image/gif",
    ".ico": "image/x-icon",
    ".mp4": "video/mp4",
    ".webm": "video/webm",
    ".mp3": "audio/mpeg",
    ".ogg": "audio/ogg",
    ".wav": "audio/wav",
    ".json": "application/json",
    ".mjs": "text/javascript",
}

FONT_FORMATS: dict[str, str] = {
    ".woff2": "woff2",
    ".woff": "woff",
    ".ttf": "truetype",
    ".otf": "opentype",
}

SLIDES_CSS_REGION_BEGIN = "/* @wow:begin slides-css-region */"
SLIDES_CSS_REGION_END = "/* @wow:end slides-css-region */"
SLIDES_JS_REGION_BEGIN = "/* @wow:begin slides-js-region */"
SLIDES_JS_REGION_END = "/* @wow:end slides-js-region */"

_CSS_TOKEN_RE = re.compile(
    r"""/\*[\s\S]*?\*/|url\(\s*(?:"(?:\./)?(assets/[^"]+)"|'(?:\./)?(assets/[^']+)'|(?:\./)?(assets/[^)'"\s]+))\s*\)""",
    re.IGNORECASE,
)
_CSS_COMMENT_OR_STR_RE = re.compile(
    r"""/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'"""
)
_HTML_TAG_OR_COMMENT_RE = re.compile(
    r"""<!--[\s\S]*?-->|<([a-zA-Z][a-zA-Z0-9:-]*)((?:\s+(?:[^<>"']|"[^"]*"|'[^']*')*)?)(\s*/?)>"""
)
_HTML_LOCAL_ASSET_ATTR_RE = re.compile(
    r"""(\b(?:src|href|xlink:href)\s*=\s*)(["'])(?:\./)?(assets/[^"']+)\2""",
    re.IGNORECASE,
)
_SECTION_OPEN_RE = re.compile(
    r"""^<section\b((?:[^>"']|"[^"]*"|'[^']*')*)>""", re.IGNORECASE
)
_WOW_CONFIG_ASSIGN_RE = re.compile(r"const\s+__WOW_CONFIG__\s*=\s*\(")
_SCRIPT_BLOCK_RE = re.compile(r"<script\b([^>]*)>([\s\S]*?)</script>", re.IGNORECASE)
_SCRIPT_TYPE_RE = re.compile(
    r"""\btype\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>]+))""", re.IGNORECASE
)
_SCRIPT_SRC_RE = re.compile(r"\bsrc\s*=", re.IGNORECASE)
_CLOSE_SCRIPT_RE = re.compile(r"</(script)", re.IGNORECASE)
_CLOSE_STYLE_RE = re.compile(r"</style\b", re.IGNORECASE)
_IMPORTANT_RE = re.compile(r"!\s*important\b", re.IGNORECASE)
_RUNTIME_VERSION_RE = re.compile(
    r"""(?:WOW_RUNTIME_VERSION|RUNTIME_VERSION)\s*=\s*["']([^"']+)["']"""
)
_JS_MIME_TYPES = {
    "",
    "module",
    "text/javascript",
    "application/javascript",
    "text/ecmascript",
    "application/ecmascript",
}


class CompileError(Exception):
    """Raised on invalid deck input, missing assets/runtime, or failed syntax checks."""


def json_for_script(obj: Any) -> str:
    """Serialize ``obj`` safely for embedding inside an HTML ``<script>`` block."""
    return (
        json.dumps(obj, ensure_ascii=False)
        .replace("</", "<\\/")
        .replace("\u2028", "\\u2028")
        .replace("\u2029", "\\u2029")
    )


def json_for_html_comment(obj: Any) -> str:
    """Serialize ``obj`` safely for embedding inside an HTML ``<!-- ... -->`` comment."""
    return (
        json.dumps(obj, ensure_ascii=False, separators=(",", ":"))
        .replace("--", "\\u002d\\u002d")
        .replace("</", "<\\/")
    )


def single_pass_replace(
    text: str,
    pattern_map: list[tuple[str, str]],
) -> tuple[str, set[int]]:
    """Perform a single-pass regex substitution using ``(regex, replacement)`` pairs.

    Returns ``(updated_text, matched_indices)``. Replacement strings are returned
    verbatim (no backreference expansion, no recursive re-substitution).
    """
    parts = [f"(?P<__p{idx}>{pat})" for idx, (pat, _) in enumerate(pattern_map)]
    combined = re.compile("|".join(parts))
    matched: set[int] = set()

    def _repl(match: re.Match[str]) -> str:
        group_name = match.lastgroup
        if group_name is None:
            return match.group(0)
        idx = int(group_name[3:])
        matched.add(idx)
        return pattern_map[idx][1]

    return combined.sub(_repl, text), matched


def strip_css_comments(css: str) -> str:
    """Remove ``/* ... */`` CSS comments while preserving quoted strings."""

    def _repl(match: re.Match[str]) -> str:
        tok = match.group(0)
        return "" if tok.startswith("/*") else tok

    return _CSS_COMMENT_OR_STR_RE.sub(_repl, css)


def find_balanced_block_end(css: str, open_pattern: re.Pattern[str]) -> int | None:
    """Return index of the closing ``}`` for the first balanced block matching ``open_pattern``."""
    stripped = _CSS_COMMENT_OR_STR_RE.sub(
        lambda m: " " * len(m.group(0)) if m.group(0).startswith("/*") else m.group(0),
        css,
    )
    match = open_pattern.search(stripped)
    if not match:
        return None
    depth = 1
    pos = match.end()
    in_quote: str | None = None
    while pos < len(stripped) and depth > 0:
        ch = stripped[pos]
        if in_quote:
            if ch == "\\" and pos + 1 < len(stripped):
                pos += 2
                continue
            if ch == in_quote:
                in_quote = None
        elif ch in ("'", '"'):
            in_quote = ch
        elif ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
        pos += 1
    return pos - 1 if depth == 0 else None


def guess_mime(path: Path) -> str:
    suffix = path.suffix.lower()
    if suffix in EXTRA_MIME_TYPES:
        return EXTRA_MIME_TYPES[suffix]
    guessed, _ = mimetypes.guess_type(path.name)
    return guessed or "application/octet-stream"


def _convert_png_to_webp(src_path: Path, warnings: list[str]) -> bytes | None:
    uv_bin = shutil.which("uv")
    if not uv_bin:
        warnings.append(
            f"Cannot optimize '{src_path.name}' to WebP: `uv` not found in PATH."
        )
        return None
    code = (
        "import sys; from PIL import Image; "
        "im = Image.open(sys.argv[1]); "
        "im.save(sys.argv[2], format='WEBP', quality=82, method=4)"
    )
    with tempfile.TemporaryDirectory() as tmp:
        out_path = Path(tmp) / "out.webp"
        res = subprocess.run(
            [
                uv_bin,
                "run",
                "--no-project",
                "--with",
                "pillow",
                "python",
                "-c",
                code,
                str(src_path),
                str(out_path),
            ],
            check=False,
            capture_output=True,
            text=True,
        )
        if res.returncode != 0 or not out_path.is_file():
            detail = (res.stderr or res.stdout or "").strip().splitlines()
            tail = detail[-1] if detail else f"exit {res.returncode}"
            warnings.append(
                f"WebP conversion failed for '{src_path.name}' ({tail}); keeping PNG."
            )
            return None
        return out_path.read_bytes()


class AssetInliner:
    """Reads, optionally optimizes, caches, and base64-encodes local deck assets."""

    def __init__(
        self,
        base_dir: Path,
        *,
        max_png_kb: int,
        optimize_images: bool,
        warnings: list[str],
    ) -> None:
        self.base_dir = base_dir.resolve()
        self.max_png_bytes = max_png_kb * 1024
        self.max_png_kb = max_png_kb
        self.optimize_images = optimize_images
        self.warnings = warnings
        self._cache: dict[Path, tuple[str, str, int]] = {}
        self._warned_png: set[Path] = set()

    def load(self, rel_path: str) -> tuple[str, str, int]:
        """Return ``(effective_rel_path, data_uri, byte_length)`` for ``rel_path``."""
        try:
            resolved = safe_resolve_under(self.base_dir, rel_path)
        except ValueError as exc:
            raise CompileError(f"Unsafe asset path {rel_path!r}: {exc}") from exc
        if not resolved.is_file():
            raise CompileError(
                f"Missing asset file: {rel_path} (expected at {resolved})"
            )

        if resolved in self._cache:
            return self._cache[resolved]

        raw = resolved.read_bytes()
        clean_rel = rel_path.replace("\\", "/")
        while clean_rel.startswith("./"):
            clean_rel = clean_rel[2:]
        mime = guess_mime(resolved)
        eff_rel = clean_rel

        if resolved.suffix.lower() == ".png" and len(raw) > self.max_png_bytes:
            if self.optimize_images:
                webp = _convert_png_to_webp(resolved, self.warnings)
                if webp is not None and len(webp) < len(raw):
                    raw = webp
                    mime = "image/webp"
                    eff_rel = str(Path(clean_rel).with_suffix(".webp")).replace(
                        "\\", "/"
                    )
                elif resolved not in self._warned_png:
                    self._warned_png.add(resolved)
                    self.warnings.append(
                        f"PNG '{clean_rel}' is {len(raw) / 1024:.1f} KB (>{self.max_png_kb} KB) "
                        "and did not shrink under WebP conversion; consider compressing manually."
                    )
            elif resolved not in self._warned_png:
                self._warned_png.add(resolved)
                self.warnings.append(
                    f"PNG '{clean_rel}' is {len(raw) / 1024:.1f} KB (>{self.max_png_kb} KB); "
                    "convert to WebP/JPEG or pass --optimize-images."
                )

        b64 = base64.b64encode(raw).decode("ascii")
        entry = (eff_rel, f"data:{mime};base64,{b64}", len(raw))
        self._cache[resolved] = entry
        return entry

    def inline_css(self, css: str) -> str:
        def _repl(match: re.Match[str]) -> str:
            tok = match.group(0)
            if tok.startswith("/*"):
                return tok
            rel = match.group(1) or match.group(2) or match.group(3) or ""
            eff_rel, data_uri, _ = self.load(rel)
            return f'/* @wow:asset {eff_rel} */url("{data_uri}")'

        return _CSS_TOKEN_RE.sub(_repl, css)

    def inline_html(self, markup: str) -> str:
        def _repl_tag(match: re.Match[str]) -> str:
            tag_name = match.group(1)
            if tag_name is None:
                return match.group(0)
            attrs = match.group(2) or ""
            closing = match.group(3) or ""
            if not _HTML_LOCAL_ASSET_ATTR_RE.search(attrs):
                return match.group(0)

            primary_rel: str | None = None

            def _repl_attr(attr_m: re.Match[str]) -> str:
                nonlocal primary_rel
                eff_rel, data_uri, _ = self.load(attr_m.group(3))
                if primary_rel is None:
                    primary_rel = eff_rel
                return f'{attr_m.group(1)}"{data_uri}"'

            new_attrs = _HTML_LOCAL_ASSET_ATTR_RE.sub(_repl_attr, attrs)
            if primary_rel and not re.search(
                r"\bdata-wow-asset\s*=", new_attrs, re.IGNORECASE
            ):
                new_attrs += (
                    f' data-wow-asset="{html_lib.escape(primary_rel, quote=True)}"'
                )
            return f"<{tag_name}{new_attrs}{closing}>"

        return _HTML_TAG_OR_COMMENT_RE.sub(_repl_tag, markup)


def _check_important(css: str, label: str, warnings: list[str]) -> None:
    if _IMPORTANT_RE.search(strip_css_comments(css)):
        warnings.append(
            f"`!important` found in {label} — under CSS Cascade 5, layered `!important` "
            "inside @layer theme/slide overrides unlayered `@media print` `!important` rules."
        )


def _guard_style_close(css: str, label: str) -> str:
    if _CLOSE_STYLE_RE.search(css):
        raise CompileError(
            f"Forbidden `</style>` sequence found inside {label}; it would prematurely close the <style> block."
        )
    return css


def _guard_script_close(js: str, label: str, warnings: list[str]) -> str:
    if _CLOSE_SCRIPT_RE.search(js):
        warnings.append(f"Escaped literal `</script` inside {label} as `<\\/script`.")
        return _CLOSE_SCRIPT_RE.sub(r"<\/\1", js)
    return js


class _OpeningTagAttrParser(HTMLParser):
    """Parse attributes from a single opening HTML tag without regex pitfalls."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.attrs: dict[str, str] | None = None

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if self.attrs is None:
            parsed: dict[str, str] = {}
            for name, val in attrs:
                key = name.lower()
                if key not in parsed:
                    parsed[key] = "" if val is None else val
            self.attrs = parsed


def _parse_section_attrs(raw_attrs: str) -> dict[str, str]:
    """Return lowercased attribute mapping for a ``<section ...>`` opening tag."""
    parser = _OpeningTagAttrParser()
    parser.feed(f"<section{raw_attrs}>")
    parser.close()
    return parser.attrs or {}


def _prepare_slide_html(
    slide_id: str,
    raw_html: str,
    slide_meta: dict[str, Any],
    default_fx: str,
    inliner: AssetInliner,
    warnings: list[str],
    *,
    warn_step_mismatch: bool = True,
) -> str:
    inlined = inliner.inline_html(raw_html).strip()
    open_m = _SECTION_OPEN_RE.match(inlined)
    if open_m:
        raw_attrs = open_m.group(1)
        parsed_attrs = _parse_section_attrs(raw_attrs)
        if "data-slide-id" in parsed_attrs:
            found_id = parsed_attrs["data-slide-id"].strip()
            if found_id != slide_id:
                raise CompileError(
                    f"Slide '{slide_id}': <section> has mismatched data-slide-id={found_id!r}."
                )
        else:
            esc_id = html_lib.escape(slide_id, quote=True)
            inlined = (
                f'<section data-slide-id="{esc_id}"{raw_attrs}>'
                + inlined[open_m.end() :]
            )

        cls_val = parsed_attrs.get("class", "")
        if "slide" not in cls_val.split():
            warnings.append(
                f"Slide '{slide_id}': <section> class attribute is missing 'slide'."
            )

        if (
            warn_step_mismatch
            and "data-steps" in parsed_attrs
            and "steps" in slide_meta
        ):
            raw_steps = parsed_attrs["data-steps"].strip()
            expected_steps = int(slide_meta.get("steps", 0))
            if (
                raw_steps.isascii()
                and raw_steps.isdigit()
                and int(raw_steps) != expected_steps
            ):
                warnings.append(
                    f"Slide '{slide_id}': <section data-steps=\"{raw_steps}\"> differs from "
                    f"deck.json steps={expected_steps}."
                )
        return inlined

    extra_cls = str(slide_meta.get("class", "")).strip()
    cls_tokens = ["slide"] + [c for c in extra_cls.split() if c != "slide"]
    cls_esc = html_lib.escape(" ".join(cls_tokens), quote=True)
    steps = int(slide_meta.get("steps", 0))
    fx_esc = html_lib.escape(str(slide_meta.get("fx") or default_fx), quote=True)
    dark = "1" if slide_meta.get("dark") else "0"
    sid_esc = html_lib.escape(slide_id, quote=True)
    return (
        f'<section class="{cls_esc}" data-slide-id="{sid_esc}" '
        f'data-steps="{steps}" data-fx="{fx_esc}" data-dark="{dark}">\n'
        f"{inlined}\n"
        "</section>"
    )


def _format_slide_css_block(
    slide_id: str,
    raw_css: str,
    inliner: AssetInliner,
    warnings: list[str],
) -> str:
    label = f"slides/{slide_id}.css"
    _guard_style_close(raw_css, label)
    _check_important(raw_css, label, warnings)
    inlined = inliner.inline_css(raw_css).strip()
    if not inlined:
        return ""
    return (
        f'/* @wow:begin slide-css id="{slide_id}" */\n'
        f'@scope ([data-slide-id="{slide_id}"]) {{\n'
        f"{inlined}\n"
        "}\n"
        "/* @wow:end slide-css */"
    )


def _format_slide_js_block(slide_id: str, raw_js: str, warnings: list[str]) -> str:
    cleaned = _guard_script_close(raw_js, f"slides/{slide_id}.js", warnings).strip()
    if not cleaned:
        return ""
    return (
        f'/* @wow:begin slide-js id="{slide_id}" */\n'
        "(() => {\n"
        f"{cleaned}\n"
        "})();\n"
        "/* @wow:end slide-js */"
    )


def _load_runtime(runtime_dir: Path) -> dict[str, str]:
    rt = runtime_dir.resolve()
    missing = [name for name in REQUIRED_RUNTIME_FILES if not (rt / name).is_file()]
    if missing:
        raise CompileError(f"Missing runtime file(s) in {rt}: {', '.join(missing)}")
    return {
        name: (rt / name).read_text(encoding="utf-8") for name in REQUIRED_RUNTIME_FILES
    }


def _detect_runtime_version(
    runtime_dir: Path, runtime: dict[str, str], fallback: str
) -> str:
    version_file = runtime_dir / "VERSION"
    if version_file.is_file():
        val = version_file.read_text(encoding="utf-8").strip()
        if val:
            return val
    match = _RUNTIME_VERSION_RE.search(runtime["engine.js"])
    if match:
        return match.group(1)
    return fallback


def _load_speech(
    src_dir: Path,
    slides: list[dict[str, Any]],
    warnings: list[str],
) -> tuple[Any, list[dict[str, Any]], int | None, list[dict[str, Any]]]:
    """Load, validate, and sync ``speech.json`` with ``deck.json['slides']``.

    Returns ``(raw_speech, ordered_speech, speech_total_slot_sec, synced_slides)``.
    """
    speech_path = src_dir / "speech.json"
    raw_speech: Any = None
    speech_map: dict[str, dict[str, Any]] = {}
    speech_total_slot: int | None = None

    if speech_path.is_file():
        try:
            raw_speech = json.loads(speech_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as exc:
            raise CompileError(f"Invalid JSON in {speech_path}: {exc}") from exc
        if not isinstance(raw_speech, dict):
            raise CompileError("speech.json must be a JSON object.")

        if isinstance(raw_speech.get("totalSlotSec"), (int, float)) and not isinstance(
            raw_speech.get("totalSlotSec"), bool
        ):
            speech_total_slot = int(raw_speech["totalSlotSec"])

        if "slides" in raw_speech and isinstance(raw_speech["slides"], dict):
            entries = raw_speech["slides"]
        else:
            entries = {
                k: v
                for k, v in raw_speech.items()
                if not (k == "totalSlotSec" and not isinstance(v, dict))
            }

        for sid, entry in entries.items():
            if not isinstance(entry, dict):
                raise CompileError(
                    f"speech.json entry for '{sid}' must be a JSON object."
                )
            speech_map[sid] = entry

    slide_ids = [s["id"] for s in slides]
    slide_id_set = set(slide_ids)
    unknown = [sid for sid in speech_map if sid not in slide_id_set]
    if unknown:
        warnings.append(
            f"speech.json contains unknown slide ID(s) not in deck.json: {', '.join(unknown)}."
        )

    ordered_speech: list[dict[str, Any]] = []
    synced_slides: list[dict[str, Any]] = []
    has_speech = bool(speech_map)

    for slide in slides:
        sid = slide["id"]
        steps = int(slide.get("steps", 0))
        synced = dict(slide)

        if has_speech and sid in speech_map:
            entry = dict(speech_map[sid])
            clicks = int(entry.get("clicks", 0))
            if clicks != steps:
                raise CompileError(
                    f"Speech/step mismatch on slide '{sid}': "
                    f"speech.json clicks={clicks} != deck.json steps={steps}."
                )
            raw_speaker = entry.get("speaker")
            speaker = (
                str(raw_speaker)
                if raw_speaker is not None and str(raw_speaker) != ""
                else str(slide.get("speaker", ""))
            )
            raw_dur = entry.get("durationSec")
            dur_sec = (
                int(raw_dur)
                if raw_dur is not None
                else int(slide.get("durationSec", 45))
            )
            entry["id"] = sid
            entry["title"] = entry.get("title") or slide.get("title", "")
            entry["speaker"] = speaker
            entry["durationSec"] = dur_sec
            entry["clicks"] = clicks
            if "duration" not in entry:
                entry["duration"] = f"{dur_sec // 60}:{dur_sec % 60:02d}"
            ordered_speech.append(entry)
            synced["speaker"] = speaker
            synced["durationSec"] = dur_sec
        elif has_speech:
            warnings.append(
                f"Slide '{sid}' is missing from speech.json; inserting empty placeholder entry."
            )
            dur_sec = int(slide.get("durationSec", 45))
            ordered_speech.append(
                {
                    "id": sid,
                    "title": slide.get("title", ""),
                    "speaker": str(slide.get("speaker", "")),
                    "durationSec": dur_sec,
                    "duration": f"{dur_sec // 60}:{dur_sec % 60:02d}",
                    "clicks": steps,
                    "bridge": "",
                    "paragraphs": [],
                }
            )

        synced_slides.append(synced)

    return (
        raw_speech if has_speech else None,
        ordered_speech,
        speech_total_slot,
        synced_slides,
    )


def _build_offline_fonts_css(
    deck_data: dict[str, Any],
    inliner: AssetInliner,
    max_font_kb: int,
    warnings: list[str],
) -> str:
    fonts = deck_data.get("fonts") or {}
    offline = fonts.get("offline") or []
    if not offline:
        return ""
    rules: list[str] = []
    total_bytes = 0
    for item in offline:
        if not isinstance(item, dict) or not item.get("family") or not item.get("src"):
            raise CompileError(
                "Each fonts.offline entry must be an object with 'family' and 'src'."
            )
        src_rel = str(item["src"])
        eff_rel, data_uri, size_bytes = inliner.load(src_rel)
        total_bytes += size_bytes
        family = str(item["family"]).replace("\\", "\\\\").replace('"', '\\"')
        weight = str(item.get("weight", "400"))
        style = str(item.get("style", "normal"))
        display = str(item.get("display", "swap"))
        fmt = FONT_FORMATS.get(Path(src_rel).suffix.lower(), "woff2")
        rules.append(
            "@font-face {\n"
            f'  font-family: "{family}";\n'
            f'  src: /* @wow:asset {eff_rel} */url("{data_uri}") format("{fmt}");\n'
            f"  font-weight: {weight};\n"
            f"  font-style: {style};\n"
            f"  font-display: {display};\n"
            "}"
        )

    if total_bytes > max_font_kb * 1024:
        warnings.append(
            f"Total offline font size is {total_bytes / 1024:.1f} KB "
            f"(exceeds --max-font-kb={max_font_kb} KB); subset or trim font weights."
        )
    return (
        "/* @wow:begin offline-fonts */\n"
        + "\n".join(rules)
        + "\n/* @wow:end offline-fonts */"
    )


def _build_head_extra(deck_data: dict[str, Any]) -> str:
    fonts = deck_data.get("fonts") or {}
    google = fonts.get("google") or []
    links = [
        f'<link rel="stylesheet" href="{html_lib.escape(str(url).strip(), quote=True)}">'
        for url in google
        if str(url).strip()
    ]
    return "\n".join(links)


def _run_node_check(
    js_blocks: list[tuple[str, str, bool]],
    warnings: list[str],
) -> None:
    """Run ``node --check`` on ``(label, source, is_module)`` blocks."""
    node = shutil.which("node")
    if not node:
        warnings.append("`node` not found in PATH; skipped JS syntax check.")
        return
    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        for idx, (label, source, is_module) in enumerate(js_blocks, 1):
            if not source.strip():
                continue
            ext = ".mjs" if is_module else ".js"
            script_file = tmp_dir / f"check_{idx}{ext}"
            script_file.write_text(source, encoding="utf-8")
            cmd = (
                [node, "--input-type=module", "--check", str(script_file)]
                if is_module
                else [node, "--check", str(script_file)]
            )
            res = subprocess.run(cmd, check=False, capture_output=True, text=True)
            if res.returncode != 0:
                detail = (res.stderr or res.stdout).strip()
                raise CompileError(f"JS syntax error in {label}:\n{detail}")


def _extract_inline_js(html_text: str) -> list[tuple[str, str, bool]]:
    blocks: list[tuple[str, str, bool]] = []
    for idx, match in enumerate(_SCRIPT_BLOCK_RE.finditer(html_text), 1):
        attrs = match.group(1) or ""
        if _SCRIPT_SRC_RE.search(attrs):
            continue
        type_m = _SCRIPT_TYPE_RE.search(attrs)
        script_type = (
            next((g for g in type_m.groups() if g is not None), "").strip().lower()
            if type_m
            else ""
        )
        if script_type not in _JS_MIME_TYPES:
            continue
        blocks.append(
            (f"compiled <script> #{idx}", match.group(2), script_type == "module")
        )
    return blocks


def build_deck(
    src_dir: Path,
    out_path: Path,
    *,
    runtime_dir: Path = DEFAULT_RUNTIME_DIR,
    speech_out: Path | None = None,
    skip_js_check: bool = False,
    max_font_kb: int = 350,
    max_png_kb: int = 100,
    optimize_images: bool = False,
    prefer_runtime_version: bool = False,
) -> dict[str, Any]:
    """Compile a modular deck directory into a single self-contained HTML file."""
    src = src_dir.resolve()
    deck_json_path = src / "deck.json"
    if not deck_json_path.is_file():
        raise CompileError(f"deck.json not found in {src}")

    try:
        deck_data = json.loads(deck_json_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise CompileError(f"Invalid JSON in {deck_json_path}: {exc}") from exc
    if not isinstance(deck_data, dict):
        raise CompileError("deck.json must be a JSON object.")

    slides = deck_data.get("slides")
    if not isinstance(slides, list) or not slides:
        raise CompileError("deck.json 'slides' must be a non-empty list.")

    seen_ids: set[str] = set()
    for idx, slide in enumerate(slides, 1):
        if not isinstance(slide, dict) or not slide.get("id"):
            raise CompileError(
                f"deck.json slides[{idx - 1}] must be an object with 'id'."
            )
        try:
            sid = validate_slide_id(str(slide["id"]))
        except ValueError as exc:
            raise CompileError(str(exc)) from exc
        if sid in seen_ids:
            raise CompileError(f"Duplicate slide ID in deck.json: {sid!r}")
        seen_ids.add(sid)

    warnings: list[str] = []
    runtime = _load_runtime(runtime_dir)
    deck_rt_ver = str(deck_data.get("runtimeVersion") or "1.0.0")
    runtime_version = (
        _detect_runtime_version(runtime_dir.resolve(), runtime, deck_rt_ver)
        if prefer_runtime_version
        else deck_rt_ver
    )
    if prefer_runtime_version:
        deck_data = dict(deck_data)
        deck_data["runtimeVersion"] = runtime_version

    raw_speech, ordered_speech, speech_total_slot, synced_slides = _load_speech(
        src, slides, warnings
    )

    inliner = AssetInliner(
        src,
        max_png_kb=max_png_kb,
        optimize_images=optimize_images,
        warnings=warnings,
    )

    offline_fonts_css = _build_offline_fonts_css(
        deck_data, inliner, max_font_kb, warnings
    )

    tokens_raw = (
        (src / "tokens.css").read_text(encoding="utf-8")
        if (src / "tokens.css").is_file()
        else ""
    )
    _guard_style_close(tokens_raw, "tokens.css")
    tokens_inlined = inliner.inline_css(tokens_raw).strip()
    tokens_parts: list[str] = []
    if offline_fonts_css:
        tokens_parts.append(offline_fonts_css)
    tokens_parts.append(
        f"/* @wow:begin tokens */\n{tokens_inlined}\n/* @wow:end tokens */"
        if tokens_inlined
        else "/* @wow:begin tokens */\n/* @wow:end tokens */"
    )
    tokens_section = "\n".join(tokens_parts)

    theme_raw = (
        (src / "theme.css").read_text(encoding="utf-8")
        if (src / "theme.css").is_file()
        else ""
    )
    _guard_style_close(theme_raw, "theme.css")
    _check_important(theme_raw, "theme.css", warnings)
    theme_inlined = inliner.inline_css(theme_raw).strip()
    theme_section = (
        f"/* @wow:begin theme */\n{theme_inlined}\n/* @wow:end theme */"
        if theme_inlined
        else "/* @wow:begin theme */\n/* @wow:end theme */"
    )

    default_fx = str(deck_data.get("defaultFx") or "glide")
    slides_dir = src / "slides"
    slide_html_blocks: list[str] = []
    slide_css_blocks: list[str] = []
    slide_js_blocks: list[str] = []

    for slide in synced_slides:
        sid = slide["id"]
        html_file = slides_dir / f"{sid}.html"
        if not html_file.is_file():
            raise CompileError(f"Missing required slide file: slides/{sid}.html")
        section = _prepare_slide_html(
            sid,
            html_file.read_text(encoding="utf-8"),
            slide,
            default_fx,
            inliner,
            warnings,
        )
        slide_html_blocks.append(
            f'<!-- @wow:begin slide id="{sid}" -->\n{section}\n<!-- @wow:end slide -->'
        )

        css_file = slides_dir / f"{sid}.css"
        if css_file.is_file():
            css_block = _format_slide_css_block(
                sid, css_file.read_text(encoding="utf-8"), inliner, warnings
            )
            if css_block:
                slide_css_blocks.append(css_block)

        js_file = slides_dir / f"{sid}.js"
        if js_file.is_file():
            js_block = _format_slide_js_block(
                sid, js_file.read_text(encoding="utf-8"), warnings
            )
            if js_block:
                slide_js_blocks.append(js_block)

    slides_css_inner = "\n\n".join(slide_css_blocks)
    slides_css_section = (
        f"{SLIDES_CSS_REGION_BEGIN}\n{slides_css_inner}\n{SLIDES_CSS_REGION_END}"
        if slides_css_inner
        else f"{SLIDES_CSS_REGION_BEGIN}\n{SLIDES_CSS_REGION_END}"
    )

    slides_js_inner = "\n\n".join(slide_js_blocks)
    slides_js_section = (
        f"{SLIDES_JS_REGION_BEGIN}\n{slides_js_inner}\n{SLIDES_JS_REGION_END}"
        if slides_js_inner
        else f"{SLIDES_JS_REGION_BEGIN}\n{SLIDES_JS_REGION_END}"
    )

    vendor_blocks: list[str] = []
    for rel_vendor in deck_data.get("vendorJs") or []:
        rel_str = str(rel_vendor).strip().replace("\\", "/")
        if any(bad in rel_str for bad in ('"', "\n", "\r", "*/")):
            raise CompileError(f"Invalid vendorJs path {rel_str!r}.")
        try:
            vendor_path = safe_resolve_under(src, rel_str)
        except ValueError as exc:
            raise CompileError(f"Unsafe vendorJs path {rel_str!r}: {exc}") from exc
        if not vendor_path.is_file():
            raise CompileError(f"Missing vendorJs file: {rel_str}")
        vendor_code = _guard_script_close(
            vendor_path.read_text(encoding="utf-8"), rel_str, warnings
        ).strip()
        vendor_blocks.append(
            f'/* @wow:begin vendor-js name="{rel_str}" */\n'
            f"{vendor_code}\n"
            "/* @wow:end vendor-js */"
        )
    vendor_js_section = "\n\n".join(vendor_blocks)

    total_slot_sec = (
        speech_total_slot
        if speech_total_slot is not None
        else deck_data.get("totalSlotSec")
    )
    config_payload: dict[str, Any] = {
        k: v for k, v in deck_data.items() if k not in ("fonts", "vendorJs")
    }
    config_payload.update(
        {
            "title": deck_data.get("title", ""),
            "lang": deck_data.get("lang", "en"),
            "deckId": deck_data.get("deckId", ""),
            "runtimeVersion": runtime_version,
            "defaultFx": default_fx,
            "slides": synced_slides,
        }
    )
    if total_slot_sec is not None:
        config_payload["totalSlotSec"] = int(total_slot_sec)

    engine_map: list[tuple[str, str]] = [
        (r"/\*__WOW_CONFIG_JSON__\*/\s*null", json_for_script(config_payload)),
        (r"/\*__WOW_SPEECH_JSON__\*/\s*\[\]", json_for_script(ordered_speech)),
        (
            r'/\*__WOW_PRESENTER_HTML_JSON__\*/\s*(?:""|\'\')',
            json_for_script(runtime["presenter.html"]),
        ),
        (
            r'/\*__WOW_PRESENTER_CSS_JSON__\*/\s*(?:""|\'\')',
            json_for_script(runtime["presenter.css"]),
        ),
        (
            r'/\*__WOW_PRESENTER_JS_JSON__\*/\s*(?:""|\'\')',
            json_for_script(runtime["presenter.js"]),
        ),
    ]
    engine_labels = (
        "__WOW_CONFIG_JSON__",
        "__WOW_SPEECH_JSON__",
        "__WOW_PRESENTER_HTML_JSON__",
        "__WOW_PRESENTER_CSS_JSON__",
        "__WOW_PRESENTER_JS_JSON__",
    )
    compiled_engine, engine_hits = single_pass_replace(runtime["engine.js"], engine_map)
    for idx, label in enumerate(engine_labels):
        if idx not in engine_hits:
            warnings.append(f"Runtime sentinel {label} was not found in engine.js.")
    compiled_engine = _guard_script_close(
        compiled_engine, "runtime/engine.js", warnings
    )

    meta_payload: dict[str, Any] = {
        "format": "wow-deck-meta",
        "version": 1,
        "deck": deck_data,
    }
    if raw_speech is not None:
        meta_payload["speech"] = raw_speech
    meta_comment = f"<!-- @wow:meta {json_for_html_comment(meta_payload)} -->"

    lang_esc = html_lib.escape(str(deck_data.get("lang") or "en"), quote=True)
    title_esc = html_lib.escape(
        str(deck_data.get("title") or "Untitled Deck"), quote=True
    )
    body_cls_esc = html_lib.escape(str(deck_data.get("bodyClass") or ""), quote=True)

    shell_pairs: list[tuple[str, str]] = [
        (re.escape("<!--__WOW_HEAD_EXTRA__-->"), _build_head_extra(deck_data)),
        (re.escape("<!--__WOW_META_COMMENT__-->"), meta_comment),
        (re.escape("<!--__WOW_SLIDES_HTML__-->"), "\n\n".join(slide_html_blocks)),
        (re.escape("/*__WOW_TOKENS_CSS__*/"), tokens_section),
        (re.escape("/*__WOW_BASE_CSS__*/"), runtime["base.css"].strip()),
        (re.escape("/*__WOW_MOTION_CSS__*/"), runtime["motion.css"].strip()),
        (re.escape("/*__WOW_THEME_CSS__*/"), theme_section),
        (re.escape("/*__WOW_SLIDES_CSS__*/"), slides_css_section),
        (re.escape("/*__WOW_PRINT_CSS__*/"), runtime["print.css"].strip()),
        (re.escape("/*__WOW_VENDOR_JS__*/"), vendor_js_section),
        (re.escape("/*__WOW_ENGINE_JS__*/"), compiled_engine.strip()),
        (re.escape("/*__WOW_SLIDES_JS__*/"), slides_js_section),
        (re.escape("__WOW_BODY_CLASS__"), body_cls_esc),
        (re.escape("__WOW_TITLE__"), title_esc),
        (re.escape("__WOW_LANG__"), lang_esc),
    ]
    shell_labels = (
        "__WOW_HEAD_EXTRA__",
        "__WOW_META_COMMENT__",
        "__WOW_SLIDES_HTML__",
        "__WOW_TOKENS_CSS__",
        "__WOW_BASE_CSS__",
        "__WOW_MOTION_CSS__",
        "__WOW_THEME_CSS__",
        "__WOW_SLIDES_CSS__",
        "__WOW_PRINT_CSS__",
        "__WOW_VENDOR_JS__",
        "__WOW_ENGINE_JS__",
        "__WOW_SLIDES_JS__",
        "__WOW_BODY_CLASS__",
        "__WOW_TITLE__",
        "__WOW_LANG__",
    )
    compiled_html, shell_hits = single_pass_replace(runtime["shell.html"], shell_pairs)
    for idx, label in enumerate(shell_labels):
        if idx not in shell_hits:
            warnings.append(f"Runtime sentinel {label} was not found in shell.html.")

    if not skip_js_check:
        checks = _extract_inline_js(compiled_html)
        checks.append(("runtime/presenter.js", runtime["presenter.js"], False))
        _run_node_check(checks, warnings)

    resolved_out = out_path.resolve()
    resolved_out.parent.mkdir(parents=True, exist_ok=True)
    resolved_out.write_text(compiled_html, encoding="utf-8")

    if speech_out is not None:
        resolved_speech = speech_out.resolve()
        resolved_speech.parent.mkdir(parents=True, exist_ok=True)
        resolved_speech.write_text(
            json.dumps(ordered_speech, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )

    total_spoken_sec = (
        sum(int(item.get("durationSec", 45)) for item in ordered_speech)
        if ordered_speech
        else None
    )
    return {
        "out": resolved_out,
        "size_bytes": resolved_out.stat().st_size,
        "slide_count": len(synced_slides),
        "total_spoken_sec": total_spoken_sec,
        "runtime_version": runtime_version,
        "warnings": warnings,
        "speech_out": speech_out.resolve() if speech_out is not None else None,
    }


def _replace_or_insert_block(
    html_text: str,
    slide_id: str,
    slide_order: list[str],
    block_re: re.Pattern[str],
    new_block: str,
    region_end_marker: str,
    fallback_insert_pos: int | None,
    kind_label: str,
) -> str:
    matches = list(block_re.finditer(html_text))
    by_id = {m.group(1): m for m in matches}

    if slide_id in by_id:
        match = by_id[slide_id]
        if new_block:
            return html_text[: match.start()] + new_block + html_text[match.end() :]
        start = match.start()
        end = match.end()
        while start > 0 and html_text[start - 1] in "\r\n":
            start -= 1
            if end < len(html_text) and html_text[end] in "\r\n":
                break
        return html_text[:start] + html_text[end:]

    if not new_block:
        return html_text

    target_idx = slide_order.index(slide_id)
    for later_id in slide_order[target_idx + 1 :]:
        if later_id in by_id:
            pos = by_id[later_id].start()
            return html_text[:pos] + new_block + "\n\n" + html_text[pos:]

    for earlier_id in reversed(slide_order[:target_idx]):
        if earlier_id in by_id:
            pos = by_id[earlier_id].end()
            return html_text[:pos] + "\n\n" + new_block + html_text[pos:]

    region_pos = html_text.find(region_end_marker)
    if region_pos != -1:
        prefix = html_text[:region_pos]
        sep = "" if prefix.endswith("\n") else "\n"
        return prefix + sep + new_block + "\n" + html_text[region_pos:]

    if fallback_insert_pos is not None:
        prefix = html_text[:fallback_insert_pos]
        sep = "\n" if prefix and not prefix.endswith("\n") else ""
        return prefix + sep + new_block + "\n" + html_text[fallback_insert_pos:]

    raise CompileError(
        f"Could not find an insertion region for {kind_label} of slide '{slide_id}'."
    )


def _infer_asset_base(frag_path: Path, explicit_src: Path | None) -> Path:
    if explicit_src is not None:
        return explicit_src.resolve()
    parent = frag_path.resolve().parent
    return parent.parent if parent.name == "slides" else parent


_UNSET = object()


def _extract_section_updates(raw_html: str) -> dict[str, Any] | None:
    """Extract slide metadata overrides from a raw ``<section>`` fragment.

    Returns ``None`` when ``raw_html`` is an inner-HTML fragment (not starting
    with ``<section>``) so ``deck.json`` metadata and ``defaultFx`` inheritance
    stay untouched. Absent or empty optional attributes map to ``_UNSET`` so
    removing ``data-dark``, ``data-fx``, or ``data-steps`` clears stale overrides.
    """
    open_m = _SECTION_OPEN_RE.match(raw_html.strip())
    if not open_m:
        return None
    parsed_attrs = _parse_section_attrs(open_m.group(1))
    updates: dict[str, Any] = {}

    if "data-steps" in parsed_attrs:
        raw_steps = parsed_attrs["data-steps"].strip()
        if not raw_steps:
            updates["steps"] = _UNSET
        elif raw_steps.isascii() and raw_steps.isdigit():
            updates["steps"] = int(raw_steps)
    else:
        updates["steps"] = _UNSET

    if "data-fx" in parsed_attrs:
        raw_fx = parsed_attrs["data-fx"].strip()
        updates["fx"] = raw_fx if raw_fx else _UNSET
    else:
        updates["fx"] = _UNSET

    if "data-dark" in parsed_attrs:
        raw_dark = parsed_attrs["data-dark"].strip()
        if not raw_dark:
            updates["dark"] = _UNSET
        elif raw_dark in ("0", "1"):
            updates["dark"] = raw_dark == "1"
    else:
        updates["dark"] = _UNSET

    return updates


def _apply_slide_updates(item: dict[str, Any], updates: dict[str, Any]) -> bool:
    """Apply ``updates`` (including ``_UNSET`` removals) to a slide metadata dict."""
    changed = False
    for key, val in updates.items():
        if val is _UNSET:
            if key in item:
                del item[key]
                changed = True
        elif item.get(key) != val:
            item[key] = val
            changed = True
    return changed


def _find_engine_config_match(html_text: str) -> re.Match[str] | None:
    """Locate ``const __WOW_CONFIG__ = (`` inside the compiled runtime ``<script>``."""
    for script_m in _SCRIPT_BLOCK_RE.finditer(html_text):
        attrs = script_m.group(1) or ""
        if _SCRIPT_SRC_RE.search(attrs):
            continue
        type_m = _SCRIPT_TYPE_RE.search(attrs)
        script_type = (
            next((g for g in type_m.groups() if g is not None), "").strip().lower()
            if type_m
            else ""
        )
        if script_type not in _JS_MIME_TYPES:
            continue
        body = script_m.group(2)
        if "WOW_RUNTIME_VERSION" not in body:
            continue
        slides_js_pos = body.find(SLIDES_JS_REGION_BEGIN)
        search_end = (
            script_m.start(2) + slides_js_pos
            if slides_js_pos != -1
            else script_m.end(2)
        )
        cfg_m = _WOW_CONFIG_ASSIGN_RE.search(html_text, script_m.start(2), search_end)
        if cfg_m:
            return cfg_m
    return None


def _sync_patched_slide_metadata(
    html_text: str,
    slide_id: str,
    updates: dict[str, Any] | None,
    warnings: list[str],
) -> str:
    """Sync patched ``<section>`` metadata into ``@wow:meta`` and ``__WOW_CONFIG__``."""
    if not updates:
        return html_text

    meta_m = META_COMMENT_RE.search(html_text)
    if meta_m:
        try:
            meta = json.loads(meta_m.group(1))
        except json.JSONDecodeError:
            meta = None
        if isinstance(meta, dict) and isinstance(meta.get("deck"), dict):
            slides = meta["deck"].get("slides")
            if isinstance(slides, list):
                changed = False
                for item in slides:
                    if isinstance(item, dict) and item.get("id") == slide_id:
                        changed = _apply_slide_updates(item, updates)
                        break
                if "steps" in updates and isinstance(meta.get("speech"), dict):
                    effective_steps = (
                        0 if updates["steps"] is _UNSET else int(updates["steps"])
                    )
                    raw_speech = meta["speech"]
                    entries = (
                        raw_speech["slides"]
                        if isinstance(raw_speech.get("slides"), dict)
                        else raw_speech
                    )
                    sp_entry = entries.get(slide_id)
                    if isinstance(sp_entry, dict):
                        sp_clicks = int(sp_entry.get("clicks", 0))
                        if sp_clicks != effective_steps:
                            warnings.append(
                                f"Slide '{slide_id}': patched data-steps={effective_steps} "
                                f"differs from embedded speech clicks={sp_clicks}; "
                                "update speech.json and recompile (subsequent --upgrade "
                                "will fail until clicks matches steps)."
                            )
                if changed:
                    new_comment = f"<!-- @wow:meta {json_for_html_comment(meta)} -->"
                    html_text = (
                        html_text[: meta_m.start()]
                        + new_comment
                        + html_text[meta_m.end() :]
                    )

    cfg_m = _find_engine_config_match(html_text)
    if cfg_m:
        start = cfg_m.end()
        while start < len(html_text) and html_text[start].isspace():
            start += 1
        if start < len(html_text) and html_text[start] == "{":
            try:
                config_obj, end = json.JSONDecoder().raw_decode(html_text, start)
            except json.JSONDecodeError:
                config_obj = None
                end = start
            if isinstance(config_obj, dict) and isinstance(
                config_obj.get("slides"), list
            ):
                cfg_changed = False
                for item in config_obj["slides"]:
                    if isinstance(item, dict) and item.get("id") == slide_id:
                        cfg_changed = _apply_slide_updates(item, updates)
                        break
                if cfg_changed:
                    html_text = (
                        html_text[:start]
                        + json_for_script(config_obj)
                        + html_text[end:]
                    )

    return html_text


def patch_slide(
    target_html_path: Path,
    slide_id: str,
    *,
    html_file: Path | None = None,
    css_file: Path | None = None,
    js_file: Path | None = None,
    out_path: Path | None = None,
    src_dir: Path | None = None,
    skip_js_check: bool = False,
    max_png_kb: int = 100,
    optimize_images: bool = False,
) -> dict[str, Any]:
    """Patch a single slide's HTML, CSS, and/or JS inside a compiled deck."""
    try:
        sid = validate_slide_id(slide_id)
    except ValueError as exc:
        raise CompileError(str(exc)) from exc

    if html_file is None and css_file is None and js_file is None:
        raise CompileError(
            "--patch-slide requires at least one of --html, --css, or --js."
        )

    src_html = target_html_path.resolve()
    if not src_html.is_file():
        raise CompileError(f"Target HTML file not found: {src_html}")

    text = src_html.read_text(encoding="utf-8")
    slide_matches = list(SLIDE_HTML_BLOCK_RE.finditer(text))
    slide_order = [m.group(1) for m in slide_matches]
    if sid not in slide_order:
        raise CompileError(
            f'Slide marker <!-- @wow:begin slide id="{sid}" --> not found in {src_html.name}.'
        )

    warnings: list[str] = []
    updated_parts: list[str] = []

    slide_meta: dict[str, Any] = {}
    default_fx = "glide"
    try:
        meta = parse_meta_comment(text)
    except UnpackError as exc:
        warnings.append(
            f"Could not parse @wow:meta ({exc}); using default section attributes."
        )
        meta = None
    if meta and isinstance(meta.get("deck"), dict):
        deck = meta["deck"]
        default_fx = str(deck.get("defaultFx") or "glide")
        for item in deck.get("slides") or []:
            if isinstance(item, dict) and item.get("id") == sid:
                slide_meta = item
                break

    if html_file is not None:
        hf = html_file.resolve()
        if not hf.is_file():
            raise CompileError(f"Slide HTML fragment not found: {hf}")
        inliner = AssetInliner(
            _infer_asset_base(hf, src_dir),
            max_png_kb=max_png_kb,
            optimize_images=optimize_images,
            warnings=warnings,
        )
        raw_slide_html = hf.read_text(encoding="utf-8")
        section = _prepare_slide_html(
            sid,
            raw_slide_html,
            slide_meta,
            default_fx,
            inliner,
            warnings,
            warn_step_mismatch=False,
        )
        target_m = next(m for m in slide_matches if m.group(1) == sid)
        new_block = (
            f'<!-- @wow:begin slide id="{sid}" -->\n{section}\n<!-- @wow:end slide -->'
        )
        text = text[: target_m.start()] + new_block + text[target_m.end() :]
        section_updates = _extract_section_updates(raw_slide_html)
        text = _sync_patched_slide_metadata(text, sid, section_updates, warnings)
        updated_parts.append("html")

    if css_file is not None:
        cf = css_file.resolve()
        if not cf.is_file():
            raise CompileError(f"Slide CSS file not found: {cf}")
        inliner = AssetInliner(
            _infer_asset_base(cf, src_dir),
            max_png_kb=max_png_kb,
            optimize_images=optimize_images,
            warnings=warnings,
        )
        new_css_block = _format_slide_css_block(
            sid, cf.read_text(encoding="utf-8"), inliner, warnings
        )
        layer_end = find_balanced_block_end(
            text, re.compile(r"@layer\s+slide\s*\{", re.IGNORECASE)
        )
        text = _replace_or_insert_block(
            text,
            sid,
            slide_order,
            SLIDE_CSS_BLOCK_RE,
            new_css_block,
            SLIDES_CSS_REGION_END,
            layer_end,
            "slide-css",
        )
        updated_parts.append("css")

    if js_file is not None:
        jf = js_file.resolve()
        if not jf.is_file():
            raise CompileError(f"Slide JS file not found: {jf}")
        new_js_block = _format_slide_js_block(
            sid, jf.read_text(encoding="utf-8"), warnings
        )
        close_matches = list(re.finditer(r"</script\s*>", text, re.IGNORECASE))
        js_fallback = close_matches[-1].start() if close_matches else None
        text = _replace_or_insert_block(
            text,
            sid,
            slide_order,
            SLIDE_JS_BLOCK_RE,
            new_js_block,
            SLIDES_JS_REGION_END,
            js_fallback,
            "slide-js",
        )
        updated_parts.append("js")
        if not skip_js_check:
            _run_node_check(_extract_inline_js(text), warnings)

    dest = (out_path or src_html).resolve()
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(text, encoding="utf-8")
    return {
        "out": dest,
        "size_bytes": dest.stat().st_size,
        "slide_id": sid,
        "parts": updated_parts,
        "warnings": warnings,
    }


def upgrade_deck(
    old_html_path: Path,
    out_path: Path | None = None,
    *,
    runtime_dir: Path = DEFAULT_RUNTIME_DIR,
    speech_out: Path | None = None,
    skip_js_check: bool = False,
    max_font_kb: int = 350,
    max_png_kb: int = 100,
    optimize_images: bool = False,
) -> dict[str, Any]:
    """Unpack an existing compiled HTML deck and recompile against the latest runtime."""
    src_html = old_html_path.resolve()
    if not src_html.is_file():
        raise CompileError(f"HTML file to upgrade not found: {src_html}")
    dest = (out_path or src_html).resolve()

    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp) / "deck"
        try:
            unpack_html(src_html.read_text(encoding="utf-8"), tmp_dir)
        except (UnpackError, FileExistsError, OSError) as exc:
            raise CompileError(f"Failed to unpack {src_html.name}: {exc}") from exc

        return build_deck(
            tmp_dir,
            dest,
            runtime_dir=runtime_dir,
            speech_out=speech_out,
            skip_js_check=skip_js_check,
            max_font_kb=max_font_kb,
            max_png_kb=max_png_kb,
            optimize_images=optimize_images,
            prefer_runtime_version=True,
        )


class _SingleFileHandler(http.server.BaseHTTPRequestHandler):
    """Serve only the single target compiled HTML file (never sibling files)."""

    def __init__(self, *args: Any, target_file: Path, **kwargs: Any) -> None:
        self._target_file = target_file
        super().__init__(*args, **kwargs)

    def _handle_request(self, *, send_body: bool) -> None:
        raw_path = urllib.parse.urlsplit(self.path).path
        decoded = urllib.parse.unquote(raw_path)
        if decoded == "/favicon.ico":
            self.send_response(204)
            self.end_headers()
            return
        if decoded not in ("/", f"/{self._target_file.name}"):
            self.send_error(404, "Not Found")
            return
        try:
            payload = self._target_file.read_bytes()
        except OSError:
            self.send_error(404, "Deck file not found")
            return
        self.send_response(200)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(payload)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        if send_body:
            self.wfile.write(payload)

    def do_GET(self) -> None:
        self._handle_request(send_body=True)

    def do_HEAD(self) -> None:
        self._handle_request(send_body=False)

    def log_message(self, format: str, *args: Any) -> None:
        if len(args) == 3:
            print(f"[HTTP] {args[1]} {args[0]}")
        else:
            print(f"[HTTP] {format % args}")


class _LocalHTTPServer(http.server.ThreadingHTTPServer):
    allow_reuse_address = True


def serve_html(html_path: Path, port: int) -> None:
    """Serve only ``html_path`` strictly on ``127.0.0.1:<port>``."""
    target = html_path.resolve()
    if not target.is_file():
        raise CompileError(f"Cannot serve missing file: {target}")
    handler = partial(_SingleFileHandler, target_file=target)
    with _LocalHTTPServer(("127.0.0.1", port), handler) as httpd:
        actual_port = httpd.server_address[1]
        url_name = urllib.parse.quote(target.name)
        print(f"Serving {target.name} at http://127.0.0.1:{actual_port}/{url_name}")
        print("Press Ctrl+C to stop.")
        try:
            httpd.serve_forever()
        except KeyboardInterrupt:
            print("\nServer stopped.")


def _print_warnings(warnings: list[str]) -> None:
    for warn in warnings:
        print(f"  [WARN] {warn}", file=sys.stderr)


def _format_duration(seconds: int | None) -> str:
    if seconds is None:
        return "none"
    return f"{seconds // 60}:{seconds % 60:02d}"


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Compile, patch, upgrade, or locally serve a /make-wow-slides deck."
    )
    parser.add_argument(
        "--src",
        help="Modular deck source directory (build mode, or asset root for --patch-slide)",
    )
    parser.add_argument(
        "--out",
        help="Output compiled HTML path (defaults to in-place for --patch-slide / --upgrade)",
    )
    parser.add_argument(
        "--speech-out", help="Optional path to emit ordered speech_data.json"
    )
    parser.add_argument(
        "--runtime-dir",
        default=str(DEFAULT_RUNTIME_DIR),
        help=f"Runtime templates directory (default: {DEFAULT_RUNTIME_DIR})",
    )
    parser.add_argument(
        "--patch-slide", help="Compiled HTML deck to patch in single-slide mode"
    )
    parser.add_argument("--id", help="Slide ID to patch (required with --patch-slide)")
    parser.add_argument(
        "--html",
        help="Slide HTML fragment (with --patch-slide) or compiled deck HTML (with standalone --serve)",
    )
    parser.add_argument("--css", help="Slide CSS file (with --patch-slide)")
    parser.add_argument("--js", help="Slide JS file (with --patch-slide)")
    parser.add_argument(
        "--upgrade", help="Existing compiled HTML deck to upgrade to latest runtime"
    )
    parser.add_argument(
        "--skip-js-check",
        action="store_true",
        help="Skip `node --check` syntax verification",
    )
    parser.add_argument(
        "--max-font-kb",
        type=int,
        default=350,
        help="Warn if offline fonts exceed this KB total (default: 350)",
    )
    parser.add_argument(
        "--max-png-kb",
        type=int,
        default=100,
        help="Warn if any raw PNG exceeds this KB size (default: 100)",
    )
    parser.add_argument(
        "--optimize-images",
        action="store_true",
        help="Convert PNGs larger than --max-png-kb to WebP (q=82) via `uv run --no-project --with pillow`",
    )
    parser.add_argument(
        "--serve",
        nargs="?",
        const=8765,
        type=int,
        default=None,
        metavar="PORT",
        help="Serve only the compiled deck HTML on 127.0.0.1:PORT (default: 8765)",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    is_patch = args.patch_slide is not None
    is_upgrade = args.upgrade is not None
    is_build = args.src is not None and not is_patch

    if sum(bool(flag) for flag in (is_build, is_patch, is_upgrade)) > 1:
        parser.error("Choose only one of --src (build), --patch-slide, or --upgrade.")

    serve_target: Path | None = None
    try:
        if is_patch:
            if not args.id:
                parser.error("--patch-slide requires --id <slide_id>.")
            res = patch_slide(
                Path(args.patch_slide),
                args.id,
                html_file=Path(args.html) if args.html else None,
                css_file=Path(args.css) if args.css else None,
                js_file=Path(args.js) if args.js else None,
                out_path=Path(args.out) if args.out else None,
                src_dir=Path(args.src) if args.src else None,
                skip_js_check=args.skip_js_check,
                max_png_kb=args.max_png_kb,
                optimize_images=args.optimize_images,
            )
            _print_warnings(res["warnings"])
            print(
                f"Patched slide '{res['slide_id']}' ({', '.join(res['parts'])}) -> "
                f"{res['out']} ({res['size_bytes'] / 1024:.1f} KB, "
                f"{len(res['warnings'])} warning(s))"
            )
            serve_target = res["out"]
        elif is_upgrade:
            res = upgrade_deck(
                Path(args.upgrade),
                Path(args.out) if args.out else None,
                runtime_dir=Path(args.runtime_dir),
                speech_out=Path(args.speech_out) if args.speech_out else None,
                skip_js_check=args.skip_js_check,
                max_font_kb=args.max_font_kb,
                max_png_kb=args.max_png_kb,
                optimize_images=args.optimize_images,
            )
            _print_warnings(res["warnings"])
            print(
                f"Upgraded {res['out']} ({res['size_bytes'] / 1024:.1f} KB | "
                f"{res['slide_count']} slide(s) | spoken {_format_duration(res['total_spoken_sec'])} | "
                f"runtime {res['runtime_version']} | {len(res['warnings'])} warning(s))"
            )
            serve_target = res["out"]
        elif is_build:
            if not args.out:
                parser.error("Build mode (--src) requires --out <Name.html>.")
            res = build_deck(
                Path(args.src),
                Path(args.out),
                runtime_dir=Path(args.runtime_dir),
                speech_out=Path(args.speech_out) if args.speech_out else None,
                skip_js_check=args.skip_js_check,
                max_font_kb=args.max_font_kb,
                max_png_kb=args.max_png_kb,
                optimize_images=args.optimize_images,
            )
            _print_warnings(res["warnings"])
            print(
                f"Built {res['out']} ({res['size_bytes'] / 1024:.1f} KB | "
                f"{res['slide_count']} slide(s) | spoken {_format_duration(res['total_spoken_sec'])} | "
                f"runtime {res['runtime_version']} | {len(res['warnings'])} warning(s))"
            )
            if res["speech_out"] is not None:
                print(f"Wrote ordered speech -> {res['speech_out']}")
            serve_target = res["out"]
        elif args.serve is not None:
            if not args.html:
                parser.error("Standalone --serve requires --html <Name.html>.")
            serve_target = Path(args.html).resolve()
        else:
            parser.error(
                "Specify --src, --patch-slide, --upgrade, or --serve --html <file>."
            )

        if args.serve is not None and serve_target is not None:
            serve_html(serve_target, args.serve)
    except (CompileError, OSError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    return 0


if __name__ == "__main__":
    sys.exit(main())
