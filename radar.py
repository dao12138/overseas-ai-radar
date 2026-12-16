#!/usr/bin/env python3
"""Deterministic, zero-LLM-token overseas AI radar with SQLite dedup and Feishu delivery."""

from __future__ import annotations

import argparse
import base64
import concurrent.futures
import hashlib
import hmac
import json
import os
import re
import shutil
import sqlite3
import statistics
import subprocess
import sys
import time
import xml.etree.ElementTree as ET
from dataclasses import asdict, dataclass, field
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import httpx

ROOT = Path(__file__).resolve().parent
SOURCES_FILE = ROOT / "sources.json"
YT_FILE = ROOT / "youtube_channels.json"
ENTITIES_FILE = ROOT / "entities_zh.json"
DB_FILE = ROOT / "radar_state.sqlite"
LOG_DIR = ROOT / "logs"

BJ = timezone(timedelta(hours=8))
HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
    ),
    "Accept": "application/atom+xml, application/rss+xml, application/xml, text/xml;q=0.9, text/html;q=0.8, */*;q=0.7",
    "Accept-Language": "en-US,en;q=0.9",
}
PRIORITY_PEOPLE_RE = re.compile(
    r"\b(elon musk|musk|jensen huang|sam altman|altman|dario amodei|amodei|"
    r"demis hassabis|hassabis|geoffrey hinton|hinton|yuval|harari|naval|"
    r"karpathy|vinod khosla|khosla|zuckerberg|nadella|60 minutes|davos)\b",
    re.I,
)
PRIORITY_YT_TIERS = {"P0"}


@dataclass
class Item:
    content_key: str
    source_id: str
    source_name: str
    source_type: str
    title: str
    url: str
    published_at_bj: str
    published_ts: int
    summary: str = ""
    raw_context: str = ""
    show_zh: str = ""
    channel_bg: str = ""
    host_info: str = ""
    content_kind: str = ""
    content_type: str = "类型待确认"
    is_short: bool = False
    origin_trace: str = ""
    outlier_note: str = ""
    people_cards: List[str] = field(default_factory=list)
    chapters: List[str] = field(default_factory=list)
    key_facts: List[str] = field(default_factory=list)
    duration_hint: str = ""
    zh_category: str = ""
    zh_anchor: str = ""
    zh_title: str = ""
    zh_time_origin: str = ""
    zh_guest: str = ""
    zh_brief: str = ""
    zh_chapters: List[str] = field(default_factory=list)
    metrics: Dict[str, Any] = field(default_factory=dict)
    priority: bool = False
    time_note: str = ""


def load_entities() -> Dict[str, Any]:
    if ENTITIES_FILE.exists():
        return json.loads(ENTITIES_FILE.read_text(encoding="utf-8"))
    return {"shows": {}, "people": []}


CHAPTER_LINE_RE = re.compile(r"^\s*\(?(\d{1,2}:\d{2}(?::\d{2})?)\)?\s*[-–—:]?\s*(.+?)\s*$")
SPONSOR_NOISE_RE = re.compile(
    r"(subscribe|follow us|follow on|sponsored|brought to you|my links|newsletter|"
    r"instagram|tiktok|linkedin|spotify|apple podcasts|patreon|merch|discount|code\s+[A-Z0-9]+|"
    r"inquiries|sponsorship|join my|sign up for|download |check out |http://|https://)",
    re.I,
)


PODCAST_KINDS = {"长访谈/播客", "硅谷圆桌/长访谈", "硅谷日更直播/访谈", "AI创业者深度访谈", "产品与工作流访谈"}
EPISODE_RE = re.compile(r"\b(?:ep\.?\s*#?\d+|episode\s*#?\d+|full\s+episode|diet\s+tbpn)\b|#\d{2,4}\b", re.I)
CLIP_HINT_RE = re.compile(r"(#shorts\b|\bclip\b|\bclips\b|\bexcerpt\b|\bhighlight\b|watch the full episode|full interview:)", re.I)
YT_URL_RE = re.compile(r"https?://(?:www\.)?(?:youtube\.com/watch\?v=|youtu\.be/)([A-Za-z0-9_-]{11})")


def classify_content_type(item: Item, raw_desc: str, max_chapter_sec: int, vid: str = "") -> None:
    """Strictly deterministic content-type classification. Never guess; fallback to 类型待确认."""
    if item.source_type != "youtube":
        item.content_type = "独立新内容"
        return

    is_podcast = item.content_kind in PODCAST_KINDS
    text_blob = f"{item.title}\n{raw_desc[:1000]}"

    # 1. Explicit Shorts or clip marker -> 旧节目切片
    if item.is_short or CLIP_HINT_RE.search(text_blob):
        item.content_type = "旧节目切片" if is_podcast else "旧节目切片"
        # Low-cost origin trace: look for explicit parent YouTube URL in description
        parent_urls = [m.group(0) for m in YT_URL_RE.finditer(raw_desc or "") if m.group(1) != vid]
        if parent_urls:
            item.origin_trace = f"原节目链接：{parent_urls[0]}（首次发布时间请以原片为准）"
        else:
            item.origin_trace = "原节目溯源：未知（简介未附原节目链接与期号）"
        return

    # 2. Objective evidence for 完整新节目: chapters >= 20 min, >= 3 chapters, or explicit episode number
    if max_chapter_sec >= 1200 or len(item.chapters) >= 3 or EPISODE_RE.search(text_blob):
        item.content_type = "完整新节目" if is_podcast else "独立新内容"
        return

    # 3. Non-podcast standalone creator/official YouTube video (non-Short)
    if not is_podcast:
        item.content_type = "独立新内容"
        return

    # 4. Podcast channel without Shorts flag, chapters, or episode number -> do NOT guess!
    item.content_type = "类型待确认"


def extract_structured_metadata(item: Item, raw_desc: str, entities: Dict[str, Any], handle: str = "", vid: str = "") -> None:
    """Zero-LLM deterministic extraction of show/host, channel/platform bg, known people bios, chapters, and concrete facts."""
    show = (entities.get("shows") or {}).get(handle)
    if show:
        item.show_zh = show.get("zh_name", "")
        item.host_info = show.get("host", "")
        item.content_kind = show.get("kind", "")
        subs = show.get("subs", "")
        parts = [p for p in [subs, item.content_kind] if p]
        item.channel_bg = f"{item.show_zh}（{' · '.join(parts)}）" if parts else item.show_zh
    else:
        plat = (entities.get("platforms") or {}).get(item.source_id, "")
        item.channel_bg = plat or item.source_name

    # Match recurring figures from static local knowledge base (avoid repeated lookup)
    haystack = f"{item.title}\n{raw_desc[:1200]}".lower()
    matched_people: List[str] = []
    for person in entities.get("people") or []:
        aliases = person.get("aliases") or []
        if any(re.search(r"\b" + re.escape(a.lower()) + r"\b", haystack) for a in aliases):
            matched_people.append(f"{person['name']}：{person['bio']}")
            if len(matched_people) >= 3:
                break
    item.people_cards = matched_people

    # Extract chapters and clean non-promotional factual lines from description
    chapters: List[str] = []
    facts: List[str] = []
    max_sec = 0
    for raw_line in (raw_desc or "").splitlines():
        line = raw_line.strip()
        if not line:
            continue
        cm = CHAPTER_LINE_RE.match(line)
        if cm:
            ts_str, ch_title = cm.group(1), cm.group(2).strip()
            if ch_title and not SPONSOR_NOISE_RE.search(ch_title):
                chapters.append(f"{ts_str} {ch_title}")
                parts = [int(p) for p in ts_str.split(":")]
                sec = parts[0] * 3600 + parts[1] * 60 + parts[2] if len(parts) == 3 else parts[0] * 60 + parts[1]
                max_sec = max(max_sec, sec)
            continue
        if SPONSOR_NOISE_RE.search(line):
            continue
        cleaned = re.sub(r"^[•\-\*▪▸\d+\.]+\s*", "", line).strip()
        if len(cleaned) >= 20 and not cleaned.lower().startswith(("chapters", "timestamps", "key points", "we discuss", "intro music", "intro video", "referenced in")):
            facts.append(cleaned[:180])
    item.chapters = chapters[:6]
    item.key_facts = facts[:3]
    if max_sec >= 60:
        mins = max_sec // 60
        item.duration_hint = f"至少 {mins} 分钟（据章节目录）"
    classify_content_type(item, raw_desc, max_sec, vid=vid)


def now_bj() -> datetime:
    return datetime.now(BJ)


def now_str() -> str:
    return now_bj().strftime("%Y-%m-%d %H:%M:%S")


def http_get_retry(url: str, timeout: float = 15.0, retries: int = 2) -> httpx.Response:
    last_err: Optional[Exception] = None
    for attempt in range(retries + 1):
        try:
            r = httpx.get(url, headers=HEADERS, follow_redirects=True, timeout=timeout)
            r.raise_for_status()
            return r
        except Exception as exc:
            last_err = exc
            if attempt < retries:
                time.sleep(1.0 * (attempt + 1))
    assert last_err is not None
    raise last_err


def clean_snippet(text: str, max_len: int = 160) -> str:
    text = re.sub(r"<[^>]+>", " ", text or "")
    text = re.sub(r"https?://\S+", "", text)
    text = re.sub(r"\s+", " ", text).strip()
    if len(text) > max_len:
        text = text[: max_len - 1].rstrip() + "…"
    return text


def parse_rfc_or_iso_date(raw: str) -> Optional[datetime]:
    raw = (raw or "").strip()
    if not raw:
        return None
    try:
        dt = datetime.fromisoformat(raw.replace("Z", "+00:00"))
        return dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)
    except ValueError:
        pass
    cleaned = raw.replace("GMT", "+0000").replace("UTC", "+0000")
    for fmt in (
        "%a, %d %b %Y %H:%M:%S %z",
        "%a, %d %b %Y %H:%M:%S",
        "%b %d, %Y",
        "%B %d, %Y",
        "%Y-%m-%d",
    ):
        try:
            dt = datetime.strptime(cleaned, fmt)
            return dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)
        except ValueError:
            continue
    return None


def init_db() -> sqlite3.Connection:
    conn = sqlite3.connect(str(DB_FILE))
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS items (
            content_key TEXT PRIMARY KEY,
            source_id TEXT NOT NULL,
            source_name TEXT NOT NULL,
            title TEXT NOT NULL,
            url TEXT NOT NULL,
            published_at_bj TEXT,
            first_seen_at_bj TEXT NOT NULL,
            metrics_json TEXT,
            status TEXT NOT NULL,
            pushed_at_bj TEXT,
            message_id TEXT,
            batch_id TEXT
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS runs (
            run_id TEXT PRIMARY KEY,
            mode TEXT NOT NULL,
            started_at_bj TEXT NOT NULL,
            finished_at_bj TEXT NOT NULL,
            sources_ok INTEGER NOT NULL,
            sources_failed INTEGER NOT NULL,
            fetched_total INTEGER NOT NULL,
            dedup_total INTEGER NOT NULL,
            new_total INTEGER NOT NULL,
            pushed_total INTEGER NOT NULL,
            feishu_receipts_json TEXT,
            source_details_json TEXT
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS view_snapshots (
            content_key TEXT NOT NULL,
            source_id TEXT NOT NULL,
            is_short INTEGER NOT NULL,
            published_ts INTEGER NOT NULL,
            captured_ts INTEGER NOT NULL,
            views INTEGER NOT NULL,
            likes INTEGER NOT NULL,
            PRIMARY KEY (content_key, captured_ts)
        )
        """
    )
    conn.execute(
        "CREATE INDEX IF NOT EXISTS idx_snapshots_src ON view_snapshots(source_id, is_short, captured_ts)"
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS outlier_alerts (
            alert_key TEXT PRIMARY KEY,
            content_key TEXT NOT NULL,
            kind TEXT NOT NULL,
            score REAL NOT NULL,
            vph REAL NOT NULL,
            views INTEGER NOT NULL,
            baseline_views REAL NOT NULL,
            alerted_at_bj TEXT NOT NULL,
            message_id TEXT
        )
        """
    )
    conn.commit()
    return conn


# Age-normalised maturity curve (from MikiDevStudio/YT-niche-finder metrics.py)
MATURITY_CURVE = {
    0: 0.20, 1: 0.35, 2: 0.45, 3: 0.52, 5: 0.61,
    7: 0.68, 10: 0.75, 14: 0.82, 21: 0.91, 30: 1.00,
}


def maturity_factor(age_days: float) -> float:
    if age_days >= 30:
        return 1.0
    if age_days <= 0:
        return MATURITY_CURVE[0]
    keys = sorted(MATURITY_CURVE)
    for a, b in zip(keys, keys[1:]):
        if a <= age_days <= b:
            w = (age_days - a) / (b - a)
            return MATURITY_CURVE[a] + w * (MATURITY_CURVE[b] - MATURITY_CURVE[a])
    return MATURITY_CURVE[keys[0]]


def record_view_snapshots(conn: sqlite3.Connection, items: List[Item]) -> int:
    """Record real observed YouTube view snapshots (at most once per 50 min; never invent t=0)."""
    now_ts = int(now_bj().timestamp())
    last_row = conn.execute("SELECT MAX(captured_ts) FROM view_snapshots").fetchone()
    if last_row and last_row[0] and (now_ts - int(last_row[0])) < 50 * 60:
        return 0
    count = 0
    for it in items:
        if it.source_type != "youtube" or "views" not in it.metrics:
            continue
        conn.execute(
            """
            INSERT OR IGNORE INTO view_snapshots
            (content_key, source_id, is_short, published_ts, captured_ts, views, likes)
            VALUES (?, ?, ?, ?, ?, ?, ?)
            """,
            (
                it.content_key,
                it.source_id,
                1 if it.is_short else 0,
                it.published_ts,
                now_ts,
                int(it.metrics.get("views", 0)),
                int(it.metrics.get("likes", 0)),
            ),
        )
        count += 1
    # Prune snapshots older than 60 days to keep SQLite compact
    conn.execute("DELETE FROM view_snapshots WHERE captured_ts < ?", (now_ts - 60 * 86400,))
    conn.commit()
    return count


def detect_outlier_items(conn: sqlite3.Connection, items: List[Item]) -> List[Tuple[Item, str, str, float, float, float]]:
    """Detect format-aware age-adjusted outliers & VPH spikes without suppressing first-release pushes.
    Returns list of (item, alert_key, kind, score, vph, baseline_median)."""
    now_ts = int(now_bj().timestamp())
    today_tag = now_bj().strftime("%Y-%m-%d")
    already_alerted = {r[0] for r in conn.execute("SELECT alert_key FROM outlier_alerts").fetchall()}

    # Build latest views per non-Short video from DB + current fetch (strictly separate Shorts!)
    by_source: Dict[str, Dict[str, Tuple[int, int]]] = {}
    for ck, sid, pub_ts, views in conn.execute(
        """
        SELECT s.content_key, s.source_id, s.published_ts, s.views
        FROM view_snapshots s
        INNER JOIN (
            SELECT content_key, MAX(captured_ts) AS max_ts
            FROM view_snapshots WHERE is_short = 0 GROUP BY content_key
        ) latest ON s.content_key = latest.content_key AND s.captured_ts = latest.max_ts
        WHERE s.is_short = 0
        """
    ).fetchall():
        by_source.setdefault(sid, {})[ck] = (pub_ts, views)

    for it in items:
        if it.source_type == "youtube" and not it.is_short and "views" in it.metrics:
            by_source.setdefault(it.source_id, {})[it.content_key] = (it.published_ts, int(it.metrics["views"]))

    hits: List[Tuple[Item, str, str, float, float, float]] = []
    for it in items:
        if it.source_type != "youtube" or it.is_short or "views" not in it.metrics:
            continue
        views = int(it.metrics["views"])
        age_hours = (now_ts - it.published_ts) / 3600.0
        if age_hours < 3.0 or age_hours > 14 * 24.0:
            continue

        peers = by_source.get(it.source_id, {})
        mature_peers = [v for k, (pt, v) in peers.items() if k != it.content_key and (now_ts - pt) >= 2 * 86400 and v > 0]
        if len(mature_peers) < 3:
            mature_peers = [v for k, (_, v) in peers.items() if k != it.content_key and v > 0]
        if len(mature_peers) < 3:
            continue
        baseline = float(statistics.median(mature_peers[-15:]))
        if baseline <= 0:
            continue

        # 1. Age-adjusted outlier score (MikiDevStudio formula)
        age_days = age_hours / 24.0
        adj_score = views / (baseline * max(maturity_factor(age_days), 0.05))

        # 2. Real snapshot velocity (VPH over 2h-8h window)
        vph = 0.0
        prev_row = conn.execute(
            """
            SELECT captured_ts, views FROM view_snapshots
            WHERE content_key = ? AND captured_ts <= ? AND captured_ts >= ?
            ORDER BY captured_ts DESC LIMIT 1
            """,
            (it.content_key, now_ts - 2 * 3600, now_ts - 8 * 3600),
        ).fetchone()
        if prev_row:
            dt_h = (now_ts - prev_row[0]) / 3600.0
            if dt_h >= 1.5 and views > prev_row[1]:
                vph = (views - prev_row[1]) / dt_h

        # Trigger A: Age-adjusted >= 3.0x AND views >= 15,000
        if views >= 15000 and adj_score >= 3.0:
            akey = f"outlier:{it.content_key}"
            if akey not in already_alerted:
                vph_txt = f"，近几小时均速 +{_fmt_num_zh(int(vph))}/时" if vph >= 500 else ""
                it.outlier_note = (
                    f"🔥 异常爆量：发布 {age_hours:.0f} 小时达 {_fmt_num_zh(views)} 播放，"
                    f"同龄异常倍数 {adj_score:.1f}x（频道常规中位数 {_fmt_num_zh(int(baseline))}{vph_txt}）"
                )
                hits.append((it, akey, "age_outlier", round(adj_score, 2), round(vph, 1), baseline))
                continue

        # Trigger B: VPH spike >= 5,000/h AND >= 3x channel typical first-day hourly pace
        if age_hours <= 7 * 24.0 and vph >= 5000.0 and vph >= (baseline / 24.0) * 3.0:
            akey = f"vph:{it.content_key}:{today_tag}"
            if akey not in already_alerted:
                it.outlier_note = (
                    f"🔥 增速飙升：近几小时实测每小时 +{_fmt_num_zh(int(vph))} 播放"
                    f"（当前累计 {_fmt_num_zh(views)}，频道常规中位数 {_fmt_num_zh(int(baseline))}）"
                )
                hits.append((it, akey, "vph_spike", round(adj_score, 2), round(vph, 1), baseline))

    hits.sort(key=lambda x: (x[3], x[4]), reverse=True)
    return hits


def fetch_youtube_channel(ch: Dict[str, Any]) -> Tuple[Dict[str, Any], List[Item]]:
    sid = f"yt:{ch['handle']}"
    rss_url = ch.get("rss_url") or ""
    if not rss_url:
        return ({"source": ch["name"], "status": "error", "error": "missing rss_url", "fetched": 0}, [])
    try:
        time.sleep(0.35)
        r = http_get_retry(rss_url, timeout=15.0, retries=3)
        root = ET.fromstring(r.text)
        ns = {
            "a": "http://www.w3.org/2005/Atom",
            "m": "http://search.yahoo.com/mrss/",
            "y": "http://www.youtube.com/xml/schemas/2015",
        }
        items: List[Item] = []
        for e in root.findall("a:entry", ns):
            vid = (e.findtext("y:videoId", namespaces=ns) or "").strip()
            if not vid:
                continue
            link_el = e.find("a:link", ns)
            raw_href = (link_el.attrib.get("href", "") if link_el is not None else "").strip()
            is_short = "/shorts/" in raw_href
            video_url = raw_href or f"https://www.youtube.com/watch?v={vid}"
            title = (e.findtext("a:title", namespaces=ns) or "").strip()
            pub_raw = (e.findtext("a:published", namespaces=ns) or "").strip()
            dt = parse_rfc_or_iso_date(pub_raw)
            dt_bj = dt.astimezone(BJ) if dt else now_bj()
            stats = e.find(".//m:community/m:statistics", ns)
            rating = e.find(".//m:community/m:starRating", ns)
            metrics: Dict[str, Any] = {}
            if stats is not None and stats.attrib.get("views", "").isdigit():
                metrics["views"] = int(stats.attrib["views"])
            if rating is not None and rating.attrib.get("count", "").isdigit():
                metrics["likes"] = int(rating.attrib["count"])
            raw_desc = e.findtext(".//m:description", namespaces=ns) or ""
            desc = clean_snippet(raw_desc, 140)
            ctx = clean_snippet(raw_desc, 1000)
            is_prio = (ch.get("tier") in PRIORITY_YT_TIERS) or bool(PRIORITY_PEOPLE_RE.search(title))
            it_obj = Item(
                content_key=f"yt:{vid}",
                source_id=sid,
                source_name=f"YouTube · {ch['name']}",
                source_type="youtube",
                title=title,
                url=video_url,
                published_at_bj=dt_bj.strftime("%Y-%m-%d %H:%M"),
                published_ts=int(dt_bj.timestamp()),
                summary=desc,
                raw_context=ctx,
                is_short=is_short,
                metrics=metrics,
                priority=is_prio,
            )
            extract_structured_metadata(it_obj, raw_desc, load_entities(), handle=ch.get("handle", ""), vid=vid)
            items.append(it_obj)
        return ({"source": f"YouTube:{ch['name']}", "status": "ok", "fetched": len(items)}, items)
    except Exception as exc:
        return (
            {"source": f"YouTube:{ch['name']}", "status": "error", "error": f"{type(exc).__name__}: {exc}", "fetched": 0},
            [],
        )


def fetch_rss_blog(src: Dict[str, Any]) -> Tuple[Dict[str, Any], List[Item]]:
    try:
        r = http_get_retry(src["url"], timeout=15.0, retries=2)
        root = ET.fromstring(r.text)
        ns = {"a": "http://www.w3.org/2005/Atom"}
        entries = root.findall(".//item") or root.findall(".//a:entry", ns)
        items: List[Item] = []
        for it in entries[:12]:
            title = (it.findtext("title") or it.findtext("a:title", namespaces=ns) or "").strip()
            link = (it.findtext("link") or "").strip()
            if not link:
                el = it.find("a:link", ns)
                link = el.attrib.get("href", "").strip() if el is not None else ""
            if not link or not title:
                continue
            pub_raw = (
                it.findtext("pubDate")
                or it.findtext("a:published", namespaces=ns)
                or it.findtext("a:updated", namespaces=ns)
                or ""
            ).strip()
            dt = parse_rfc_or_iso_date(pub_raw)
            dt_bj = dt.astimezone(BJ) if dt else now_bj()
            raw_desc = it.findtext("description") or it.findtext("a:summary", namespaces=ns) or ""
            desc = clean_snippet(raw_desc, 140)
            ctx = clean_snippet(raw_desc, 700)
            canonical = link.split("?")[0].rstrip("/")
            it_obj = Item(
                content_key=f"url:{canonical}",
                source_id=src["id"],
                source_name=src["name"],
                source_type="rss_blog",
                title=title,
                url=link,
                published_at_bj=dt_bj.strftime("%Y-%m-%d %H:%M"),
                published_ts=int(dt_bj.timestamp()),
                summary=desc,
                raw_context=ctx,
                metrics={},
                priority=bool(src.get("priority")) or bool(PRIORITY_PEOPLE_RE.search(title)),
            )
            extract_structured_metadata(it_obj, raw_desc, load_entities())
            items.append(it_obj)
        return ({"source": src["name"], "status": "ok", "fetched": len(items)}, items)
    except Exception as exc:
        return (
            {"source": src["name"], "status": "error", "error": f"{type(exc).__name__}: {exc}", "fetched": 0},
            [],
        )


def fetch_anthropic_news(src: Dict[str, Any], known_keys: set[str]) -> Tuple[Dict[str, Any], List[Item]]:
    try:
        r = http_get_retry(src["url"], timeout=15.0, retries=2)
        raw_slugs = re.findall(r'href="(/news/[a-z0-9-]+)"', r.text)
        skip_nav = {"/news/announcements", "/news/features", "/news/security", "/news/research"}
        slugs = [s for s in dict.fromkeys(raw_slugs) if s not in skip_nav][:10]
        items: List[Item] = []
        for slug in slugs:
            key = f"anthropic:{slug}"
            url = f"https://www.anthropic.com{slug}"
            if key in known_keys:
                items.append(
                    Item(
                        content_key=key,
                        source_id=src["id"],
                        source_name=src["name"],
                        source_type="html",
                        title=slug.rsplit("/", 1)[-1],
                        url=url,
                        published_at_bj="",
                        published_ts=0,
                        priority=True,
                    )
                )
                continue
            try:
                pr = http_get_retry(url, timeout=12.0, retries=1)
                tm = re.search(r"<title>([^<]+)</title>", pr.text)
                title = tm.group(1).replace("\\ Anthropic", "").replace("| Anthropic", "").strip() if tm else slug
                dm = re.search(r"(Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)\s+\d{1,2},\s+20\d{2}", pr.text)
                dt = parse_rfc_or_iso_date(dm.group(0)) if dm else None
                dt_bj = dt.astimezone(BJ) if dt else now_bj()
                items.append(
                    Item(
                        content_key=key,
                        source_id=src["id"],
                        source_name=src["name"],
                        source_type="html",
                        title=title,
                        url=url,
                        published_at_bj=dt_bj.strftime("%Y-%m-%d") if dm else dt_bj.strftime("%Y-%m-%d %H:%M"),
                        published_ts=int(dt_bj.timestamp()),
                        priority=True,
                        time_note="官网发布日" if dm else "首次发现时间",
                    )
                )
            except Exception:
                continue
        return ({"source": src["name"], "status": "ok", "fetched": len(items)}, items)
    except Exception as exc:
        return (
            {"source": src["name"], "status": "error", "error": f"{type(exc).__name__}: {exc}", "fetched": 0},
            [],
        )


def fetch_hacker_news(cfg: Dict[str, Any]) -> Tuple[Dict[str, Any], List[Item]]:
    if not cfg.get("enabled"):
        return ({"source": "Hacker News", "status": "disabled", "fetched": 0}, [])
    try:
        cutoff_ts = int((now_bj() - timedelta(hours=int(cfg.get("lookback_hours", 72)))).timestamp())
        min_pts = int(cfg.get("min_points", 150))
        hits_n = int(cfg.get("hits_per_page", 40))
        url = (
            f"https://hn.algolia.com/api/v1/search?tags=story"
            f"&numericFilters=created_at_i>{cutoff_ts},points>={min_pts}&hitsPerPage={hits_n}"
        )
        r = http_get_retry(url, timeout=15.0, retries=2)
        hits = r.json().get("hits", [])
        items: List[Item] = []
        for h in hits:
            oid = str(h.get("objectID") or "").strip()
            title = (h.get("title") or "").strip()
            if not oid or not title:
                continue
            created = int(h.get("created_at_i") or 0)
            dt_bj = datetime.fromtimestamp(created, BJ) if created else now_bj()
            story_url = (h.get("url") or f"https://news.ycombinator.com/item?id={oid}").strip()
            hn_link = f"https://news.ycombinator.com/item?id={oid}"
            pts = int(h.get("points") or 0)
            cmts = int(h.get("num_comments") or 0)
            it_obj = Item(
                content_key=f"hn:{oid}",
                source_id="hacker_news",
                source_name="Hacker News",
                source_type="community",
                title=title,
                url=story_url,
                published_at_bj=dt_bj.strftime("%Y-%m-%d %H:%M"),
                published_ts=created,
                summary=f"HN 讨论帖：{hn_link}" if story_url != hn_link else "",
                metrics={"hn_points": pts, "comments": cmts},
                priority=pts >= 500 or bool(PRIORITY_PEOPLE_RE.search(title)),
                time_note="HN 发帖时间（原文可能更早）",
            )
            extract_structured_metadata(it_obj, "", load_entities())
            items.append(it_obj)
        return ({"source": "Hacker News", "status": "ok", "fetched": len(items)}, items)
    except Exception as exc:
        return (
            {"source": "Hacker News", "status": "error", "error": f"{type(exc).__name__}: {exc}", "fetched": 0},
            [],
        )


def _fmt_num_zh(n: int) -> str:
    if n >= 10000:
        return f"{n / 10000:.1f}万"
    return f"{n:,}"


def format_metrics(m: Dict[str, Any]) -> str:
    parts: List[str] = []
    if "views" in m:
        parts.append(f"播放 {_fmt_num_zh(m['views'])}")
    if "likes" in m:
        parts.append(f"赞 {_fmt_num_zh(m['likes'])}")
    if "hn_points" in m:
        parts.append(f"HN {m['hn_points']:,}分")
    if "comments" in m:
        parts.append(f"评 {m['comments']:,}")
    return " · ".join(parts)


def _apply_enriched_rows(items: List[Item], parsed: Any) -> int:
    if not isinstance(parsed, list):
        return 0
    by_id = {str(x.get("id")): x for x in parsed if isinstance(x, dict) and x.get("id")}
    cnt = 0
    for it in items:
        row = by_id.get(it.content_key)
        if not row:
            continue
        zcat = str(row.get("zh_category") or "").strip()
        zanc = str(row.get("zh_anchor") or "").strip()
        zt = str(row.get("zh_title") or "").strip()
        zto = str(row.get("zh_time_origin") or "").strip()
        zg = str(row.get("zh_guest") or "").strip()
        zb = str(row.get("zh_brief") or "").strip()
        zc = row.get("zh_chapters")
        if zcat:
            it.zh_category = zcat
        if zanc:
            it.zh_anchor = zanc
        if zt:
            it.zh_title = zt
        if zto:
            it.zh_time_origin = zto
        if zg:
            it.zh_guest = zg
        if zb:
            it.zh_brief = zb
        if isinstance(zc, list):
            it.zh_chapters = [str(x).strip() for x in zc if str(x).strip()][:5]
        if zt or zb:
            cnt += 1
    return cnt


def _enrich_via_http_api(items: List[Item], prompt_prefix: str, timeout: int = 35) -> Optional[Dict[str, Any]]:
    """Use free OpenAI-compatible HTTP API when LLM_API_KEY is configured."""
    load_local_env()
    api_key = os.environ.get("LLM_API_KEY", "").strip()
    if not api_key:
        return None
    base_url = (os.environ.get("LLM_API_BASE_URL") or "https://generativelanguage.googleapis.com/v1beta/openai").strip().rstrip("/")
    model = (os.environ.get("LLM_MODEL") or "gemini-3.5-flash-lite").strip()
    provider = "llm_api"

    endpoint = base_url if base_url.endswith("/chat/completions") else f"{base_url}/chat/completions"
    headers = {
        "Authorization": f"Bearer {api_key}",
        "Content-Type": "application/json",
    }
    total_enriched = 0
    chunk_size = 6
    try:
        with httpx.Client(timeout=timeout, follow_redirects=True) as client:
            for start in range(0, len(items), chunk_size):
                chunk = items[start : start + chunk_size]
                payload = [
                    {
                        "id": it.content_key,
                        "source": it.channel_bg or it.source_name,
                        "source_type": it.source_type,
                        "published_at_bj": it.published_at_bj,
                        "duration_hint": it.duration_hint,
                        "title": it.title,
                        "known_people": it.people_cards,
                        "chapters": it.chapters,
                        "facts": it.key_facts,
                        "context": it.raw_context or it.summary,
                    }
                    for it in chunk
                ]
                body = {
                    "model": model,
                    "temperature": 0.1,
                    "response_format": {"type": "json_object"},
                    "messages": [
                        {
                            "role": "system",
                            "content": "只返回合法 JSON 对象，格式为 {\"items\": [...]}，不要输出 Markdown 代码块或任何额外解释。",
                        },
                        {
                            "role": "user",
                            "content": prompt_prefix
                            + "注意：最外层请包裹为 {\"items\": [ ... ]}。\n\n"
                            + json.dumps(payload, ensure_ascii=False),
                        },
                    ],
                }
                resp = None
                for attempt in range(3):
                    resp = client.post(endpoint, headers=headers, json=body)
                    if resp.status_code not in (429, 500, 502, 503, 504) or attempt == 2:
                        break
                    time.sleep(2.0 * (attempt + 1))
                if resp is None or resp.status_code != 200:
                    code = resp.status_code if resp is not None else "none"
                    return {"status": f"fallback_{provider}_http_{code}", "enriched": total_enriched}
                data = resp.json()
                raw = str(((data.get("choices") or [{}])[0].get("message") or {}).get("content") or "").strip()
                if not raw:
                    return {"status": f"fallback_{provider}_empty", "enriched": total_enriched}
                raw = re.sub(r"^```(?:json)?\s*|\s*```$", "", raw, flags=re.S).strip()
                try:
                    parsed = json.loads(raw)
                except json.JSONDecodeError:
                    m = re.search(r"(\{.*\}|\[.*\])", raw, flags=re.S)
                    if not m:
                        raise
                    parsed = json.loads(m.group(1))
                if isinstance(parsed, dict):
                    parsed = parsed.get("items") or parsed.get("data") or parsed.get("results") or []
                total_enriched += _apply_enriched_rows(chunk, parsed)
        return {"status": f"ok_{provider}", "enriched": total_enriched, "model": model}
    except Exception as exc:
        return {"status": f"fallback_{provider}_{type(exc).__name__}", "enriched": total_enriched}


def enrich_items_zh(items: List[Item], timeout: int = 50) -> Dict[str, Any]:
    """Optional decoupled Chinese title + factual brief generator.
    Priority: 1) Free OpenAI-compatible HTTP API (LLM_API_KEY / GitHub Models GITHUB_TOKEN);
              2) Local codex CLI (T1);
              3) Silent fallback to original English title + deterministic metadata."""
    if not items:
        return {"status": "skipped_empty", "enriched": 0}

    prompt_prefix = (
        "你是海外 AI 选题情报整理员，只提供客观事实帮用户 2 秒内抓住传播中心，绝不替用户评分，也不要猜测内容类型。\n"
        "请先判断每条信息的传播力主要来自哪一类（5 选 1：大佬暴论 / 巨头突破 / 赚钱案例 / 痛点报告 / 其他），\n"
        "再以该类的“传播中心”作为核心锚点，输出合法 JSON 数组（不要输出 Markdown 代码块或任何解释）。\n"
        "每个元素格式：\n"
        "{\"id\":\"原id\","
        "\"zh_category\":\"大佬暴论|巨头突破|赚钱案例|痛点报告|其他\","
        "\"zh_anchor\":\"放进首行【】里的核心锚点（大佬暴论填具体人名如马斯克/黄仁勋；巨头突破填公司或产品名如OpenAI/Anthropic；赚钱案例填身份+金额如独立开发者·首周133万美元；痛点报告填权威机构或受影响人群如哈佛论文/职场冲击；其他填最核心主体，尽量<=12字）\","
        "\"zh_title\":\"紧跟在【zh_anchor】后的中文核心标题，直说最炸观点、突破点、赚钱打法或反直觉结论，不要重复zh_anchor里的名字\","
        "\"zh_time_origin\":\"仅当简介明确写出录制日期或原节目期号/原发日期时简写，否则留空字符串\","
        "\"zh_guest\":\"若标题或简介明确提到未在known_people中的嘉宾/主体及其简短身份则简写，否则留空字符串\","
        "\"zh_brief\":\"按分类抓最硬的1~2条事实（大佬暴论写核心原话/预言；巨头突破写以前做不到现在能做到什么+数据；赚钱案例写产品/变现与冷启动打法；痛点报告写具体数据/结论）。禁止单纯复述标题！若输入简介为空或只有广告链接导致信息不足，必须直接写：简介信息不足，仅见标题，暂无具体论点细节。\","
        "\"zh_chapters\":[\"若有chapters则将前4条翻译为简短中文时间戳章节，无则空数组\"]}\n"
        "硬规则：严禁评分或预测爆款；严禁行业意义套话或夸张词；严禁根据标题脑补简介里没有的事实或人物履历。\n\n"
    )

    api_res = _enrich_via_http_api(items, prompt_prefix, timeout=min(timeout, 35))
    if api_res is not None:
        if api_res.get("enriched", 0) > 0 or str(api_res.get("status", "")).startswith("ok_"):
            return api_res
        # If HTTP API failed and no local codex exists, return API fallback status directly
        codex_bin = shutil.which("codex.cmd") or shutil.which("codex.exe") or shutil.which("codex")
        if not codex_bin:
            return api_res
    else:
        codex_bin = shutil.which("codex.cmd") or shutil.which("codex.exe") or shutil.which("codex")
        if not codex_bin:
            return {"status": "fallback_no_llm", "enriched": 0}

    payload = [
        {
            "id": it.content_key,
            "source": it.channel_bg or it.source_name,
            "source_type": it.source_type,
            "published_at_bj": it.published_at_bj,
            "duration_hint": it.duration_hint,
            "title": it.title,
            "known_people": it.people_cards,
            "chapters": it.chapters,
            "facts": it.key_facts,
            "context": it.raw_context or it.summary,
        }
        for it in items
    ]
    prompt = prompt_prefix + json.dumps(payload, ensure_ascii=False)
    out_file = LOG_DIR / f"_enrich_{int(time.time())}.txt"
    cmd = [
        codex_bin,
        "exec",
        "-s",
        "read-only",
        "-m",
        "gpt-5.6-luna",
        "-c",
        'model_reasoning_effort="low"',
        "--ephemeral",
        "--skip-git-repo-check",
        "--color",
        "never",
        "-o",
        str(out_file),
        "-",
    ]
    if os.name == "nt":
        cmd.extend(["-c", 'windows.sandbox="unelevated"'])
    env = {**os.environ, "PYTHONUTF8": "1"}
    try:
        proc = subprocess.run(
            cmd,
            input=prompt,
            text=True,
            encoding="utf-8",
            capture_output=True,
            timeout=timeout,
            cwd=str(ROOT),
            env=env,
        )
        raw = out_file.read_text(encoding="utf-8").strip() if out_file.exists() else ""
        if not raw:
            return {"status": f"fallback_empty_exit_{proc.returncode}", "enriched": 0}
        raw = re.sub(r"^```(?:json)?\s*|\s*```$", "", raw, flags=re.S).strip()
        parsed = json.loads(raw)
        if not isinstance(parsed, list):
            return {"status": "fallback_not_list", "enriched": 0}
        cnt = _apply_enriched_rows(items, parsed)
        return {"status": "ok", "enriched": cnt}
    except Exception as exc:
        return {"status": f"fallback_{type(exc).__name__}", "enriched": 0}
    finally:
        out_file.unlink(missing_ok=True)


def build_markdown(header: str, batch: List[Item], page_idx: int, page_total: int) -> str:
    suffix = f"（{page_idx}/{page_total}）" if page_total > 1 else ""
    lines = [f"**{header}{suffix}**", ""]
    for idx, it in enumerate(batch, 1):
        display_title = it.zh_title or it.title
        lines.append(f"{idx}. **[{it.content_type}] {display_title}**")
        if it.zh_title and it.zh_title != it.title:
            lines.append(f"   - 原题：{it.title}")

        # 简洁数据栏：仅保留发布日期与视频/社区数据两项
        m_str = format_metrics(it.metrics)
        data_line = f"{it.published_at_bj} | {m_str}" if m_str else it.published_at_bj
        lines.append(f"   - 数据：{data_line}")
        if it.outlier_note:
            lines.append(f"   - 异常信号：{it.outlier_note}")

        if it.origin_trace:
            lines.append(f"   - 溯源：{it.origin_trace}")
        if it.zh_time_origin:
            lines.append(f"   - 首次披露：{it.zh_time_origin}")
        elif it.time_note:
            lines.append(f"   - 时间说明：{it.time_note}")

        bg = it.channel_bg or it.source_name
        if it.duration_hint:
            bg += f" | 时长：{it.duration_hint}"
        lines.append(f"   - 频道/平台：{bg}")

        if it.host_info:
            lines.append(f"   - 主持人：{it.host_info}")
        people_all = list(it.people_cards)
        if it.zh_guest:
            people_all.append(it.zh_guest)
        if people_all:
            lines.append(f"   - 嘉宾/人物：{'；'.join(people_all)}")

        if it.zh_brief:
            lines.append(f"   - 关键事实/观点：{it.zh_brief}")
        elif it.key_facts:
            lines.append(f"   - 关键事实/观点：{' / '.join(it.key_facts[:2])}")
        else:
            lines.append("   - 关键事实/观点：简介信息不足，暂无具体论点细节")

        ch_list = it.zh_chapters or it.chapters
        if ch_list:
            lines.append(f"   - 章节目录：{' | '.join(ch_list[:5])}")
        lines.append(f"   - 链接：[{it.url}]({it.url})")
        lines.append("")
    return "\n".join(lines).strip()


def load_local_env() -> None:
    env_path = ROOT / ".env"
    if not env_path.exists():
        return
    for raw in env_path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        k, v = line.split("=", 1)
        k = k.strip()
        v = v.strip().strip('"').strip("'")
        if k and k not in os.environ:
            os.environ[k] = v


NUM_BADGES = ["①", "②", "③", "④", "⑤", "⑥", "⑦", "⑧"]


CAT_STYLE = {
    "大佬暴论": ("🟠", "核心原话"),
    "巨头突破": ("🟣", "突破亮点"),
    "赚钱案例": ("🟢", "赚钱打法"),
    "痛点报告": ("🔵", "核心结论"),
    "其他": ("🔹", "关键事实"),
}


def build_item_card_markdown(idx: int, it: Item) -> str:
    badge = NUM_BADGES[idx - 1] if 1 <= idx <= len(NUM_BADGES) else f"{idx}."
    display_title = it.zh_title or it.title
    cat = it.zh_category or ("大佬暴论" if it.priority else "其他")
    icon, fact_label = CAT_STYLE.get(cat, ("🔹", "关键事实"))

    # 1. 首行直击传播中心：【核心锚点】+ 核心结论/爆点
    if it.outlier_note:
        anchor_txt = f"🔥 {it.zh_anchor}" if it.zh_anchor else "🔥 异常爆量"
        lines: List[str] = [f"**{badge} 【{anchor_txt}】{display_title}**"]
        lines.append(f"• **异动数据**：{it.outlier_note.replace('🔥 ', '')}")
    elif it.zh_anchor:
        lines = [f"**{badge} {icon}【{it.zh_anchor}】{display_title}**"]
    else:
        lines = [f"**{badge} {icon}「{it.content_type}」{display_title}**"]

    # 2. 最硬的 1~2 行核心事实/原话/打法
    if it.zh_brief:
        brief = it.zh_brief
    elif it.key_facts:
        brief = " / ".join(it.key_facts[:2])
    else:
        brief = "简介信息不足，暂无具体论点细节"
    lines.append(f"• **{fact_label}**：{brief}")

    # 3. 人物身份（仅在确有补充价值时出现）
    people_all = list(it.people_cards)
    if it.zh_guest:
        people_all.append(it.zh_guest)
    if people_all:
        lines.append(f"• **人物背景**：{'；'.join(people_all)}")

    # 4. 确定性内容类型 + 时长 + 溯源/首次披露
    meta_bits = [it.content_type]
    if it.duration_hint:
        meta_bits.append(it.duration_hint)
    if it.origin_trace:
        meta_bits.append(it.origin_trace)
    if it.zh_time_origin or it.time_note:
        meta_bits.append(it.zh_time_origin or it.time_note)
    lines.append(f"• **形式/溯源**：{' · '.join(meta_bits)}")

    ch_list = it.zh_chapters or it.chapters
    if ch_list:
        lines.append("• **章节**：" + " / ".join(ch_list[:4]))

    # 5. 底部 2 行紧凑核验栏（频道/日期/数据/原链接 + 斜体英文原题）
    bg = it.channel_bg or it.source_name
    if it.host_info and it.host_info not in bg:
        bg += f"（{it.host_info}）"
    short_dt = it.published_at_bj[5:] if len(it.published_at_bj) >= 16 else it.published_at_bj
    m_str = format_metrics(it.metrics)
    bottom_parts = [bg, short_dt]
    if m_str:
        bottom_parts.append(f"📊 {m_str}")
    bottom_parts.append(f"🔗 [直达原链接]({it.url})")
    lines.append(" ｜ ".join(bottom_parts))

    if it.zh_title and it.zh_title != it.title:
        lines.append(f"*原题：{it.title}*")
    return "\n".join(lines)


def build_feishu_card(
    header: str,
    batch: List[Item],
    page_idx: int,
    page_total: int,
    template: str = "blue",
    footer_note: str = "",
) -> Dict[str, Any]:
    suffix = f"（{page_idx}/{page_total}）" if page_total > 1 else ""
    elements: List[Dict[str, Any]] = []
    for idx, it in enumerate(batch, 1):
        if idx > 1:
            elements.append({"tag": "hr"})
        elements.append({"tag": "markdown", "content": build_item_card_markdown(idx, it)})
    if footer_note:
        elements.append({"tag": "hr"})
        elements.append({"tag": "note", "elements": [{"tag": "plain_text", "content": footer_note}]})
    return {
        "config": {"wide_screen_mode": True},
        "header": {
            "title": {"tag": "plain_text", "content": f"{header}{suffix}"[:60]},
            "template": template,
        },
        "elements": elements,
    }


def send_feishu_batch(
    cfg: Dict[str, Any],
    header: str,
    batch: List[Item],
    page_idx: int,
    page_total: int,
    idempotency_key: str,
    template: str = "blue",
    footer_note: str = "",
) -> Dict[str, Any]:
    load_local_env()
    webhook_env = cfg.get("webhook_env", "FEISHU_WEBHOOK_URL")
    secret_env = cfg.get("webhook_secret_env", "FEISHU_WEBHOOK_SECRET")
    webhook_url = os.environ.get(webhook_env, "").strip()
    if cfg.get("mode") == "webhook":
        if not webhook_url:
            return {"ok": False, "uncertain": False, "error": f"missing {webhook_env} in .env or environment"}
        card = build_feishu_card(header, batch, page_idx, page_total, template=template, footer_note=footer_note)
        payload: Dict[str, Any] = {"msg_type": "interactive", "card": card}
        secret = os.environ.get(secret_env, "").strip()
        if secret:
            ts = str(int(time.time()))
            string_to_sign = f"{ts}\n{secret}".encode("utf-8")
            sign = base64.b64encode(hmac.new(string_to_sign, digestmod=hashlib.sha256).digest()).decode("utf-8")
            payload["timestamp"] = ts
            payload["sign"] = sign
        try:
            r = httpx.post(webhook_url, json=payload, timeout=15.0)
            data = r.json()
            ok = r.status_code == 200 and data.get("code") == 0
            return {"ok": ok, "uncertain": False, "channel": "webhook", "status_code": r.status_code, "raw": data}
        except httpx.TimeoutException:
            return {"ok": False, "uncertain": True, "channel": "webhook", "error": "webhook timeout (uncertain)"}
        except Exception as exc:
            return {"ok": False, "uncertain": False, "channel": "webhook", "error": f"{type(exc).__name__}: {exc}"}

    # Fallback to lark-cli markdown post if mode != webhook
    md = build_markdown(header, batch, page_idx, page_total)
    if footer_note:
        md += f"\n\n---\n{footer_note}"
    return send_feishu_markdown(cfg, md, idempotency_key)


def send_feishu_markdown(cfg: Dict[str, Any], markdown_text: str, idempotency_key: str) -> Dict[str, Any]:
    lark_bin = shutil.which("lark-cli.cmd") or shutil.which("lark-cli.exe") or shutil.which("lark-cli")
    if not lark_bin:
        return {"ok": False, "uncertain": False, "error": "lark-cli not found in PATH"}
    cmd = [
        lark_bin,
        "im",
        "+messages-send",
        "--as",
        cfg.get("identity", "bot"),
        "--user-id",
        cfg["user_open_id"],
        "--markdown",
        "-",
        "--idempotency-key",
        idempotency_key[:50],
    ]
    env = {**os.environ, "PYTHONUTF8": "1"}
    try:
        proc = subprocess.run(
            cmd,
            input=markdown_text,
            text=True,
            encoding="utf-8",
            capture_output=True,
            timeout=30,
            env=env,
        )
    except subprocess.TimeoutExpired:
        return {"ok": False, "uncertain": True, "error": "lark-cli timeout (delivery status uncertain)"}

    try:
        parsed = json.loads(proc.stdout)
    except Exception:
        return {
            "ok": False,
            "uncertain": proc.returncode == 0,
            "returncode": proc.returncode,
            "error": (proc.stderr or proc.stdout or "non-json output")[:300],
        }
    ok = proc.returncode == 0 and parsed.get("ok") is True
    msg_id = ((parsed.get("data") or {}).get("message_id")) or ""
    return {"ok": ok, "uncertain": False, "message_id": msg_id, "error": parsed.get("error")}


def chunk_list(items: List[Item], size: int) -> List[List[Item]]:
    return [items[i : i + size] for i in range(0, len(items), size)]


def collect_all(cfg: Dict[str, Any], known_keys: set[str]) -> Tuple[List[Dict[str, Any]], List[Item]]:
    yt_channels = json.loads(YT_FILE.read_text(encoding="utf-8"))
    source_details: List[Dict[str, Any]] = []
    all_items: List[Item] = []

    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as yt_pool, concurrent.futures.ThreadPoolExecutor(max_workers=6) as other_pool:
        yt_futs = [yt_pool.submit(fetch_youtube_channel, ch) for ch in yt_channels]
        rss_futs = [other_pool.submit(fetch_rss_blog, s) for s in cfg.get("rss_blogs", [])]
        hn_fut = other_pool.submit(fetch_hacker_news, cfg.get("hacker_news", {}))
        html_futs = [other_pool.submit(fetch_anthropic_news, s, known_keys) for s in cfg.get("html_sources", [])]

        for fut in yt_futs + rss_futs + [hn_fut] + html_futs:
            detail, items = fut.result()
            source_details.append(detail)
            all_items.extend(items)

    # Deduplicate within this run by content_key
    dedup_map: Dict[str, Item] = {}
    for it in all_items:
        if it.content_key not in dedup_map:
            dedup_map[it.content_key] = it
    return source_details, list(dedup_map.values())


def save_items(conn: sqlite3.Connection, items: List[Item], status: str, msg_id: str = "", batch_id: str = "") -> None:
    ts = now_str()
    for it in items:
        conn.execute(
            """
            INSERT INTO items (
                content_key, source_id, source_name, title, url, published_at_bj,
                first_seen_at_bj, metrics_json, status, pushed_at_bj, message_id, batch_id
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(content_key) DO UPDATE SET
                metrics_json=excluded.metrics_json,
                status=excluded.status,
                pushed_at_bj=CASE WHEN excluded.status='pushed' THEN excluded.pushed_at_bj ELSE items.pushed_at_bj END,
                message_id=CASE WHEN excluded.message_id<>'' THEN excluded.message_id ELSE items.message_id END,
                batch_id=CASE WHEN excluded.batch_id<>'' THEN excluded.batch_id ELSE items.batch_id END
            """,
            (
                it.content_key,
                it.source_id,
                it.source_name,
                it.title,
                it.url,
                it.published_at_bj,
                ts,
                json.dumps(it.metrics, ensure_ascii=False),
                status,
                ts if status == "pushed" else "",
                msg_id,
                batch_id,
            ),
        )
    conn.commit()


def main() -> int:
    ap = argparse.ArgumentParser(description="Overseas AI Radar (Local Zero-Token)")
    ap.add_argument("--init-baseline", action="store_true", help="Record all current items as baseline without pushing")
    ap.add_argument("--deploy-test", action="store_true", help="Send a labeled deployment test message with real collected items")
    ap.add_argument("--poll", action="store_true", help="Normal scheduled poll: push only newly discovered items")
    ap.add_argument("--with-llm", action="store_true", help="Opt-in: enable Chinese LLM translation/brief for this run")
    args = ap.parse_args()
    mode = "init-baseline" if args.init_baseline else ("deploy-test" if args.deploy_test else "poll")

    LOG_DIR.mkdir(parents=True, exist_ok=True)
    cfg = json.loads(SOURCES_FILE.read_text(encoding="utf-8"))
    use_llm = bool(args.with_llm or cfg.get("feishu", {}).get("llm_enrich_enabled", False))
    conn = init_db()
    started = now_str()
    run_id = f"{mode}_{now_bj().strftime('%Y%m%d_%H%M%S')}"

    known_rows = conn.execute("SELECT content_key, status FROM items").fetchall()
    known_keys = {k for k, _ in known_rows}
    already_done = {k for k, st in known_rows if st in ("baseline", "pushed", "send_uncertain")}

    source_details, fetched_items = collect_all(cfg, known_keys)
    snapshots_recorded = record_view_snapshots(conn, fetched_items)
    new_items = [it for it in fetched_items if it.content_key not in already_done]
    new_items.sort(key=lambda x: x.published_ts, reverse=True)
    dedup_count = len(fetched_items) - len(new_items)

    receipts: List[Dict[str, Any]] = []
    pushed_total = 0
    outlier_pushed = 0
    enrich_info: Dict[str, Any] = {"status": "not_run", "enriched": 0}

    if mode == "init-baseline":
        save_items(conn, new_items, status="baseline")
    elif mode == "deploy-test":
        # Pick up to 4 real recent items across different sources (prioritize last 72h)
        cutoff = int((now_bj() - timedelta(hours=72)).timestamp())
        recent = [it for it in fetched_items if it.published_ts >= cutoff]
        recent.sort(key=lambda x: (1 if x.priority else 0, x.published_ts), reverse=True)
        picked: List[Item] = []
        seen_src: set[str] = set()
        for it in recent:
            if it.source_type not in seen_src or len(picked) < 4:
                picked.append(it)
                seen_src.add(it.source_type)
            if len(picked) >= 4:
                break
        if not picked and fetched_items:
            picked = fetched_items[:3]
        if use_llm:
            enrich_info = enrich_items_zh(picked)
        else:
            enrich_info = {"status": "disabled_zero_llm", "enriched": 0}
        header = f"📡 海外 AI 情报雷达 · 排版升级测试（{now_bj().strftime('%m-%d %H:%M')}）"
        footer = "本地定时托管 · 覆盖 37 个海外源 · 重点橙卡 / 爆量红卡 / 常规蓝卡 · 每条独立分隔线"
        idem = f"test-{hashlib.sha1(run_id.encode()).hexdigest()[:16]}"
        rec = send_feishu_batch(cfg["feishu"], header, picked, 1, 1, idem, template="blue", footer_note=footer)
        receipts.append({"batch": "deploy-test", "count": len(picked), **rec})
        if rec.get("ok"):
            pushed_total = len(picked)
            # Ensure all fetched items are baselined (and picked marked pushed)
            save_items(conn, [it for it in new_items if it not in picked], status="baseline")
            save_items(conn, picked, status="pushed", msg_id=rec.get("message_id", ""), batch_id=run_id)
    else:
        # Normal poll: zero LLM by default unless explicitly opted in
        if new_items and use_llm:
            enrich_info = enrich_items_zh(new_items)
        else:
            enrich_info = {"status": "disabled_zero_llm" if new_items else "no_new_items", "enriched": 0}
        # Split priority vs regular, chunk strictly to prevent >8 item drop!
        prio_items = [it for it in new_items if it.priority]
        reg_items = [it for it in new_items if not it.priority]
        feishu_cfg = cfg["feishu"]
        prio_chunks = chunk_list(prio_items, int(feishu_cfg.get("priority_max_items_per_message", 3)))
        reg_chunks = chunk_list(reg_items, int(feishu_cfg.get("max_items_per_message", 6)))
        footer = f"海外 AI 情报雷达 · 本地定时托管 · 覆盖 {len(source_details)} 个海外源"

        for idx, chunk in enumerate(prio_chunks, 1):
            keys_hash = hashlib.sha1(",".join(sorted(x.content_key for x in chunk)).encode()).hexdigest()[:20]
            rec = send_feishu_batch(
                feishu_cfg,
                f"🔴 海外 AI 重点动态（{now_bj().strftime('%m-%d %H:%M')}）",
                chunk,
                idx,
                len(prio_chunks),
                f"prio-{keys_hash}",
                template="orange",
                footer_note=footer,
            )
            receipts.append({"batch": f"prio-{idx}/{len(prio_chunks)}", "count": len(chunk), **rec})
            if rec.get("ok"):
                pushed_total += len(chunk)
                save_items(conn, chunk, status="pushed", msg_id=rec.get("message_id", ""), batch_id=run_id)
            elif rec.get("uncertain"):
                save_items(conn, chunk, status="send_uncertain", batch_id=run_id)

        for idx, chunk in enumerate(reg_chunks, 1):
            keys_hash = hashlib.sha1(",".join(sorted(x.content_key for x in chunk)).encode()).hexdigest()[:20]
            rec = send_feishu_batch(
                feishu_cfg,
                f"📡 海外 AI 新增情报（{now_bj().strftime('%m-%d %H:%M')}）",
                chunk,
                idx,
                len(reg_chunks),
                f"reg-{keys_hash}",
                template="blue",
                footer_note=footer,
            )
            receipts.append({"batch": f"reg-{idx}/{len(reg_chunks)}", "count": len(chunk), **rec})
            if rec.get("ok"):
                pushed_total += len(chunk)
                save_items(conn, chunk, status="pushed", msg_id=rec.get("message_id", ""), batch_id=run_id)
            elif rec.get("uncertain"):
                save_items(conn, chunk, status="send_uncertain", batch_id=run_id)

        # Extra trigger: abnormal traffic / outlier alerts (independent of first-release push)
        outlier_hits = detect_outlier_items(conn, fetched_items)
        new_keys_this_run = {x.content_key for x in new_items}
        outlier_hits = [h for h in outlier_hits if h[0].content_key not in new_keys_this_run]
        if outlier_hits:
            out_items = [h[0] for h in outlier_hits]
            if use_llm:
                enrich_items_zh(out_items)
            out_chunks = chunk_list(outlier_hits, int(feishu_cfg.get("priority_max_items_per_message", 3)))
            for idx, ch_hits in enumerate(out_chunks, 1):
                ch_items = [h[0] for h in ch_hits]
                keys_hash = hashlib.sha1(",".join(sorted(h[1] for h in ch_hits)).encode()).hexdigest()[:20]
                rec = send_feishu_batch(
                    feishu_cfg,
                    f"🔥 海外 AI 异常爆量预警（{now_bj().strftime('%m-%d %H:%M')}）",
                    ch_items,
                    idx,
                    len(out_chunks),
                    f"out-{keys_hash}",
                    template="red",
                    footer_note=footer,
                )
                receipts.append({"batch": f"outlier-{idx}/{len(out_chunks)}", "count": len(ch_items), **rec})
                if rec.get("ok"):
                    outlier_pushed += len(ch_items)
                    ts_now = now_str()
                    for it_o, akey, kind, sc, vph_v, base_v in ch_hits:
                        conn.execute(
                            """
                            INSERT OR IGNORE INTO outlier_alerts
                            (alert_key, content_key, kind, score, vph, views, baseline_views, alerted_at_bj, message_id)
                            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                            """,
                            (
                                akey,
                                it_o.content_key,
                                kind,
                                sc,
                                vph_v,
                                int(it_o.metrics.get("views", 0)),
                                base_v,
                                ts_now,
                                rec.get("message_id", ""),
                            ),
                        )
                    conn.commit()

    sources_ok = sum(1 for s in source_details if s.get("status") == "ok")
    sources_failed = sum(1 for s in source_details if s.get("status") == "error")
    finished = now_str()
    conn.execute(
        """
        INSERT INTO runs (
            run_id, mode, started_at_bj, finished_at_bj, sources_ok, sources_failed,
            fetched_total, dedup_total, new_total, pushed_total, feishu_receipts_json, source_details_json
        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        """,
        (
            run_id,
            mode,
            started,
            finished,
            sources_ok,
            sources_failed,
            len(fetched_items),
            dedup_count,
            len(new_items),
            pushed_total,
            json.dumps(receipts, ensure_ascii=False),
            json.dumps(source_details, ensure_ascii=False),
        ),
    )
    conn.commit()
    conn.close()

    summary = {
        "run_id": run_id,
        "mode": mode,
        "started_at_bj": started,
        "finished_at_bj": finished,
        "sources_ok": sources_ok,
        "sources_failed": sources_failed,
        "fetched_total": len(fetched_items),
        "dedup_total": dedup_count,
        "new_total": len(new_items),
        "pushed_total": pushed_total,
        "outlier_pushed": outlier_pushed,
        "snapshots_recorded": snapshots_recorded,
        "enrich": enrich_info,
        "feishu_receipts": receipts,
        "failed_sources": [s for s in source_details if s.get("status") == "error"],
    }
    (LOG_DIR / f"{run_id}.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8")
    (LOG_DIR / "latest_run.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8")
    print(json.dumps(summary, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
