#!/usr/bin/env python3
"""
FUT.GG 每日内容上新 (FC内容更新 · SBC / 目标 / 进化) 自动监控、V2.1 出图与 Discord 推送脚本。

核心特性：
1. 英国当地时间（Europe/London，自动适配冬令时 GMT / 夏令时 BST）精准窗口轮询：
   - 每日下午窗口：英国时间 18:01 - 18:17，每 2 分钟轮询一次；
   - 每周四上午窗口：英国时间 08:01 - 08:31，每 5 分钟轮询一次；
   - 搭配 GitHub Actions 双小时 UTC Cron（55 16,17 * * * 与 55 6,7 * * 4），非目标季节触发自动静默退出，
     目标窗口内保持单浏览器实例精准踩点轮询，彻底消除 GitHub Cron 调度抖动。
2. 严格全量中文就绪闸门（Chinese-Only Completeness Gate）：
   - 同时对照英文版 (/whats-new/) 与简体中文版 (/zh-cn/whats-new/)，确保当次上新的所有 SBC、目标、进化
     条目均已在中文区收录，且详情页描述、要求、子任务、奖励、进化升级项与官方简中比赛风格均完成中文化后，
     才统一作图推送，彻底避免中英混杂或漏掉部分条目。
3. 强制兜底状态与异常通知：
   - 窗口结束若仍未推送，必定推送一条 Discord 状态说明（区分：中文尚未同步完成 / 本轮无内容更新 / 任务执行失败）。
4. 1:1 复刻定稿版 V2.1 FC INFO 三大模块卡片：
   - SBC（单页最多 4 项）、目标（单页最多 4 组）、进化（单页最多 2 项），2x Retina 高清输出。
"""

from __future__ import annotations

import base64
import hashlib
import html
import json
import math
import os
import re
import sys
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any
from zoneinfo import ZoneInfo

from playwright.sync_api import BrowserContext, Page, Route, sync_playwright

# ==============================================================================
# 基础配置
# ==============================================================================
FUTGG_BASE = "https://www.fut.gg"
WHATS_NEW_EN_URL = os.getenv("FUTGG_WHATS_NEW_EN_URL", f"{FUTGG_BASE}/whats-new/")
WHATS_NEW_ZH_URL = os.getenv("FUTGG_WHATS_NEW_ZH_URL", f"{FUTGG_BASE}/zh-cn/whats-new/")
PLAYSTYLES_ZH_URL = os.getenv("FUTGG_PLAYSTYLES_ZH_URL", f"{FUTGG_BASE}/zh-cn/playstyles/")

SNAPSHOT_PATH = Path(os.getenv("SNAPSHOT_PATH", "snapshots/daily_content.json"))
OUTPUT_DIR = Path(os.getenv("OUTPUT_DIR", "out_daily_content_cards"))
LOGO_PATH = Path(os.getenv("FC_INFO_LOGO_PATH", "assets/fc_info_logo.png"))

DISCORD_WEBHOOK_URL = os.getenv("DISCORD_WEBHOOK_URL", "").strip()
DISCORD_THREAD_ID = os.getenv("DISCORD_THREAD_ID", "").strip()

# 运行模式：auto（schedule 事件走英国时间窗口轮询；手动触发走单次立即巡检）/ window / once
SCHEDULE_MODE = os.getenv("SCHEDULE_MODE", "auto").strip().lower()
GITHUB_EVENT_NAME = os.getenv("GITHUB_EVENT_NAME", "").strip().lower()
GITHUB_RUN_URL = os.getenv("GITHUB_RUN_URL", "").strip()

# 手动测试 / 调试开关
FORCE_TEST_COUNT = int(os.getenv("FORCE_TEST_COUNT", "0"))
IGNORE_ZH_GATE = os.getenv("IGNORE_ZH_GATE", "false").lower() in ("1", "true", "yes")
DRY_RUN = os.getenv("DRY_RUN", "false").lower() in ("1", "true", "yes")
NOTIFY_ON_NO_DIFF = os.getenv("NOTIFY_ON_NO_DIFF", "true").lower() in ("1", "true", "yes")

MAX_SBC_PER_PAGE = 4
MAX_OBJ_PER_PAGE = 4
MAX_EVO_PER_PAGE = 2

UK_TZ = ZoneInfo("Europe/London")
BEIJING_TZ = timezone(timedelta(hours=8))

# 常见广告与悬浮视频贴片域名拦截列表
AD_BLOCK_PATTERNS = (
    "googlesyndication.com",
    "doubleclick.net",
    "googleadservices.com",
    "adservice.google.",
    "playwire.com",
    "intergient.com",
    "nitropay.com",
    "snigelweb.com",
    "primis.tech",
    "vdo.ai",
    "connatix.com",
    "brid.tv",
    "ex.co",
    "adnxs.com",
    "pubmatic.com",
    "rubiconproject.com",
    "openx.net",
    "criteo.com",
    "amazon-adsystem.com",
    "imasdk.googleapis.com",
    "taboola.com",
    "outbrain.com",
    "3lift.com",
    "casalemedia.com",
    "indexww.com",
    "quantserve.com",
    "scorecardresearch.com",
)

# 内嵌 FC INFORMATION 官方绿色图标（若本地存在 assets/fc_info_logo.png 则优先读取本地文件）
DEFAULT_LOGO_B64 = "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"

# 常见合法的 FC 英文专有名词/缩写白名单（在中文校验中不视作“未翻译”）
EN_WHITELIST_PATTERNS = [
    r"\b(?:Squad Battles|Division Rivals|Rivals|Rush|Champions|Live Events?|Live Event)\b",
    r"\b(?:FC Pro|FC Points?|FUT|Ultimate Team|TOTW|TOTS|TOTY|ICONs?|Heroes?|Hero)\b",
    r"\b(?:OVR|PAC|SHO|PAS|DRI|DEF|PHY|SM|WF|SBC|SP|XP|MAX|MIN|PS\+?)\b",
    r"\b(?:Premier League|LaLiga|LALIGA|EA SPORTS|Bundesliga|Serie A|Ligue 1|MLS|WSL|UEFA|UCL|UEL|UECL|UWCL)\b",
    r"\b(?:GK|CB|LB|RB|LWB|RWB|CDM|CM|CAM|LM|RM|LW|RW|CF|ST)\b",
    r"\b(?:PlayStyles?\+?|Evolutions?|Evo|Pro Open|Barclaysmen|Winter Wildcards?)\b",
    r"\b(?:FC\s?2[4-9]|EA\s?FC)\b",
]
EN_WHITELIST_RE = re.compile("|".join(EN_WHITELIST_PATTERNS), re.IGNORECASE)
CJK_RE = re.compile(r"[\u4e00-\u9fff]")

# 统一 FUT.GG 上限符号 SVG（上横杠 + 上箭头）
CAP_ICON_SVG = (
    '<svg class="cap-ico" viewBox="0 0 12 12" fill="none" stroke="currentColor" '
    'stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round">'
    '<path d="M2 2h8"/><path d="M6 10V4"/><path d="M3.5 6.5L6 4l2.5 2.5"/></svg>'
)

PTS_ICON_HTML = (
    '<span class="pts-ico"><svg width="10" height="10" viewBox="0 0 24 24" '
    'fill="currentColor"><polygon points="12,2 21,7 21,17 12,22 3,17 3,7"/></svg></span>'
)

REWARD_FALLBACK_ICONS = {
    "pack": '<span class="reward-ico ico-pack"><svg width="10" height="10" viewBox="0 0 24 24" fill="currentColor"><rect x="4" y="2" width="16" height="20" rx="3"/></svg></span>',
    "evo": '<span class="reward-ico ico-evo"><svg width="10" height="10" viewBox="0 0 24 24" fill="currentColor"><path d="M12 2l3 7h7l-5.5 4.5L18.5 21 12 16.5 5.5 21l2-7.5L2 9h7z"/></svg></span>',
    "player": '<span class="reward-ico ico-player"><svg width="10" height="10" viewBox="0 0 24 24" fill="currentColor"><circle cx="12" cy="8" r="4"/><path d="M5 20c0-4 3-6 7-6s7 2 7 6"/></svg></span>',
    "sp": '<span class="reward-ico ico-sp"><svg width="10" height="10" viewBox="0 0 24 24" fill="currentColor"><polygon points="12,2 22,12 12,22 2,12"/></svg></span>',
    "token": '<span class="reward-ico ico-token"><svg width="10" height="10" viewBox="0 0 24 24" fill="currentColor"><circle cx="12" cy="12" r="9"/></svg></span>',
}


def get_logo_data_uri() -> str:
    if LOGO_PATH.is_file():
        b64 = base64.b64encode(LOGO_PATH.read_bytes()).decode("ascii")
        ext = LOGO_PATH.suffix.lower().lstrip(".") or "png"
        mime = "jpeg" if ext in ("jpg", "jpeg") else ext
        return f"data:image/{mime};base64,{b64}"
    return f"data:image/png;base64,{DEFAULT_LOGO_B64}"


def now_uk() -> datetime:
    return datetime.now(UK_TZ)


def now_beijing() -> datetime:
    return datetime.now(BEIJING_TZ)


def block_ads_route(route: Route) -> None:
    url = route.request.url.lower()
    if any(pat in url for pat in AD_BLOCK_PATTERNS):
        route.abort()
        return
    route.continue_()


# ==============================================================================
# 英国当地时间（自动适配 GMT/BST 冬夏令时）轮询窗口调度器
# ==============================================================================
def resolve_uk_polling_window(dt_uk: datetime) -> dict[str, Any] | None:
    """
    根据当前英国当地时间（Europe/London）判断是否处于目标轮询窗口（含提前 15 分钟预热期）。
    - 每日下午窗口：18:01 - 18:17，每 2 分钟轮询一次（9 轮）
    - 每周四上午窗口：周四 08:01 - 08:31，每 5 分钟轮询一次（7 轮）
    若为 GitHub Actions 双小时 UTC Cron 的非目标季节触发，返回 None（静默退出）。
    """
    day_base = dt_uk.replace(hour=0, minute=0, second=0, microsecond=0)

    # 窗口 1：每日 18:01 - 18:17（接受 17:45 - 18:22 触发进入）
    daily_start = day_base.replace(hour=18, minute=1)
    daily_end = day_base.replace(hour=18, minute=17)
    if day_base.replace(hour=17, minute=45) <= dt_uk <= day_base.replace(hour=18, minute=22):
        return {
            "name": "每日 18:01-18:17 (UK)",
            "start": daily_start,
            "end": daily_end,
            "interval_sec": 120,
            "tz_abbr": dt_uk.tzname() or "UK",
        }

    # 窗口 2：每周四 08:01 - 08:31（weekday() == 3 为周四，接受 07:45 - 08:36 触发进入）
    if dt_uk.weekday() == 3:
        thu_start = day_base.replace(hour=8, minute=1)
        thu_end = day_base.replace(hour=8, minute=31)
        if day_base.replace(hour=7, minute=45) <= dt_uk <= day_base.replace(hour=8, minute=36):
            return {
                "name": "周四 08:01-08:31 (UK)",
                "start": thu_start,
                "end": thu_end,
                "interval_sec": 300,
                "tz_abbr": dt_uk.tzname() or "UK",
            }

    return None


def should_use_window_loop() -> bool:
    if FORCE_TEST_COUNT > 0:
        return False
    if SCHEDULE_MODE == "window":
        return True
    if SCHEDULE_MODE == "once":
        return False
    # auto：仅 GitHub Actions schedule 定时触发启用窗口轮询，手动触发直接单次执行
    return GITHUB_EVENT_NAME == "schedule"


# ==============================================================================
# 严格中文完整度校验（防止 FUT.GG 先发英文 CDN 导致中英混杂或漏项）
# ==============================================================================
def has_cjk(text: str) -> bool:
    return bool(CJK_RE.search(text or ""))


def is_untranslated_english(text: str) -> bool:
    """
    判断一段面向玩家的描述/要求/奖励文案是否仍为未翻译的英文回退文本。
    返回 True 表示检测到明显英文句子且不含中文。
    """
    if not text or not text.strip():
        return False
    cleaned = EN_WHITELIST_RE.sub(" ", text)
    if has_cjk(cleaned):
        return False
    # 剔除数字、符号、百分比、常见单字母缩写后检查剩余英文单词
    words = re.findall(r"[A-Za-z]{2,}", cleaned)
    alpha_chars = sum(len(w) for w in words)
    # 超过 3 个英文单词或 16 个纯英文字母且完全没有汉字，判定为未本地化
    return len(words) >= 3 or alpha_chars >= 16


NON_PLAYER_REWARD_KW_RE = re.compile(
    r"\b(Pack|Pick|Players?|Gold|Silver|Bronze|Rare|Badge|Trophy|Kit|Evo|Evolution|"
    r"Token|Points|Complete|Win|Score|Assist|Play|Upgrade|Challenge|Reward|Cosmetic|"
    r"Fireworks|Celebration|Loan|Season|Objective|Group|Mixed|Campaign|Hero|Icon|TOTW|"
    r"Champions|Rivals|Squad|Battles|Rush|Draft|XP|SP|Untradeable)\b",
    re.I,
)


def is_likely_player_name(text: str) -> bool:
    """判断纯拉丁字母文本是否为球员专有姓名（如 Rodrigo De Paul、Virgil van Dijk），避免被误判为未中文化。"""
    s = (text or "").strip()
    if not s or has_cjk(s) or re.search(r"\d", s):
        return False
    if NON_PLAYER_REWARD_KW_RE.search(s):
        return False
    tokens = [t for t in re.split(r"[\s-]+", s) if t]
    if not (1 <= len(tokens) <= 4):
        return False
    return all(re.match(r"^[A-Za-zÀ-ÖØ-öø-ÿ'’.]+$", t) for t in tokens)


def is_untranslated_reward(rw: Any) -> bool:
    if isinstance(rw, dict):
        if rw.get("kind") == "player":
            return False
        rw_name = (rw.get("name") or "").strip()
    else:
        rw_name = str(rw or "").strip()
    if not rw_name or is_likely_player_name(rw_name):
        return False
    return is_untranslated_english(rw_name)


def validate_item_zh(category: str, item: dict[str, Any]) -> tuple[bool, list[str]]:
    """
    校验单个 SBC / 目标 / 进化 条目是否已完成简体中文化。
    返回 (是否通过, 未通过原因列表)。
    """
    reasons: list[str] = []
    name = (item.get("name") or "").strip()

    if not name:
        reasons.append("缺少名称")
        return False, reasons

    if category == "sbc":
        desc = (item.get("description") or "").strip()
        expiry = (item.get("expiry") or "").strip()
        reqs = item.get("requirements") or []
        sub_sbcs = item.get("sub_sbcs") or []
        rewards = item.get("rewards") or []

        if desc and is_untranslated_english(desc):
            reasons.append(f"SBC描述未中文化: {desc[:40]}")
        if expiry and is_untranslated_english(expiry):
            reasons.append(f"有效期未中文化: {expiry}")

        # 检查直接要求或子 SBC 要求
        all_req_texts: list[str] = [str(r) for r in reqs]
        for sub in sub_sbcs:
            all_req_texts.extend(str(r) for r in (sub.get("requirements") or []))
            for rw in sub.get("rewards") or []:
                rw_name = rw.get("name", "") if isinstance(rw, dict) else str(rw)
                if is_untranslated_reward(rw):
                    reasons.append(f"子SBC奖励未中文化: {rw_name[:36]}")

        for rt in all_req_texts:
            if is_untranslated_english(rt):
                reasons.append(f"要求未中文化: {rt[:40]}")

        for rw in rewards:
            rw_name = rw.get("name", "") if isinstance(rw, dict) else str(rw)
            if is_untranslated_reward(rw):
                reasons.append(f"奖励未中文化: {rw_name[:36]}")

        # 整体至少要在描述/要求/有效期/奖励中出现中文（排除球员名纯英文的正常情况）
        combined = " ".join(
            [desc, expiry]
            + all_req_texts
            + [rw.get("name", "") if isinstance(rw, dict) else str(rw) for rw in rewards]
        )
        if combined.strip() and not has_cjk(combined):
            reasons.append("SBC关键字段均无中文")

    elif category == "objectives":
        desc = (item.get("description") or "").strip()
        expiry = (item.get("expiry") or "").strip()
        group_rewards = item.get("group_rewards") or []
        sub_objs = item.get("sub_objectives") or []

        # EA 官方常驻英文电竞赛事目标（如 FC Pro Open Cup / Top 500）本身无官方中文翻译，不阻塞整批中文发布
        if re.search(r"FC\s*Pro\s*Open|Top\s*500|eChampions\s*League", name, re.I):
            return True, []

        if is_untranslated_english(name):
            reasons.append(f"目标组名未中文化: {name[:36]}")
        if desc and is_untranslated_english(desc):
            reasons.append(f"目标描述未中文化: {desc[:40]}")
        if expiry and is_untranslated_english(expiry):
            reasons.append(f"有效期未中文化: {expiry}")

        for rw in group_rewards:
            rw_name = rw.get("name", "") if isinstance(rw, dict) else str(rw)
            if is_untranslated_reward(rw):
                reasons.append(f"组奖励未中文化: {rw_name[:36]}")

        for sub in sub_objs:
            sname = (sub.get("name") or "").strip()
            sdesc = (sub.get("description") or "").strip()
            if is_untranslated_english(sname):
                reasons.append(f"子任务名未中文化: {sname[:36]}")
            if sdesc and is_untranslated_english(sdesc):
                reasons.append(f"子任务描述未中文化: {sdesc[:40]}")
            for rw in sub.get("rewards") or []:
                rw_name = rw.get("name", "") if isinstance(rw, dict) else str(rw)
                if is_untranslated_reward(rw):
                    reasons.append(f"子任务奖励未中文化: {rw_name[:36]}")

        if not sub_objs:
            reasons.append("未抓取到子任务列表")

    elif category == "evolutions":
        desc = (item.get("description") or "").strip()
        reqs = item.get("requirements") or []
        upgrades = item.get("upgrades") or []

        if is_untranslated_english(name):
            reasons.append(f"进化名未中文化: {name[:36]}")
        if desc and is_untranslated_english(desc):
            reasons.append(f"进化描述未中文化: {desc[:40]}")

        for req in reqs:
            k = (req.get("label") or "").strip()
            v = (req.get("value") or "").strip()
            if is_untranslated_english(k) or is_untranslated_english(v):
                reasons.append(f"球员要求未中文化: {k} {v}")

        for upg in upgrades:
            label = (upg.get("label") or "").strip()
            if is_untranslated_english(label):
                reasons.append(f"升级项/比赛风格未中文化: {label[:36]}")

        if not upgrades:
            reasons.append("未抓取到进化升级项")

    return len(reasons) == 0, reasons


def check_batch_zh_readiness(
    en_slugs: dict[str, list[str]],
    zh_slugs: dict[str, list[str]],
    extracted: dict[str, list[dict[str, Any]]],
    seen_slugs: dict[str, set[str]],
) -> tuple[bool, list[str]]:
    """
    校验本次所有新增条目（跨越 SBC / 目标 / 进化）是否全部达到“中文就绪”状态。
    """
    issues: list[str] = []
    cat_labels = {"sbc": "SBC", "objectives": "目标", "evolutions": "进化"}

    for cat in ("sbc", "objectives", "evolutions"):
        new_en = [s for s in en_slugs.get(cat, []) if s not in seen_slugs[cat]]
        zh_set = set(zh_slugs.get(cat, []))
        missing_in_zh = [s for s in new_en if s not in zh_set]
        if missing_in_zh:
            issues.append(
                f"{cat_labels[cat]} 英文区已上新但中文区尚未收录（{len(missing_in_zh)} 项）: "
                + ", ".join(missing_in_zh[:4])
            )

        for item in extracted.get(cat, []):
            ok, item_reasons = validate_item_zh(cat, item)
            if not ok:
                issues.append(
                    f"{cat_labels[cat]}「{item.get('name') or item.get('slug')}」: "
                    + "；".join(item_reasons[:2])
                )

    return len(issues) == 0, issues


# ==============================================================================
# 快照读写
# ==============================================================================
def load_snapshot() -> dict[str, Any]:
    default = {
        "sbc": {},
        "objectives": {},
        "evolutions": {},
        "updated_at": None,
    }
    if not SNAPSHOT_PATH.is_file():
        return default
    try:
        data = json.loads(SNAPSHOT_PATH.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            for k in ("sbc", "objectives", "evolutions"):
                if not isinstance(data.get(k), dict):
                    data[k] = {}
            return data
    except Exception as exc:
        print(f"[WARN] 读取快照失败，将重置快照: {exc}", file=sys.stderr)
    return default


def save_snapshot(snapshot: dict[str, Any]) -> None:
    SNAPSHOT_PATH.parent.mkdir(parents=True, exist_ok=True)
    snapshot["updated_at"] = now_beijing().isoformat(timespec="seconds")
    SNAPSHOT_PATH.write_text(
        json.dumps(snapshot, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )


def normalize_slug(href: str) -> str:
    if not href:
        return ""
    path = urllib.parse.urlparse(href).path.strip("/")
    if path.startswith("zh-cn/"):
        path = path[len("zh-cn/") :]
    return path


# ==============================================================================
# Playwright 抓取与 DOM 提取脚本
# ==============================================================================
CLEAN_OVERLAYS_JS = r"""
() => {
  const sels = [
    'iframe', 'video', '[id*="ad-"]', '[id*="ads"]', '[id*="nitro"]',
    '[id*="playwire"]', '[id*="snigel"]', '[id*="consent"]', '[id*="cookie"]',
    '[class*="consent"]', '[class*="cookie"]', '[class*="floating"]'
  ];
  for (const s of sels) {
    document.querySelectorAll(s).forEach((el) => {
      el.style.setProperty('display', 'none', 'important');
    });
  }
}
"""

EXTRACT_WHATS_NEW_JS = r"""
() => {
  const result = { sbc: [], objectives: [], evolutions: [] };
  const seen = { sbc: new Set(), objectives: new Set(), evolutions: new Set() };

  const main = document.querySelector('main') || document.body;
  const links = Array.from(main.querySelectorAll('a[href]'));

  for (const a of links) {
    // 严格排除顶部导航栏、侧边栏菜单与页脚链接（防止抓取 Streamlined SBC 求解器 / 目标追踪器）
    if (a.closest('header, nav, footer')) continue;
    const href = a.getAttribute('href') || '';
    const clean = href.replace(/^https?:\/\/[^/]+/i, '').replace(/^\/zh-cn/i, '');
    let cat = null;
    if (/^\/sbc\/(?:[^/]+\/)?\d+[-_][^/?#]+/.test(clean)) {
      cat = 'sbc';
    } else if (/^\/objectives\/(?:[^/]+\/)?\d+[-_][^/?#]+/.test(clean)) {
      cat = 'objectives';
    } else if (/^\/evolutions\/\d+[-_][^/?#]+/.test(clean)) {
      cat = 'evolutions';
    }
    if (!cat) continue;
    const slug = clean.replace(/^\/+|\/+$/g, '');
    if (seen[cat].has(slug)) continue;
    seen[cat].add(slug);

    const img = a.querySelector('img');
    result[cat].push({
      slug,
      href: a.href,
      title: (a.innerText || '').trim().split('\n')[0] || '',
      img_url: img ? (img.currentSrc || img.src || '') : ''
    });
  }
  return result;
}
"""

EXTRACT_PLAYSTYLES_DICT_JS = r"""
() => {
  const map = {};
  const addEntry = (key, name, src) => {
    if (!key || !name) return;
    const k = key.toLowerCase().trim();
    if (k) map[k] = { name: name.trim(), src: src || '' };
  };
  const links = Array.from(document.querySelectorAll('a[href*="/playstyles/"]'));
  for (const a of links) {
    const href = a.getAttribute('href') || '';
    const img = a.querySelector('img');
    const src = img ? (img.currentSrc || img.src || '') : '';
    const textName = (a.innerText || '').split('\n').map(s => s.trim()).filter(Boolean)[0] || '';
    const alt = img ? (img.alt || '').trim() : '';
    const name = textName || alt;
    if (!name) continue;
    const slugM = href.match(/\/playstyles\/([^/?#]+)/i);
    if (slugM) addEntry(slugM[1], name, src);
    if (src) {
      const fileM = src.match(/\/([^/?#.]+)\.(?:png|webp|svg)/i);
      if (fileM) addEntry(fileM[1], name, src);
      const idM = src.match(/(\d+)(?:\.(?:png|webp|svg)|_)/i);
      if (idM) addEntry(idM[1], name, src);
    }
    if (alt) addEntry(alt, name, src);
    addEntry(name, name, src);
  }
  const imgs = Array.from(document.querySelectorAll('img'));
  for (const img of imgs) {
    const src = img.currentSrc || img.src || '';
    const alt = (img.alt || img.title || '').trim();
    if (!src || !alt) continue;
    if (/playstyle/i.test(src)) {
      const fileM = src.match(/\/([^/?#.]+)\.(?:png|webp|svg)/i);
      if (fileM) addEntry(fileM[1], alt, src);
      addEntry(alt, alt, src);
    }
  }
  return map;
}
"""

EXTRACT_SBC_DETAIL_JS = r"""
() => {
  const main = document.querySelector('main') || document.body;
  const textLines = (el) => (el ? (el.innerText || '').split('\n').map(s => s.trim()).filter(Boolean) : []);
  const h1 = main.querySelector('h1');
  const cleanTitle = (s) => (s || '').replace(/\s*[-–—]\s*(?:《)?EA\s*SPORTS\s*FC\s*\d+(?:》.*)?$/i, '').replace(/\s*-\s*FUT\.GG$/i, '').trim();
  const name = cleanTitle(h1 ? h1.innerText : '');

  // 官方 SBC 图标或球员卡面（排除导航 logo、国旗、小图标）
  let iconUrl = '';
  const heroImgs = Array.from(main.querySelectorAll('img')).filter((img) => {
    if (img.closest('header, nav, footer')) return false;
    const src = img.currentSrc || img.src || '';
    const r = img.getBoundingClientRect();
    return src && r.width >= 38 && r.height >= 38 && !/logo|avatar|banner|ad|flag|nation|league|club/i.test(src);
  });
  if (heroImgs.length > 0) {
    // 优先选包含 player / sbc / pack 的高清主图
    const preferred = heroImgs.find(img => /player|sbc|pack|card|item/i.test(img.currentSrc || img.src || '')) || heroImgs[0];
    iconUrl = preferred.currentSrc || preferred.src || '';
  }

  let description = '';
  if (h1 && h1.parentElement) {
    const ps = Array.from(h1.parentElement.querySelectorAll('p'));
    for (const p of ps) {
      const t = (p.innerText || '').trim();
      if (t.length >= 4 && t !== name) {
        description = t;
        break;
      }
    }
  }

  const allText = main.innerText || '';
  const lines = textLines(main);

  // 解析 FUT.GG 顶部紧凑元数据行：例如 "挑战1到期8天后可重复-刷新间隔-" 或分行显示
  let expiry = '';
  let repeatable = '';
  let refresh = '';

  const compactLine = lines.find(l => /到期/.test(l) && /可重复/.test(l)) || allText;
  const expCompact = compactLine.match(/到期\s*([0-9]+\s*(?:天|小时|分钟)(?:后)?|[^\s可刷]{2,14})/);
  if (expCompact && expCompact[1] !== '-') {
    expiry = expCompact[1].endsWith('到期') ? expCompact[1] : `${expCompact[1]}到期`;
  }
  const repCompact = compactLine.match(/可重复\s*([^-\s刷]{1,14})/);
  if (repCompact && repCompact[1] && repCompact[1] !== '-') {
    repeatable = `可重复 ${repCompact[1]}`;
  }
  const refCompact = compactLine.match(/刷新间隔\s*([^-\s]{2,16})/);
  if (refCompact && refCompact[1] && refCompact[1] !== '-') {
    refresh = `刷新：${refCompact[1]}`;
  }

  // 分行兜底
  for (let i = 0; i < Math.min(lines.length, 60); i++) {
    const line = lines[i];
    const next = lines[i + 1] || '';
    if (!expiry && /^到期$/i.test(line) && next && next !== '-') expiry = `${next}到期`;
    if (!expiry && /(?:^\d+\s*(?:天|小时)后到期|剩余\s*\d+)/i.test(line) && line.length <= 24) expiry = line;
    if (!repeatable && /^可重复$/i.test(line) && next && next !== '-' && !/不可/.test(next)) repeatable = `可重复 ${next}`;
    if (!refresh && /^刷新间隔$/i.test(line) && next && next !== '-') refresh = `刷新：${next}`;
  }

  // DOM 级解析 Streamlined SBC 球员积分（因 FUT.GG 用 <img alt="FC 金币"> 展示金币，innerText 不含 "FC 金币"）
  const extractPointsFromEl = (rootEl) => {
    if (!rootEl) return [];
    const ptsList = [];
    const addPts = (numStr) => {
      const n = parseInt((numStr || '').replace(/,/g, ''), 10);
      if (n >= 500 && n <= 5000000) {
        const label = `${n.toLocaleString('en-US')} 球员积分`;
        if (!ptsList.includes(label)) ptsList.push(label);
      }
    };

    // 方式 1：直接匹配带积分/分数提示属性的图标或元素
    const ptNodes = Array.from(rootEl.querySelectorAll('img[alt*="积分"], img[alt*="分数"], img[alt*="Point" i], img[src*="point" i], [title*="积分"], [title*="分数"], [title*="Point" i], [aria-label*="积分"], [aria-label*="Point" i]'));
    for (const node of ptNodes) {
      if (node.closest('table')) continue;
      const box = node.parentElement;
      const t = (box?.innerText || '').trim();
      const m = t.match(/([\d,]{3,9})/);
      if (m) addPts(m[1]);
    }

    // 方式 2：定位金币图标（img[alt*="金币" / "Coin"]），同栏紧邻的第二个千分位大数即为球员积分
    if (ptsList.length === 0) {
      const coinImgs = Array.from(rootEl.querySelectorAll('img[alt*="金币"], img[alt*="Coin" i], img[src*="coin" i]'));
      for (const cimg of coinImgs) {
        if (cimg.closest('table')) continue;
        let cur = cimg.parentElement;
        for (let depth = 0; depth < 4 && cur && cur !== rootEl.parentElement; depth++) {
          const rowTxt = (cur.innerText || '').replace(/\s+/g, ' ').trim();
          if (rowTxt.length > 160) break;
          const nums = (rowTxt.match(/\b\d{1,3}(?:,\d{3})+\b/g) || []);
          if (nums.length >= 2) {
            const coinBoxNums = ((cimg.parentElement?.innerText || '').match(/\b\d{1,3}(?:,\d{3})+\b/g) || []);
            const coinVal = coinBoxNums[0] || nums[0];
            const other = nums.find(x => x !== coinVal) || nums[1];
            if (other) {
              addPts(other);
              break;
            }
          }
          cur = cur.parentElement;
        }
        if (ptsList.length > 0) break;
      }
    }

    // 方式 3：纯文本兜底（兼容含文字标签的页面）
    if (ptsList.length === 0) {
      const txt = rootEl.innerText || '';
      const m1 = txt.match(/FC\s*金币[\s\u00a0]+([\d,]{3,9})\b/);
      if (m1) addPts(m1[1]);
      const m2 = txt.match(/([\d,]{3,9})\s*(?:球员积分|物品分数|Player\s*Points|Item\s*Points)/i);
      if (m2) addPts(m2[1]);
    }
    return ptsList;
  };

  const extractRewardFromImg = (img) => {
    let rwName = (img.alt || '').trim();
    const src = img.currentSrc || img.src || '';
    if (!rwName || /^(卡包|Pack|奖励|物品)$/i.test(rwName)) {
      let box = img.parentElement;
      for (let d = 0; d < 3 && box; d++) {
        const boxLines = (box.innerText || '').split('\n').map(s => s.trim()).filter(Boolean);
        const realName = boxLines.find(
          l => !/^(卡包|Pack|奖励|物品|不可交易|标记为已完成|求解|查看.*|符合条件的球员|完成此挑战.*)$/i.test(l)
            && !/^评分[:：]/.test(l)
            && l.length >= 2 && l.length <= 42
        );
        if (realName) {
          rwName = realName.replace(/\s*不可交易\s*/g, '').trim();
          break;
        }
        box = box.parentElement;
      }
    }
    if (!rwName) return null;
    const isPlayer = /player|headshot|face/i.test(src) && !/(组合包|卡包|挑选|升级|Pack|Pick)/i.test(rwName);
    return {
      name: rwName,
      icon_url: src,
      kind: /(进化|Evo)/i.test(rwName) ? 'evo' : (isPlayer ? 'player' : 'pack')
    };
  };

  const isSimilarRewardName = (a, b) => {
    const na = a.toLowerCase().replace(/[\s·•\-_:：()（）]/g, '');
    const nb = b.toLowerCase().replace(/[\s·•\-_:：()（）]/g, '');
    if (na === nb) return true;
    const numsA = (na.match(/\d+/g) || []).join(',');
    const numsB = (nb.match(/\d+/g) || []).join(',');
    if (numsA !== numsB) return false;
    const setA = new Set(na.split(''));
    const setB = new Set(nb.split(''));
    let inter = 0;
    for (const ch of setA) if (setB.has(ch)) inter++;
    const union = new Set([...setA, ...setB]).size || 1;
    return (inter / union) >= 0.85;
  };

  const reqs = [];
  const subSbcs = [];
  const groupRewards = [];

  const cleanReq = (s) => s.replace(/\s+/g, ' ').trim();
  const isPriceNoise = (s) => /(预估|最便宜|最省事|路线|求解器|评分组合|Est\.|Cheapest|FC\s*金币)/i.test(s);
  const isValidReqLi = (li) => {
    if (li.closest('header, nav, footer, table, [role="menu"], [class*="lang"], [class*="dropdown"], [class*="modal"]')) return false;
    if (li.querySelector('a[href]')) return false;
    const t = cleanReq(li.innerText || '');
    if (!t || t.length > 64 || isPriceNoise(t)) return false;
    if (/^(English|Français|Deutsch|Italiano|Español|Nederlands|Português|Polski|Русский|Türkçe|日本語|한국어|简体中文|繁體中文)/i.test(t)) return false;
    return /(积分|评分|球员|默契|稀有|金卡|银卡|铜卡|国籍|联赛|俱乐部|最低|最少|最多|精确|阵容|球队|TOTW|Min|Max|Rating|Chemistry|Players?|Points)/i.test(t);
  };

  // 查找子挑战卡片（排除求解器表格、语言切换器与导航）
  const challengeCards = Array.from(main.querySelectorAll('section, article, div')).filter((el) => {
    if (el.closest('header, nav, footer, table, [role="menu"], [class*="lang"], [class*="dropdown"]')) return false;
    const txt = el.innerText || '';
    if (/Streamlined SBC 求解器|最便宜.*最省事|Español \(España\)/.test(txt)) return false;
    const validLis = Array.from(el.querySelectorAll('li')).filter(isValidReqLi);
    return validLis.length >= 1 && txt.length < 1200;
  });
  const leafCards = challengeCards.filter((el) => !challengeCards.some((o) => o !== el && el.contains(o)));
  const subScopes = [];

  if (leafCards.length > 1) {
    for (let idx = 0; idx < leafCards.length; idx++) {
      const card = leafCards[idx];
      // 向上查找独占父容器（不包含其他子挑战，且包含该子挑战的标题、积分和右侧卡包奖励）
      let scope = card;
      let cur = card.parentElement;
      for (let d = 0; d < 4 && cur && cur !== main; d++) {
        const containsOther = leafCards.some((o, oi) => oi !== idx && cur.contains(o));
        if (containsOther || (cur.innerText || '').length > 1800) break;
        scope = cur;
        cur = cur.parentElement;
      }
      subScopes.push(scope);

      const heading = scope.querySelector('h2, h3, h4') || card.querySelector('h2, h3, h4');
      let subName = cleanTitle(heading ? heading.innerText : '');
      if (!subName) {
        const scopeLines = (scope.innerText || '').split('\n').map(s => s.trim()).filter(Boolean);
        subName = scopeLines.find(l => l.length >= 2 && l.length <= 28 && !/^[\d,]+$/.test(l) && !/^(符合条件的球员|完成此挑战|评分|求解|卡包)/.test(l)) || '';
      }
      const subPts = extractPointsFromEl(scope);
      const subReqs = [...subPts];
      Array.from(card.querySelectorAll('li')).filter(isValidReqLi).forEach((li) => {
        const t = cleanReq(li.innerText || '');
        if (t && !subReqs.includes(t)) {
          subReqs.push(t);
        }
      });

      const subRewards = [];
      const subRwImgs = Array.from(scope.querySelectorAll('img')).filter((img) => {
        const src = img.currentSrc || img.src || '';
        const alt = (img.alt || '').trim();
        if (/coin|金币|logo|flag|club|league|nation/i.test(src + ' ' + alt)) return false;
        return /pack|reward|player|token|evo/i.test(src) || /(包|组合包|卡包|球员|进化|挑选)/i.test(alt);
      });
      for (const rImg of subRwImgs) {
        const rw = extractRewardFromImg(rImg);
        if (rw && !subRewards.some(x => isSimilarRewardName(x.name, rw.name))) {
          subRewards.push(rw);
        }
      }

      if (subReqs.length > 0) {
        subSbcs.push({
          name: subName || `挑战 ${subSbcs.length + 1}`,
          requirements: subReqs,
          rewards: subRewards
        });
      }
    }
  } else {
    let singleScope = leafCards.length === 1 ? leafCards[0] : main;
    if (leafCards.length === 1) {
      let cur = leafCards[0].parentElement;
      for (let d = 0; d < 3 && cur && cur !== main; d++) {
        if ((cur.innerText || '').length > 2200) break;
        singleScope = cur;
        cur = cur.parentElement;
      }
    }
    const pagePts = extractPointsFromEl(singleScope);
    if (pagePts.length === 0) {
      extractPointsFromEl(main).forEach(pt => pagePts.push(pt));
    }
    for (const pt of pagePts) {
      if (!reqs.includes(pt)) reqs.push(pt);
    }
    const targetBox = leafCards.length === 1 ? leafCards[0] : main;
    Array.from(targetBox.querySelectorAll('li')).filter(isValidReqLi).forEach((li) => {
      const t = cleanReq(li.innerText || '');
      if (t && !reqs.includes(t)) reqs.push(t);
    });
  }

  // 任务组奖励 / 最终奖励：严格排除子挑战容器内的奖励图 & 排除 SBC 顶部主图标本身，并去除近义重复
  const heroPrimaryImg = heroImgs.length > 0 ? (heroImgs.find(img => /player|sbc|pack|card|item/i.test(img.currentSrc || img.src || '')) || heroImgs[0]) : null;
  const rewardEls = Array.from(main.querySelectorAll('img')).filter((img) => {
    if (img === heroPrimaryImg) return false;
    if (img.closest('header, nav, footer, table')) return false;
    if (subScopes.some(sc => sc.contains(img))) return false;
    const src = img.currentSrc || img.src || '';
    const alt = (img.alt || '').trim();
    if (/coin|金币|logo|flag|club|league|nation/i.test(src + ' ' + alt)) return false;
    return alt && alt.length <= 48 && (/pack|reward|player|token|evo/i.test(src) || /(包|组合包|卡包|球员|进化|挑选)/i.test(alt));
  });
  for (const img of rewardEls.slice(0, 6)) {
    const rw = extractRewardFromImg(img);
    if (!rw) continue;
    if (/^(卡包|Pack|奖励|物品)$/i.test(rw.name) && groupRewards.length > 0) continue;
    if (groupRewards.some(x => isSimilarRewardName(x.name, rw.name))) continue;
    groupRewards.push(rw);
  }

  return {
    name,
    description,
    icon_url: iconUrl,
    expiry,
    repeatable,
    refresh,
    rewards: groupRewards,
    requirements: reqs,
    sub_sbcs: subSbcs
  };
}
"""

EXTRACT_OBJ_DETAIL_JS = r"""
() => {
  const main = document.querySelector('main') || document.body;
  const h1 = main.querySelector('h1');
  const cleanTitle = (s) => (s || '').replace(/\s*[-–—]\s*(?:《)?EA\s*SPORTS\s*FC\s*\d+(?:》.*)?$/i, '').replace(/\s*-\s*FUT\.GG$/i, '').trim();
  const name = cleanTitle(h1 ? h1.innerText : '');

  let iconUrl = '';
  const heroImgs = Array.from(main.querySelectorAll('img')).filter((img) => {
    if (img.closest('header, nav, footer, table')) return false;
    const src = img.currentSrc || img.src || '';
    const r = img.getBoundingClientRect();
    if (!src || r.width < 32 || r.height < 32) return false;
    const ratio = r.width / Math.max(1, r.height);
    if (ratio > 2.2 || ratio < 0.35) return false;
    return !/logo|avatar|banner|ad|flag|nation|league|club/i.test(src);
  });
  if (heroImgs.length > 0) {
    const h1Top = h1 ? h1.getBoundingClientRect().top : 0;
    heroImgs.sort((a, b) => {
      const da = Math.abs(a.getBoundingClientRect().top - h1Top);
      const db = Math.abs(b.getBoundingClientRect().top - h1Top);
      return da - db;
    });
    iconUrl = heroImgs[0].currentSrc || heroImgs[0].src || '';
  }

  let description = '';
  if (h1 && h1.parentElement) {
    const ps = Array.from(h1.parentElement.querySelectorAll('p'));
    for (const p of ps) {
      const t = (p.innerText || '').trim();
      if (t.length >= 6 && t !== name) {
        description = t;
        break;
      }
    }
  }

  const lines = (main.innerText || '').split('\n').map(s => s.trim()).filter(Boolean);
  let expiry = '';
  for (const line of lines.slice(0, 60)) {
    if (/(?:^\d+\s*(?:天|小时)后到期|剩余\s*\d+|Expires|Ends in)/i.test(line) && line.length <= 36) {
      expiry = line;
      break;
    }
  }

  const classifyReward = (txt, src) => {
    const s = ((txt || '') + ' ' + (src || '')).toLowerCase();
    if (/进化|evo|badge|位置卓越|队徽/.test(s)) return 'evo';
    if (/\bsp\b|\bxp\b|赛季积分/.test(s)) return 'sp';
    if (/代币|token/.test(s)) return 'token';
    if (/组合包|卡包|pack/.test(s)) return 'pack';
    if (/player|球员/.test(s)) return 'player';
    return 'pack';
  };

  const isRewardTextLine = (t) => {
    if (!t || t.length < 2 || t.length > 52) return false;
    if (/^(新|奖励|物品|卡包|代币|进化解锁|赛季积分|不可交易|查看|标记|完成|项目标|\d+\/\d+)$/.test(t)) return false;
    if (/到期|刷新|所有奖励都不可交易/.test(t)) return false;
    return /(组合包|卡包|代币|赛季积分|\bSP\b|\bXP\b|进化|挑选|球衣|队徽|Badge|Fireworks|Trophy|Pack|Token|Award)/i.test(t);
  };

  // 提取任务组奖励（位于顶部描述与 "到期" 之间的奖励卡/图标/文本）
  const groupRewards = [];
  const seenGroup = new Set();
  const pushGroupReward = (rname, rsrc, rkind) => {
    const clean = (rname || '').replace(/^(?:进化解锁|卡包|代币|赛季积分|物品)\s*/i, '').trim();
    if (!clean || clean === name || seenGroup.has(clean.toLowerCase())) return;
    seenGroup.add(clean.toLowerCase());
    groupRewards.push({
      name: clean,
      icon_url: rsrc || '',
      kind: rkind || classifyReward(clean, rsrc)
    });
  };

  // 定位顶部主任务卡片中 "描述" 到 "到期" 之间的行
  const descIdx = description ? lines.findIndex(l => l === description) : -1;
  const expIdx = expiry ? lines.findIndex(l => l === expiry) : -1;
  if (descIdx >= 0 && expIdx > descIdx && expIdx - descIdx <= 14) {
    const topSlice = lines.slice(descIdx + 1, expIdx);
    const imgByAlt = {};
    Array.from(main.querySelectorAll('img')).forEach((img) => {
      const a = (img.alt || '').trim().toLowerCase();
      if (a) imgByAlt[a] = img.currentSrc || img.src || '';
    });
    for (const t of topSlice) {
      if (t === name || t === description || /^新$/.test(t)) continue;
      if (t.length >= 2 && t.length <= 48) {
        const src = imgByAlt[t.toLowerCase()] || '';
        pushGroupReward(t, src, classifyReward(t, src));
      }
    }
  }

  // 提取子任务行（兼容图标奖励 + 纯文本代币/组合包/SP 奖励）
  const subObjectives = [];
  const rows = Array.from(main.querySelectorAll('li, article, tr, div')).filter((el) => {
    if (el.closest('header, nav, footer')) return false;
    const h = el.querySelector('h2, h3, h4, strong');
    const p = el.querySelector('p');
    return h && p && el.innerText.length >= 12 && el.innerText.length <= 520;
  });
  const leafRows = rows.filter((el) => !rows.some((o) => o !== el && el.contains(o)));

  for (const row of leafRows) {
    const h = row.querySelector('h2, h3, h4, strong');
    const p = row.querySelector('p');
    const sname = h ? h.innerText.trim() : '';
    const sdesc = p ? p.innerText.trim() : '';
    if (!sname || sname === name) continue;

    const rwList = [];
    const seenSubRw = new Set();
    const addSubRw = (rname, rsrc, rkind) => {
      const clean = (rname || '').trim();
      if (!clean || clean === sname || clean === sdesc) return;
      const key = clean.toLowerCase();
      if (seenSubRw.has(key)) return;
      seenSubRw.add(key);
      rwList.push({ name: clean, icon_url: rsrc || '', kind: rkind || classifyReward(clean, rsrc) });
    };

    const rowImgs = Array.from(row.querySelectorAll('img'));
    const rowLines = (row.innerText || '').split('\n').map(s => s.trim()).filter(Boolean);

    // 优先收集行内中文化文本奖励（如 "冬季外卡普通队徽"、"25 PL Barclaysmen 代币"），并关联对应图标，避免英文 alt 与中文文本重复显示
    for (const rl of rowLines) {
      if (rl === sname || rl === sdesc) continue;
      if (isRewardTextLine(rl)) {
        const kind = classifyReward(rl, '');
        const matchedImg = rowImgs.find(img => {
          const a = (img.alt || '').trim();
          return a && (a.toLowerCase() === rl.toLowerCase() || (kind === 'evo' && /badge|evo|队徽/i.test(a)));
        }) || rowImgs.find(img => !(img.alt || '').trim());
        const src = matchedImg ? (matchedImg.currentSrc || matchedImg.src || '') : '';
        addSubRw(rl, src, kind);
      }
    }

    // 再补齐行内未在文本中出现的官方奖励图（如球员头像、Trophy 等）
    rowImgs.forEach((img) => {
      const alt = (img.alt || '').trim();
      const src = img.currentSrc || img.src || '';
      if (!alt || /^(物品|卡包|奖励|代币|进化解锁)$/.test(alt)) return;
      const kind = classifyReward(alt, src);
      // 若同行已有中文进化奖励，跳过重复的英文 Badge alt
      if (kind === 'evo' && !/[\u4e00-\u9fff]/.test(alt) && rwList.some(r => r.kind === 'evo' && /[\u4e00-\u9fff]/.test(r.name))) {
        return;
      }
      addSubRw(alt, src, kind);
    });

    subObjectives.push({
      name: sname,
      description: sdesc,
      rewards: rwList
    });
  }

  return {
    name,
    description,
    icon_url: iconUrl,
    expiry,
    group_rewards: groupRewards,
    sub_objectives: subObjectives
  };
}
"""

EXTRACT_EVO_DETAIL_JS = r"""
() => {
  const main = document.querySelector('main') || document.body;
  const h1 = main.querySelector('h1');
  const cleanTitle = (s) => (s || '').replace(/\s*[-–—]\s*(?:《)?EA\s*SPORTS\s*FC\s*\d+(?:》.*)?$/i, '').replace(/\s*-\s*FUT\.GG$/i, '').trim();
  const name = cleanTitle(h1 ? h1.innerText : '');

  let description = '';
  if (h1 && h1.parentElement) {
    const ps = Array.from(h1.parentElement.querySelectorAll('p'));
    for (const p of ps) {
      const t = (p.innerText || '').trim();
      if (t.length >= 6 && t !== name) {
        description = t;
        break;
      }
    }
  }

  const fullText = main.innerText || '';
  const lines = fullText.split('\n').map(s => s.trim()).filter(Boolean);

  // 费用（严格同行匹配，修复 "40,000 FC 金币" 误匹配为点券的 bug）
  let coins = 0;
  let points = 0;
  for (let i = 0; i < lines.length; i++) {
    const l = lines[i];
    const next = lines[i + 1] || '';
    if (!coins) {
      const cm = l.match(/([\d,]+)[ \t]*(?:FC[ \t]*)?(?:金币|Coins)\b/i);
      if (cm) coins = parseInt(cm[1].replace(/,/g, ''), 10) || 0;
      else if (/^金币费用$/i.test(l) && /^[\d,]+$/.test(next)) coins = parseInt(next.replace(/,/g, ''), 10) || 0;
    }
    if (!points) {
      const pm = l.match(/([\d,]+)[ \t]*(?:FC[ \t]*Points?|Points|FP|点券)\b/i);
      if (pm) points = parseInt(pm[1].replace(/,/g, ''), 10) || 0;
      else if (/^FC\s*Points\s*费用$/i.test(l) && /^[\d,]+$/.test(next)) points = parseInt(next.replace(/,/g, ''), 10) || 0;
    }
  }

  // 可重复次数
  let repeatableCount = 1;
  const repM = fullText.match(/(?:可重复|Repeatable)[ \t]*[×x:]?[ \t]*(\d+)/i);
  if (repM) repeatableCount = parseInt(repM[1], 10) || 1;

  // 有效期（全页扫描，兼容 "详情 -> 提交截止 -> 10天后 -> 到期 -> 17天后"）
  let unlockExpiry = '';
  let completeExpiry = '';
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    const nextLine = lines[i + 1] || '';
    if (!unlockExpiry && /^(提交截止|解锁截止|解锁|领取|Unlock)$/i.test(line) && nextLine && /(天|小时|分钟|202\d|\d{1,2}\/\d{1,2})/.test(nextLine)) {
      unlockExpiry = nextLine;
    } else if (!unlockExpiry && /(提交截止|解锁截止)[：:]\s*(.+)/.test(line)) {
      unlockExpiry = line.replace(/^(提交截止|解锁截止)[：:]\s*/, '').trim();
    } else if (!completeExpiry && /^(到期|过期|Expires)$/i.test(line) && nextLine && /(天|小时|分钟|202\d|\d{1,2}\/\d{1,2})/.test(nextLine)) {
      completeExpiry = nextLine;
    } else if (!completeExpiry && /^(到期|过期)[：:]\s*(.+)/.test(line)) {
      completeExpiry = line.replace(/^(到期|过期)[：:]\s*/, '').trim();
    }
  }

  // 球员要求（严格只取最内层 2-child 叶子节点，彻底消除外层合并重复行）
  const requirements = [];
  const reqSection = Array.from(main.querySelectorAll('section, div')).find((el) => {
    const h = el.querySelector('h2, h3, h4');
    return h && /(球员要求|Eligibility|Requirements)/i.test(h.innerText || '') && el.innerText.length < 1500;
  });
  if (reqSection) {
    const candidateRows = Array.from(reqSection.querySelectorAll('li, tr, div')).filter((el) => {
      if (el.children.length !== 2) return false;
      const k = (el.children[0].innerText || '').trim();
      const v = (el.children[1].innerText || '').trim();
      return k && v && !k.includes('\n') && !v.includes('\n') && k.length <= 20 && v.length <= 24;
    });
    const leafRows = candidateRows.filter((el) => !candidateRows.some((o) => o !== el && el.contains(o)));
    const seenReq = new Set();
    for (const it of leafRows) {
      const k = (it.children[0].innerText || '').trim();
      const v = (it.children[1].innerText || '').trim();
      if (k && v && !seenReq.has(k + '|' + v)) {
        seenReq.add(k + '|' + v);
        requirements.push({ label: k, value: v });
      }
    }
  }

  // 升级项目（严格锁定 "进化升级" / "总升级" 区块，绝不回退到整页 main 以免把导航栏当成升级项）
  const upgrades = [];
  const upgSection = Array.from(main.querySelectorAll('section, div')).find((el) => {
    if (el.closest('header, nav, footer')) return false;
    const h = el.querySelector('h2, h3, h4');
    return h && /^(进化升级|总升级|Total Upgrades|Upgrades)$/i.test((h.innerText || '').trim()) && el.innerText.length < 3000;
  }) || Array.from(main.querySelectorAll('section, div')).find((el) => {
    if (el.closest('header, nav, footer')) return false;
    const h = el.querySelector('h2, h3, h4');
    return h && /^(进化升级|总升级|升级|Upgrades)$/i.test((h.innerText || '').trim()) && el.innerText.length < 3000;
  }) || null;

  const seenUpg = new Set();

  const serializeSvg = (svgEl) => {
    if (!svgEl) return '';
    try {
      const clone = svgEl.cloneNode(true);
      clone.setAttribute('width', '19');
      clone.setAttribute('height', '19');
      clone.removeAttribute('class');
      return clone.outerHTML;
    } catch (e) {
      return '';
    }
  };

  // 无球员要求的外观进化显示 "无要求"
  if (requirements.length === 0 && /无要求|No Requirements/i.test(fullText)) {
    requirements.push({ label: '条件', value: '无要求' });
  }

  // 1. 比赛风格图标项（仅在 upgSection 内扫描，绝不碰导航栏；通过计算色值精准识别金标 PlayStyle+）
  const isGoldRgb = (rgbStr) => {
    const m = (rgbStr || '').match(/rgb\((\d+),\s*(\d+),\s*(\d+)/i);
    if (!m) return false;
    const r = parseInt(m[1], 10), g = parseInt(m[2], 10), b = parseInt(m[3], 10);
    return r >= 180 && g >= 130 && b <= 120;
  };

  if (upgSection) {
    const psCandidates = Array.from(upgSection.querySelectorAll('a[href*="/playstyles/"], [title], [aria-label], img'));
    for (const node of psCandidates) {
      if (node.closest('header, nav, footer')) continue;
      const isImg = node.tagName === 'IMG';
      const img = isImg ? node : node.querySelector('img');
      const svgs = isImg ? [] : Array.from(node.querySelectorAll('svg'));
      const svg = svgs[0] || null;
      if (!img && !svg) continue;

      const src = img ? (img.currentSrc || img.src || '') : '';
      if (src && /logo|avatar|flag|club|league|nation|player|card/i.test(src)) continue;

      const container = node.closest('a, button, li, div, span') || node.parentElement;
      const linkHref = (node.closest('a')?.getAttribute('href') || '');
      const attrLabel = (
        (img?.alt || '') ||
        (node.getAttribute('title') || '') ||
        (node.getAttribute('aria-label') || '') ||
        (container?.getAttribute('title') || '') ||
        (container?.getAttribute('aria-label') || '') ||
        (container?.getAttribute('data-tooltip') || '') ||
        (container?.getAttribute('data-tippy-content') || '')
      ).trim();

      if (/复制|分享|收藏|关闭|返回|提示|帮助|上限|Max|打开菜单|语言|选择平台|探索|精选|主导航|面包屑|广告|Google Play|App Store/i.test(attrLabel)) continue;

      const rawTxt = (container?.innerText || '').replace(/\s+/g, ' ').trim();
      const hrefSlugM = linkHref.match(/\/playstyles\/([^/?#]+)/i);
      const fileStemM = src.match(/\/([^/?#.]+)\.(?:png|webp|svg)/i);
      const fallbackKey = (hrefSlugM ? hrefSlugM[1] : (fileStemM ? fileStemM[1] : '')).trim();

      if (!hrefSlugM && !/playstyle|trait/i.test(src) && !attrLabel) continue;

      // 若同一图标包含多层 SVG（菱形底 + 内部图标），优先保留最丰富的 SVG
      const bestSvg = svgs.length > 1 ? svgs.reduce((a, b) => (b.outerHTML.length > a.outerHTML.length ? b : a), svgs[0]) : svg;
      const svgHtml = serializeSvg(bestSvg);

      let goldDetected = false;
      if (svg) {
        const st = window.getComputedStyle(svg);
        if (isGoldRgb(st.color) || isGoldRgb(st.fill)) goldDetected = true;
        const firstPath = svg.querySelector('path, polygon, rect');
        if (firstPath) {
          const pst = window.getComputedStyle(firstPath);
          if (isGoldRgb(pst.fill) || isGoldRgb(pst.stroke)) goldDetected = true;
        }
      }

      const clsAndStyle = (
        (node.className?.toString?.() || '') + ' ' +
        (container?.className?.toString?.() || '') + ' ' +
        svgHtml + ' ' + src + ' ' + attrLabel + ' ' + linkHref + ' ' + rawTxt
      );
      const isPlus = goldDetected || /plus|\+|gold|yellow|amber|#eab308|#facc15|#f59e0b|#ffd|#d9b/i.test(clsAndStyle);
      const capM = rawTxt.match(/(?:上限|Max\.?)?\s*(\d+)\s*$/i);
      const textLabel = rawTxt.replace(/(?:上限|Max\.?)?\s*\d+\s*$/gi, '').trim();
      const label = attrLabel || textLabel || fallbackKey;
      const key = `ps|${label}`;

      if (label && !seenUpg.has(key)) {
        seenUpg.add(key);
        upgrades.push({
          kind: isPlus ? 'ps_plus' : 'ps_base',
          label,
          raw_key: fallbackKey,
          delta: '',
          cap: capM ? capM[1] : '',
          icon_url: src,
          icon_svg: svgHtml
        });
      }
    }
  }

  // 2. 属性/总评/花式/逆足增量项（兼容 FUT.GG 实际格式：OVR+2 88 / 沉着+3 86 / SM+1 4）
  if (upgSection) Array.from(upgSection.querySelectorAll('li, div, span')).forEach((el) => {
    if (el.children.length > 5) return;
    const t = (el.innerText || '').replace(/\s+/g, ' ').trim();
    if (!t || t.length > 48 || !/\+\d+/.test(t)) return;
    const m = t.match(/^([\u4e00-\u9fffA-Za-z][\u4e00-\u9fffA-Za-z0-9\s]{0,18}?)\s*(\+\d+★?)(?:\s*(?:上限|Max\.?|≤)?\s*(\d+★?))?$/i);
    if (!m) return;
    const label = m[1].trim();
    const delta = m[2].trim();
    const cap = (m[3] || '').trim();
    if (!label || label.length > 18 || /^\d+$/.test(label)) return;
    const key = `stat|${label}|${delta}|${cap}`;
    if (!seenUpg.has(key)) {
      seenUpg.add(key);
      const isPrimary = /^(总评|OVR|花式|逆足|PAC|SHO|PAS|DRI|DEF|PHY|SM|WF)$/i.test(label);
      upgrades.push({
        kind: isPrimary ? 'primary' : 'stat',
        label,
        delta,
        cap,
        icon_url: ''
      });
    }
  });

  // 3. 兜底提取纯文本行中的增量（以及外观队徽/稀有度升级）
  if (upgrades.length === 0 && upgSection) {
    const upgLines = (upgSection.innerText || '').split('\n').map(s => s.trim()).filter(Boolean);
    for (const line of upgLines) {
      const m = line.match(/^([\u4e00-\u9fffA-Za-z][\u4e00-\u9fffA-Za-z0-9\s]{0,18}?)\s*(\+\d+★?)(?:\s*(?:上限|Max\.?|≤)?\s*(\d+★?))?$/i);
      if (!m) continue;
      const label = m[1].trim();
      const delta = m[2].trim();
      const cap = (m[3] || '').trim();
      const key = `stat|${label}|${delta}|${cap}`;
      if (!seenUpg.has(key)) {
        seenUpg.add(key);
        const isPrimary = /^(总评|OVR|花式|逆足|PAC|SHO|PAS|DRI|DEF|PHY|SM|WF)$/i.test(label);
        upgrades.push({ kind: isPrimary ? 'primary' : 'stat', label, delta, cap, icon_url: '' });
      }
    }
  }

  // 3b. 新增位置升级（兼容 FUT.GG 格式："ST 5" / "CAM 4" / "新增位置 ST"）
  if (upgSection) {
    const posNodes = Array.from(upgSection.querySelectorAll('li, div, span'));
    for (const el of posNodes) {
      if (el.children.length > 4) continue;
      const t = (el.innerText || '').replace(/\s+/g, ' ').trim();
      if (!t || t.length > 24) continue;
      const pm = t.match(/^(?:新增位置|位置)?\s*(GK|CB|LB|RB|LWB|RWB|CDM|CM|CAM|LM|RM|LW|RW|CF|ST)(?:\s*(?:上限|Max\.?|≤)?\s*(\d+))?$/);
      if (!pm) continue;
      const posCode = pm[1];
      const posCap = (pm[2] || '').trim();
      const key = `pos|${posCode}`;
      if (!seenUpg.has(key)) {
        seenUpg.add(key);
        upgrades.push({ kind: 'primary', label: `新增位置 ${posCode}`, delta: '', cap: posCap, icon_url: '' });
      }
    }
  }

  // 4. 球员角色升级（如 影锋++ / 边锋+ / 组织核心++ / 角色++），确保不误杀带角色变化的进化
  if (upgSection) {
    const roleNodes = Array.from(upgSection.querySelectorAll('li, div, span, a'));
    for (const el of roleNodes) {
      if (el.children.length > 4) continue;
      const t = (el.innerText || '').replace(/\s+/g, ' ').trim();
      if (!t || t.length > 36) continue;
      const rm = t.match(/^([\u4e00-\u9fffA-Za-z][\u4e00-\u9fffA-Za-z\s/]{1,22}?)\s*(\+{1,2})$/);
      if (!rm) continue;
      const rLabel = rm[1].trim();
      const rDelta = rm[2];
      if (/^(?:比赛风格|PlayStyle|属性|总评|OVR|SM|WF|技能|逆足|花式)$/i.test(rLabel)) continue;
      const key = `role|${rLabel}|${rDelta}`;
      if (!seenUpg.has(key)) {
        seenUpg.add(key);
        upgrades.push({ kind: 'role', label: rLabel, delta: rDelta, cap: '', icon_url: '' });
      }
    }
  }

  // 判定是否为纯卡面稀有度/外观进化（无任何数值、比赛风格、球员角色变化，且页面本身已中文化或属于外观/队徽/烟花/稀有度类别）
  const hasCjkNameOrDesc = /[\u4e00-\u9fff]/.test(name + ' ' + description);
  const cosmeticHint = /(外观|稀有度|队徽|烟花|背景|装饰|球衣|庆祝|卡面|Badge|Cosmetic|Rarity|Fireworks|Background|Celebration|Shell|卓越)/i.test(
    name + ' ' + description + ' ' + (upgSection ? upgSection.innerText : '')
  );
  const isCosmeticOnly = upgrades.length === 0 && (cosmeticHint || hasCjkNameOrDesc);

  return {
    name,
    description,
    coins,
    points,
    repeatable_count: repeatableCount,
    unlock_expiry: unlockExpiry,
    complete_expiry: completeExpiry,
    requirements,
    upgrades,
    is_cosmetic_only: isCosmeticOnly
  };
}
"""


def fetch_image_as_data_uri(page: Page, url: str, cache: dict[str, str]) -> str:
    if not url or url.startswith("data:"):
        return url
    if url in cache:
        return cache[url]
    try:
        data_uri = page.evaluate(
            """async (imgUrl) => {
              try {
                const resp = await fetch(imgUrl, { credentials: 'omit' });
                if (!resp.ok) return '';
                const blob = await resp.blob();
                return await new Promise((resolve) => {
                  const reader = new FileReader();
                  reader.onloadend = () => resolve(reader.result || '');
                  reader.onerror = () => resolve('');
                  reader.readAsDataURL(blob);
                });
              } catch (e) {
                return '';
              }
            }""",
            url,
        )
        if isinstance(data_uri, str) and data_uri.startswith("data:image/"):
            cache[url] = data_uri
            return data_uri
    except Exception:
        pass
    return ""


def capture_player_card_data_uri(page: Page) -> str:
    """在 FUT.GG 详情页（球员 SBC 或含球员奖励的目标）直接截取完整渲染的合成球员卡 DOM，输出透明底高清 PNG。"""
    try:
        found = page.evaluate(
            r"""async () => {
              document.querySelectorAll('[data-fcinfo-player-card]').forEach(el => el.removeAttribute('data-fcinfo-player-card'));
              const main = document.querySelector('main') || document.body;
              const candidates = [];
              const nodes = Array.from(main.querySelectorAll('a[href*="/players/"], a[href*="/players/"] div, div, section'));
              for (const el of nodes) {
                if (el.closest('header, nav, footer, table')) continue;
                const r = el.getBoundingClientRect();
                if (r.width < 65 || r.width > 340 || r.height < 90 || r.height > 480) continue;
                const ratio = r.height / Math.max(1, r.width);
                if (ratio < 1.15 || ratio > 1.72) continue;

                const txt = (el.innerText || '').trim();
                if (/FC\s*金币|求解器|标记为已完成|符合条件的球员|挑战\s*1|Streamlined/i.test(txt)) continue;

                const imgs = Array.from(el.querySelectorAll('img')).filter((img) => {
                  const ir = img.getBoundingClientRect();
                  return ir.width >= 14 && ir.height >= 14;
                });
                const hasLargeShell = imgs.some((img) => {
                  const ir = img.getBoundingClientRect();
                  return ir.width >= 55 && ir.height >= 75;
                });
                const hasStats = /PAC/.test(txt) && /SHO/.test(txt) && /DRI/.test(txt);
                const inPlayerLink = Boolean(el.closest('a[href*="/players/"]') || el.querySelector('a[href*="/players/"]'));
                if (!hasLargeShell) continue;
                if (imgs.length < 2 && !hasStats) continue;
                if (!inPlayerLink && !hasStats) continue;

                candidates.push({
                  el,
                  top: r.top,
                  area: r.width * r.height,
                  score: (hasStats ? 100 : 0) + (inPlayerLink ? 40 : 0) + Math.min(imgs.length, 6) * 10
                });
              }
              if (candidates.length === 0) return false;

              // 优先选页面靠上（主奖励卡）且信息最完整、边框最贴合卡面的元素
              candidates.sort((a, b) => {
                const topDiff = Math.floor(a.top / 220) - Math.floor(b.top / 220);
                if (topDiff !== 0) return topDiff;
                if (b.score !== a.score) return b.score - a.score;
                return a.area - b.area;
              });
              const winner = candidates[0].el;
              winner.setAttribute('data-fcinfo-player-card', '1');
              const wImgs = Array.from(winner.querySelectorAll('img'));
              await Promise.all(wImgs.map(img => img.decode().catch(() => {})));
              return true;
            }"""
        )
        if not found:
            return ""
        loc = page.locator('[data-fcinfo-player-card="1"]').first
        if loc.count() == 0:
            return ""
        loc.scroll_into_view_if_needed(timeout=5000)
        page.wait_for_timeout(180)
        png_bytes = loc.screenshot(type="png", omit_background=True)
        page.evaluate(
            "() => document.querySelectorAll('[data-fcinfo-player-card]').forEach(el => el.removeAttribute('data-fcinfo-player-card'))"
        )
        if png_bytes:
            return "data:image/png;base64," + base64.b64encode(png_bytes).decode("ascii")
    except Exception as exc:
        print(f"[WARN] 截取球员卡合成图失败: {exc}", file=sys.stderr)
    return ""


def load_playstyles_dict(page: Page) -> dict[str, dict[str, str]]:
    try:
        page.goto(PLAYSTYLES_ZH_URL, wait_until="domcontentloaded", timeout=45000)
        page.wait_for_timeout(1200)
        return page.evaluate(EXTRACT_PLAYSTYLES_DICT_JS) or {}
    except Exception as exc:
        print(f"[WARN] 加载官方简中比赛风格词典失败: {exc}", file=sys.stderr)
        return {}


def scrape_whats_new(page: Page, url: str) -> dict[str, list[dict[str, str]]]:
    page.goto(url, wait_until="domcontentloaded", timeout=45000)
    page.wait_for_timeout(1800)
    page.evaluate(CLEAN_OVERLAYS_JS)
    data = page.evaluate(EXTRACT_WHATS_NEW_JS)
    if not isinstance(data, dict):
        return {"sbc": [], "objectives": [], "evolutions": []}
    return {
        "sbc": data.get("sbc") or [],
        "objectives": data.get("objectives") or [],
        "evolutions": data.get("evolutions") or [],
    }


def normalize_reward_label(name: str, kind: str) -> tuple[str, str]:
    """统一奖励类型与文案：进化奖励带「进化」，球员奖励在名字右侧带「球员」。"""
    clean = (name or "").strip()
    eff_kind = kind or "pack"
    if eff_kind != "evo" and clean and is_likely_player_name(clean):
        eff_kind = "player"
    if eff_kind == "evo" and clean and "进化" not in clean:
        return f"{clean} 进化", eff_kind
    if eff_kind == "player" and clean and "球员" not in clean and not re.search(r"(组合包|卡包|挑选|升级|Pack|Pick)", clean, re.I):
        return f"{clean} 球员", eff_kind
    return clean, eff_kind


def scrape_detail_items(
    page: Page,
    category: str,
    slugs: list[str],
    img_cache: dict[str, str],
    ps_dict: dict[str, dict[str, str]],
    fallback_icons: dict[str, str] | None = None,
) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    js_map = {
        "sbc": EXTRACT_SBC_DETAIL_JS,
        "objectives": EXTRACT_OBJ_DETAIL_JS,
        "evolutions": EXTRACT_EVO_DETAIL_JS,
    }
    extract_js = js_map[category]

    for slug in slugs:
        zh_url = f"{FUTGG_BASE}/zh-cn/{slug}/"
        try:
            page.goto(zh_url, wait_until="domcontentloaded", timeout=45000)
            page.wait_for_timeout(1500)
            page.evaluate(CLEAN_OVERLAYS_JS)
            detail = page.evaluate(extract_js)
            if not isinstance(detail, dict):
                continue
            detail["slug"] = slug
            detail["url"] = zh_url

            # 球员 SBC 与包含球员奖励的目标：优先直接截取 FUT.GG 页面上完整渲染的球员卡
            detail["icon_is_player_card"] = False
            if category == "sbc":
                player_card_uri = capture_player_card_data_uri(page)
                if player_card_uri:
                    detail["icon_data_uri"] = player_card_uri
                    detail["icon_is_player_card"] = True
            elif category == "objectives":
                has_group_player = any(
                    (rw.get("kind") == "player" or is_likely_player_name(rw.get("name", "")))
                    for rw in (detail.get("group_rewards") or [])
                )
                has_any_player = has_group_player or any(
                    (rw.get("kind") == "player" or is_likely_player_name(rw.get("name", "")))
                    for sub in (detail.get("sub_objectives") or [])
                    for rw in (sub.get("rewards") or [])
                )
                if has_group_player or has_any_player:
                    player_card_uri = capture_player_card_data_uri(page)
                    if player_card_uri:
                        detail["icon_data_uri"] = player_card_uri
                        detail["icon_is_player_card"] = True
                # 若未截到合成卡，但抓到的目标主图本身是竖版球员卡图，也按球员卡比例放大展示
                if not detail["icon_is_player_card"] and detail.get("icon_url") and re.search(r"player|card|item", detail["icon_url"], re.I):
                    if has_group_player or has_any_player:
                        detail["icon_is_player_card"] = True

            # 非球员 SBC / 目标 / 兜底：将官方图片/图标内联为 base64，保证离线渲染零裂图
            if not detail.get("icon_data_uri"):
                if not detail.get("icon_url") and fallback_icons and fallback_icons.get(slug):
                    detail["icon_url"] = fallback_icons[slug]
                if detail.get("icon_url"):
                    detail["icon_data_uri"] = fetch_image_as_data_uri(page, detail["icon_url"], img_cache)

            if category == "sbc":
                for rw in detail.get("rewards") or []:
                    rw["name"], rw["kind"] = normalize_reward_label(rw.get("name", ""), rw.get("kind", ""))
                    if rw.get("icon_url"):
                        rw["icon_data_uri"] = fetch_image_as_data_uri(page, rw["icon_url"], img_cache)
                for sub in detail.get("sub_sbcs") or []:
                    for rw in sub.get("rewards") or []:
                        rw["name"], rw["kind"] = normalize_reward_label(rw.get("name", ""), rw.get("kind", ""))
                        if rw.get("icon_url"):
                            rw["icon_data_uri"] = fetch_image_as_data_uri(page, rw["icon_url"], img_cache)

            elif category == "objectives":
                for rw in detail.get("group_rewards") or []:
                    rw["name"], rw["kind"] = normalize_reward_label(rw.get("name", ""), rw.get("kind", ""))
                    if rw.get("icon_url"):
                        rw["icon_data_uri"] = fetch_image_as_data_uri(page, rw["icon_url"], img_cache)
                for sub in detail.get("sub_objectives") or []:
                    for rw in sub.get("rewards") or []:
                        rw["name"], rw["kind"] = normalize_reward_label(rw.get("name", ""), rw.get("kind", ""))
                        if rw.get("icon_url"):
                            rw["icon_data_uri"] = fetch_image_as_data_uri(page, rw["icon_url"], img_cache)

            elif category == "evolutions":
                for upg in detail.get("upgrades") or []:
                    if upg.get("kind") in ("ps_plus", "ps_base"):
                        # 通过官方 /zh-cn/playstyles/ 词典将英文名 / slug / 文件名ID 还原为官方简中比赛风格名
                        lbl = (upg.get("label") or "").strip()
                        if ps_dict and (not has_cjk(lbl)):
                            candidates = [
                                lbl.lower(),
                                re.sub(r"[\s_+\-]+plus$", "", lbl.lower()),
                                (upg.get("raw_key") or "").lower(),
                            ]
                            if upg.get("icon_url"):
                                m = re.search(r"/([^/?#.]+)\.(?:png|webp|svg)", upg["icon_url"], re.I)
                                if m:
                                    stem = m.group(1).lower()
                                    candidates.extend([stem, re.sub(r"(_plus|-plus|\+)$", "", stem)])
                                id_m = re.search(r"(\d+)(?:\.(?:png|webp|svg)|_)", upg["icon_url"], re.I)
                                if id_m:
                                    candidates.append(id_m.group(1))
                            matched = None
                            for cand in candidates:
                                if cand and cand in ps_dict:
                                    matched = ps_dict[cand]
                                    break
                            if matched and matched.get("name"):
                                upg["label"] = matched["name"]
                                if not upg.get("icon_url") and matched.get("src"):
                                    upg["icon_url"] = matched["src"]
                        if upg.get("icon_url"):
                            upg["icon_data_uri"] = fetch_image_as_data_uri(page, upg["icon_url"], img_cache)

            items.append(detail)
        except Exception as exc:
            print(f"[WARN] 抓取详情页失败 ({zh_url}): {exc}", file=sys.stderr)
            items.append({"slug": slug, "url": zh_url, "name": "", "error": str(exc)})

    return items


# ==============================================================================
# V2.1 FC INFO 卡片 HTML/CSS 模板（1:1 复刻定稿设计）
# ==============================================================================
CARD_CSS = r"""
:root {
  --canvas-bg: #f4f6f5;
  --header-bg: #111315;
  --card-bg: #ffffff;
  --card-border: #e3e7e5;
  --ink: #111418;
  --ink-sub: #4b5563;
  --ink-mute: #6b7280;
  --green: #00d26a;
  --green-deep: #047857;
  --green-soft: #ecfdf5;
  --green-line: #bbf7d0;
  --yellow: #facc15;
  --amber-bg: #fffbeb;
  --amber-text: #b45309;
  --amber-line: #fde68a;
  --blue-bg: #eff6ff;
  --blue-text: #1d4ed8;
  --blue-line: #bfdbfe;
  --slate-bg: #f3f5f4;
  --slate-line: #dce2df;
}
* { box-sizing: border-box; margin: 0; padding: 0; }
body {
  background: transparent;
  font-family: "Noto Sans SC", "PingFang SC", "Microsoft YaHei", sans-serif;
  -webkit-font-smoothing: antialiased;
}
.card-canvas {
  width: 720px;
  background: var(--canvas-bg);
  border-radius: 0;
  overflow: hidden;
  color: var(--ink);
}
.canvas-header {
  background: var(--header-bg);
  padding: 20px 22px 18px;
  color: #ffffff;
  position: relative;
}
.canvas-header::before {
  content: "";
  position: absolute;
  top: 0; left: 0; right: 0;
  height: 5px;
  background: linear-gradient(90deg, #00e064 0%, #7ee836 58%, #facc15 100%);
}
.header-row {
  display: flex;
  justify-content: space-between;
  align-items: center;
  gap: 16px;
}
.header-left h1 {
  font-size: 34px;
  font-weight: 900;
  letter-spacing: -0.01em;
  line-height: 1.18;
  color: #ffffff;
  margin-bottom: 10px;
  display: flex;
  align-items: center;
  gap: 10px;
}
.title-sep { color: #00d26a; font-weight: 800; }
.pills-row { display: flex; align-items: center; gap: 10px; flex-wrap: wrap; }
.pill-date {
  display: inline-flex; align-items: center;
  padding: 5px 13px; border-radius: 8px;
  background: #1b2421; border: 1px solid #2b3833;
  color: #e5e7eb; font-family: "JetBrains Mono", monospace;
  font-size: 14px; font-weight: 600;
}
.pill-count {
  display: inline-flex; align-items: center;
  padding: 5px 13px; border-radius: 8px;
  background: #facc15; color: #111315;
  font-size: 14px; font-weight: 800;
}
.header-brand {
  display: flex; flex-direction: column; align-items: center; gap: 6px; flex-shrink: 0;
}
.brand-logo-img {
  width: 56px; height: 56px; border-radius: 13px; display: block; object-fit: cover;
}
.brand-logo-text {
  font-family: "JetBrains Mono", monospace;
  font-size: 13px; font-weight: 700; color: #e5e7eb; letter-spacing: 0.06em;
}
.canvas-footer {
  background: #ffffff; border-top: 1px solid #e5e7eb;
  padding: 12px 22px;
  display: flex; justify-content: space-between; align-items: center;
  font-family: "JetBrains Mono", "Noto Sans SC", sans-serif;
}
.footer-brand { font-size: 14px; font-weight: 800; color: #374151; letter-spacing: 0.03em; }
.footer-page { font-size: 14px; font-weight: 700; color: #6b7280; }

.canvas-stack-body {
  padding: 14px 16px 16px;
  display: flex; flex-direction: column; gap: 12px;
}
.item-card {
  background: var(--card-bg); border: 1px solid var(--card-border);
  border-radius: 14px; padding: 14px 16px;
  display: flex; flex-direction: column; gap: 10px;
}
.meta-badges { display: flex; flex-wrap: wrap; align-items: center; gap: 6px; }
.badge {
  display: inline-flex; align-items: center; gap: 4px;
  padding: 3px 8px; border-radius: 6px;
  font-size: 12px; font-weight: 700; line-height: 1.25; white-space: nowrap;
}
.badge-expiry { background: var(--amber-bg); color: var(--amber-text); border: 1px solid var(--amber-line); }
.badge-repeat { background: var(--green-soft); color: var(--green-deep); border: 1px solid var(--green-line); }
.badge-refresh { background: var(--blue-bg); color: var(--blue-text); border: 1px solid var(--blue-line); }
.badge-free { background: var(--green-soft); color: var(--green-deep); border: 1px solid var(--green-line); }
.badge-coin { background: #fefce8; color: #a16207; border: 1px solid #fde047; font-family: "JetBrains Mono", "Noto Sans SC", sans-serif; }
.badge-point { background: #f0fdf4; color: #15803d; border: 1px solid #86efac; font-family: "JetBrains Mono", "Noto Sans SC", sans-serif; }
.item-desc { font-size: 13px; line-height: 1.48; color: var(--ink-sub); }

.group-reward-bar {
  background: #f0fdf6; border: 1px solid #bbf7d0; border-radius: 10px;
  padding: 8px 11px; display: flex; align-items: center; justify-content: space-between;
  gap: 8px; flex-wrap: wrap;
}
.group-reward-label { font-size: 12px; font-weight: 800; color: #065f46; white-space: nowrap; }
.reward-chips { display: flex; flex-wrap: wrap; gap: 6px; }
.reward-chip {
  display: inline-flex; align-items: center; gap: 5px;
  padding: 3px 8px; border-radius: 6px;
  font-size: 12px; font-weight: 700;
  background: #ffffff; color: #111827; border: 1px solid #d1d5db; line-height: 1.25;
}
.reward-chip.group-hl { border-color: #86efac; color: #064e3b; }
.reward-ico {
  width: 15px; height: 15px; border-radius: 4px;
  display: inline-flex; align-items: center; justify-content: center; flex-shrink: 0;
}
.reward-ico-img { width: 16px; height: 16px; object-fit: contain; display: block; flex-shrink: 0; }
.ico-pack { background: #fef3c7; color: #b45309; }
.ico-token { background: #dbeafe; color: #1d4ed8; }
.ico-evo { background: #dcfce7; color: #15803d; }
.ico-player { background: #ede9fe; color: #6d28d9; }
.ico-sp { background: #f3e8ff; color: #7e22ce; }

.media-top { display: flex; gap: 13px; align-items: flex-start; }
.sbc-icon-box {
  width: 60px; height: 70px; border-radius: 10px; flex-shrink: 0;
  display: flex; align-items: center; justify-content: center;
  overflow: hidden; border: 1px solid #d1d9d6;
  background: linear-gradient(155deg, #161922 0%, #272c3d 100%);
  color: #facc15;
}
.sbc-icon-box img { width: 100%; height: 100%; object-fit: cover; display: block; }
.sbc-icon-box.is-player-card {
  width: 68px; height: 92px; border-radius: 0;
  border: none; background: transparent; overflow: visible;
}
.sbc-icon-box.is-player-card img {
  width: 100%; height: 100%; object-fit: contain; display: block;
  filter: drop-shadow(0 3px 6px rgba(15, 23, 42, 0.2));
}
.obj-icon-box {
  width: 62px; height: 62px; border-radius: 12px; flex-shrink: 0;
  display: flex; align-items: center; justify-content: center;
  padding: 5px; overflow: hidden;
  border: 1px solid #e2e8e5;
  background: linear-gradient(160deg, #f8faf9 0%, #eef2f0 100%);
  color: #065f46;
}
.obj-icon-box img {
  max-width: 100%; max-height: 100%;
  width: auto; height: auto;
  object-fit: contain; display: block;
  filter: drop-shadow(0 2px 4px rgba(15, 23, 42, 0.14));
}
.obj-icon-box.is-player-card {
  width: 68px; height: 92px; border-radius: 0; padding: 0;
  border: none; background: transparent; overflow: visible;
}
.obj-icon-box.is-player-card img {
  width: 100%; height: 100%; object-fit: contain; display: block;
  filter: drop-shadow(0 3px 6px rgba(15, 23, 42, 0.2));
}
.media-main { flex: 1; min-width: 0; display: flex; flex-direction: column; gap: 5px; }
.card-head-line { display: flex; justify-content: space-between; align-items: flex-start; gap: 10px; flex-wrap: wrap; }
.card-title { font-size: 17px; font-weight: 900; color: var(--ink); line-height: 1.25; }

.sbc-req-box {
  background: #f8faf9; border: 1px solid #e6ebe8; border-radius: 10px;
  padding: 9px 11px; display: flex; flex-direction: column; gap: 7px;
}
.section-micro-label {
  font-size: 11px; font-weight: 800; color: #4b5563; letter-spacing: 0.03em;
  display: flex; align-items: center; justify-content: space-between;
}
.req-chips { display: flex; flex-wrap: wrap; gap: 6px; }
.req-chip {
  display: inline-flex; align-items: center; gap: 5px;
  font-size: 12px; font-weight: 600; color: #1f2937;
  background: #ffffff; border: 1px solid #dce2df; border-radius: 6px;
  padding: 3.5px 8.5px; line-height: 1.3;
}
.req-chip.pts-chip {
  border-color: #cbd5e1; color: #0f172a; font-weight: 800;
  font-family: "JetBrains Mono", "Noto Sans SC", sans-serif;
}
.pts-ico {
  width: 15px; height: 15px; border-radius: 4px;
  background: #111315; color: #00e064;
  display: inline-flex; align-items: center; justify-content: center; flex-shrink: 0;
}
.sub-sbc-list { display: flex; flex-direction: column; gap: 7px; }
.sub-sbc-row {
  background: #ffffff; border: 1px solid #e3e7e5; border-radius: 8px;
  padding: 8px 10px; display: flex; flex-direction: column; gap: 5px;
}
.sub-sbc-top { display: flex; justify-content: space-between; align-items: center; gap: 8px; flex-wrap: wrap; }
.sub-sbc-name { font-size: 13px; font-weight: 800; color: var(--ink); }

.sub-obj-list {
  border: 1px solid #e6ebe8; border-radius: 10px; overflow: hidden; background: #fafcfb;
}
.sub-obj-row {
  padding: 8px 11px; display: flex; justify-content: space-between; align-items: center;
  gap: 10px; border-bottom: 1px solid #edf0ef;
}
.sub-obj-row:last-child { border-bottom: none; }
.sub-obj-info { flex: 1; min-width: 0; }
.sub-obj-name { font-size: 13px; font-weight: 800; color: var(--ink); line-height: 1.3; }
.sub-obj-desc { font-size: 12px; color: var(--ink-sub); line-height: 1.4; margin-top: 2px; }
.sub-obj-rewards { display: flex; flex-direction: column; align-items: flex-end; gap: 4px; flex-shrink: 0; }

.evo-title { font-size: 19px; font-weight: 900; color: var(--ink); line-height: 1.2; }
.evo-time-bar {
  background: #fffbeb; border: 1px solid #fde68a; border-radius: 9px;
  padding: 8px 11px; display: flex; flex-wrap: wrap; gap: 8px 16px;
  font-size: 12px; color: #92400e; font-weight: 600;
}
.evo-time-item { display: inline-flex; align-items: center; gap: 5px; }
.evo-time-item strong { color: #78350f; font-weight: 800; }
.evo-two-col {
  display: grid; grid-template-columns: 205px minmax(0, 1fr); gap: 10px; align-items: stretch;
}
.evo-panel {
  background: #f8faf9; border: 1px solid #e6ebe8; border-radius: 10px;
  padding: 10px 11px; display: flex; flex-direction: column; gap: 8px;
}
.evo-req-list { display: flex; flex-direction: column; gap: 5px; }
.evo-req-row {
  display: flex; justify-content: space-between; align-items: center; gap: 6px;
  font-size: 12px; padding-bottom: 4px; border-bottom: 1px dashed #e2e8e5;
}
.evo-req-row:last-child { border-bottom: none; padding-bottom: 0; }
.evo-req-k { color: #4b5563; font-weight: 600; }
.evo-req-v { color: var(--ink); font-weight: 800; font-family: "JetBrains Mono", "Noto Sans SC", sans-serif; }
.evo-upg-chips { display: flex; flex-wrap: wrap; gap: 5px; align-content: flex-start; }
.upg-chip {
  display: inline-flex; align-items: center; gap: 3px;
  padding: 3.5px 7px; border-radius: 6px;
  font-size: 11.5px; font-weight: 700; line-height: 1.25;
  background: #ffffff; border: 1px solid #dce2df; color: #1f2937;
}
.upg-chip.primary { background: var(--green-soft); border-color: var(--green-line); color: #065f46; }
.upg-chip.ps-plus {
  background: #141720; border: 1.5px solid #eab308; color: #fef08a;
  padding: 3.5px 8px 3.5px 5px; gap: 5px; box-shadow: 0 1px 3px rgba(0, 0, 0, 0.16);
}
.upg-chip.ps-base {
  background: #181c26; border: 1px solid #333b4d; color: #f8fafc;
  padding: 3.5px 8px 3.5px 5px; gap: 5px;
}
.ps-ico-wrap {
  width: 21px; height: 21px; border-radius: 5px; padding: 2px;
  display: inline-flex; align-items: center; justify-content: center; flex-shrink: 0;
}
.upg-chip.ps-plus .ps-ico-wrap {
  background: linear-gradient(145deg, #fef08a 0%, #eab308 100%);
  color: #111315;
}
.upg-chip.ps-base .ps-ico-wrap {
  background: linear-gradient(145deg, #ffffff 0%, #e2e8f0 100%);
  color: #111315;
}
.ps-ico-wrap img, .ps-ico-wrap svg {
  width: 16px; height: 16px; object-fit: contain; display: block;
}
.upg-chip .plus { color: var(--green-deep); font-weight: 800; font-family: "JetBrains Mono", monospace; }
.cap-tag {
  display: inline-flex; align-items: center; gap: 1px; margin-left: 2px;
  font-family: "JetBrains Mono", monospace; font-size: 11px; font-weight: 700; color: #6b7280;
}
.upg-chip.primary .cap-tag { color: #047857; }
.upg-chip.ps-plus .cap-tag { color: #fcd34d; }
.upg-chip.ps-base .cap-tag { color: #9ca3af; }
.cap-ico { width: 10px; height: 10px; flex-shrink: 0; }
"""


def render_reward_chip(rw: dict[str, Any], highlight: bool = False) -> str:
    kind = rw.get("kind") or "pack"
    name = html.escape(str(rw.get("name") or ""))
    icon_uri = rw.get("icon_data_uri") or ""
    if icon_uri:
        ico_html = f'<img class="reward-ico-img" src="{icon_uri}" alt=""/>'
    else:
        ico_html = REWARD_FALLBACK_ICONS.get(kind, REWARD_FALLBACK_ICONS["pack"])
    cls = "reward-chip group-hl" if highlight else "reward-chip"
    return f'<span class="{cls}">{ico_html}{name}</span>'


def render_sbc_card_html(item: dict[str, Any]) -> str:
    icon_uri = item.get("icon_data_uri") or ""
    icon_html = (
        f'<img src="{icon_uri}" alt="{html.escape(item.get("name", ""))}"/>'
        if icon_uri
        else '<span style="font-weight:900;font-size:13px;">SBC</span>'
    )

    badges: list[str] = []
    if item.get("expiry"):
        badges.append(f'<span class="badge badge-expiry">⏱ {html.escape(item["expiry"])}</span>')
    if item.get("repeatable"):
        badges.append(f'<span class="badge badge-repeat">↻ {html.escape(item["repeatable"])}</span>')
    if item.get("refresh"):
        badges.append(f'<span class="badge badge-refresh">🔄 {html.escape(item["refresh"])}</span>')

    desc_html = (
        f'<div class="item-desc">{html.escape(item["description"])}</div>'
        if item.get("description")
        else ""
    )

    rewards = item.get("rewards") or []
    reward_bar_html = ""
    if rewards:
        label = "任务组奖励" if item.get("sub_sbcs") else "SBC 奖励"
        chips = "".join(render_reward_chip(r, highlight=True) for r in rewards)
        reward_bar_html = (
            f'<div class="group-reward-bar">'
            f'<span class="group-reward-label">{label}</span>'
            f'<div class="reward-chips">{chips}</div></div>'
        )

    sub_sbcs = item.get("sub_sbcs") or []
    reqs = item.get("requirements") or []
    if sub_sbcs:
        sub_rows: list[str] = []
        for sub in sub_sbcs:
            sub_rw_html = "".join(render_reward_chip(r) for r in (sub.get("rewards") or []))
            sub_req_chips = []
            for rtxt in sub.get("requirements") or []:
                if "积分" in rtxt or "Points" in rtxt:
                    sub_req_chips.append(
                        f'<span class="req-chip pts-chip">{PTS_ICON_HTML}{html.escape(rtxt)}</span>'
                    )
                else:
                    sub_req_chips.append(f'<span class="req-chip">{html.escape(rtxt)}</span>')
            sub_rows.append(
                f'<div class="sub-sbc-row">'
                f'<div class="sub-sbc-top"><span class="sub-sbc-name">{html.escape(sub.get("name", ""))}</span>'
                f'<div class="reward-chips">{sub_rw_html}</div></div>'
                f'<div class="req-chips">{"".join(sub_req_chips)}</div></div>'
            )
        req_box_html = (
            '<div class="sbc-req-box">'
            '<div class="section-micro-label"><span>要求</span></div>'
            f'<div class="sub-sbc-list">{"".join(sub_rows)}</div></div>'
        )
    else:
        req_chips = []
        for rtxt in reqs:
            if "积分" in rtxt or "Points" in rtxt:
                req_chips.append(
                    f'<span class="req-chip pts-chip">{PTS_ICON_HTML}{html.escape(rtxt)}</span>'
                )
            else:
                req_chips.append(f'<span class="req-chip">{html.escape(rtxt)}</span>')
        req_box_html = (
            '<div class="sbc-req-box">'
            '<div class="section-micro-label"><span>要求</span></div>'
            f'<div class="req-chips">{"".join(req_chips)}</div></div>'
        ) if req_chips else ""

    return f"""
    <article class="item-card">
      <div class="media-top">
        <div class="sbc-icon-box{" is-player-card" if item.get("icon_is_player_card") else ""}">{icon_html}</div>
        <div class="media-main">
          <div class="card-head-line">
            <h2 class="card-title">{html.escape(item.get("name", ""))}</h2>
            <div class="meta-badges">{"".join(badges)}</div>
          </div>
          {desc_html}
        </div>
      </div>
      {reward_bar_html}
      {req_box_html}
    </article>
    """


def render_obj_card_html(item: dict[str, Any]) -> str:
    icon_uri = item.get("icon_data_uri") or ""
    icon_html = (
        f'<img src="{icon_uri}" alt="{html.escape(item.get("name", ""))}"/>'
        if icon_uri
        else '<span style="font-weight:900;font-size:13px;">目标</span>'
    )
    expiry_html = (
        f'<span class="badge badge-expiry">⏱ {html.escape(item["expiry"])}</span>'
        if item.get("expiry")
        else ""
    )
    desc_html = (
        f'<div class="item-desc">{html.escape(item["description"])}</div>'
        if item.get("description")
        else ""
    )

    group_rewards = item.get("group_rewards") or []
    group_rw_html = ""
    if group_rewards:
        chips = "".join(render_reward_chip(r, highlight=True) for r in group_rewards)
        group_rw_html = (
            '<div class="group-reward-bar">'
            '<span class="group-reward-label">任务组奖励</span>'
            f'<div class="reward-chips">{chips}</div></div>'
        )

    sub_rows: list[str] = []
    for sub in item.get("sub_objectives") or []:
        rw_chips = "".join(render_reward_chip(r) for r in (sub.get("rewards") or []))
        sub_rows.append(
            f'<div class="sub-obj-row">'
            f'<div class="sub-obj-info">'
            f'<div class="sub-obj-name">{html.escape(sub.get("name", ""))}</div>'
            f'<div class="sub-obj-desc">{html.escape(sub.get("description", ""))}</div>'
            f'</div>'
            f'<div class="sub-obj-rewards">{rw_chips}</div></div>'
        )
    sub_list_html = f'<div class="sub-obj-list">{"".join(sub_rows)}</div>' if sub_rows else ""

    return f"""
    <article class="item-card">
      <div class="media-top">
        <div class="obj-icon-box{" is-player-card" if item.get("icon_is_player_card") else ""}">{icon_html}</div>
        <div class="media-main">
          <div class="card-head-line">
            <h2 class="card-title">{html.escape(item.get("name", ""))}</h2>
            <div class="meta-badges">{expiry_html}</div>
          </div>
          {desc_html}
        </div>
      </div>
      {group_rw_html}
      {sub_list_html}
    </article>
    """


def render_evo_card_html(item: dict[str, Any]) -> str:
    coins = int(item.get("coins") or 0)
    points = int(item.get("points") or 0)
    rep_count = int(item.get("repeatable_count") or 1)

    badges: list[str] = []
    if coins == 0 and points == 0:
        badges.append('<span class="badge badge-free">免费</span>')
    else:
        if coins > 0:
            badges.append(f'<span class="badge badge-coin">🪙 {coins:,} 金币</span>')
        if points > 0:
            badges.append(f'<span class="badge badge-point">FC {points:,} 点券</span>')
    # 仅可重复多次（>1）时展示，单次不展示
    if rep_count > 1:
        badges.append(f'<span class="badge badge-repeat">↻ 可重复 {rep_count} 次</span>')

    desc_html = (
        f'<div class="item-desc">{html.escape(item["description"])}</div>'
        if item.get("description")
        else ""
    )

    time_items: list[str] = []
    if item.get("unlock_expiry"):
        time_items.append(
            f'<span class="evo-time-item"><strong>解锁截止：</strong>{html.escape(item["unlock_expiry"])}</span>'
        )
    if item.get("complete_expiry"):
        time_items.append(
            f'<span class="evo-time-item"><strong>进化到期：</strong>{html.escape(item["complete_expiry"])}</span>'
        )
    time_bar_html = f'<div class="evo-time-bar">{"".join(time_items)}</div>' if time_items else ""

    req_rows = "".join(
        f'<div class="evo-req-row"><span class="evo-req-k">{html.escape(r.get("label", ""))}</span>'
        f'<span class="evo-req-v">{html.escape(r.get("value", ""))}</span></div>'
        for r in (item.get("requirements") or [])
    )

    upg_chips: list[str] = []
    for upg in item.get("upgrades") or []:
        kind = upg.get("kind") or "stat"
        label = html.escape(str(upg.get("label") or ""))
        delta = html.escape(str(upg.get("delta") or ""))
        cap = html.escape(str(upg.get("cap") or ""))
        cap_html = f'<span class="cap-tag">{CAP_ICON_SVG}{cap}</span>' if cap else ""

        if kind in ("ps_plus", "ps_base"):
            cls = "upg-chip ps-plus" if kind == "ps_plus" else "upg-chip ps-base"
            icon_uri = upg.get("icon_data_uri") or ""
            icon_svg = upg.get("icon_svg") or ""
            if icon_uri:
                ico_inner = f'<img src="{icon_uri}" alt="{label}"/>'
            elif icon_svg and icon_svg.strip().startswith("<svg"):
                ico_inner = icon_svg
            else:
                ico_inner = '<span style="font-size:11px;font-weight:900;">★+</span>' if kind == "ps_plus" else '<span style="font-size:11px;font-weight:900;">★</span>'
            suffix = "+" if kind == "ps_plus" and not label.endswith("+") else ""
            upg_chips.append(
                f'<span class="{cls}"><span class="ps-ico-wrap">{ico_inner}</span>{label}{suffix}{cap_html}</span>'
            )
        else:
            cls = "upg-chip primary" if kind in ("primary", "role") else "upg-chip"
            delta_html = f' <span class="plus">{delta}</span>' if delta else ""
            upg_chips.append(f'<span class="{cls}">{label}{delta_html}{cap_html}</span>')

    return f"""
    <article class="item-card">
      <div class="card-head-line">
        <h2 class="evo-title">{html.escape(item.get("name", ""))}</h2>
        <div class="meta-badges">{"".join(badges)}</div>
      </div>
      {desc_html}
      {time_bar_html}
      <div class="evo-two-col">
        <div class="evo-panel">
          <div class="section-micro-label"><span>球员要求</span></div>
          <div class="evo-req-list">{req_rows}</div>
        </div>
        <div class="evo-panel">
          <div class="section-micro-label"><span>升级项目</span></div>
          <div class="evo-upg-chips">{"".join(upg_chips)}</div>
        </div>
      </div>
    </article>
    """


def build_module_page_html(
    category: str,
    items: list[dict[str, Any]],
    total_count: int,
    date_str: str,
    page_idx: int,
    total_pages: int,
    logo_uri: str,
) -> str:
    meta = {
        "sbc": ("SBC", f"共 {total_count} 项 SBC", render_sbc_card_html),
        "objectives": ("目标", f"共 {total_count} 组目标", render_obj_card_html),
        "evolutions": ("进化", f"共 {total_count} 项进化", render_evo_card_html),
    }
    cat_title, count_text, renderer = meta[category]
    cards_html = "".join(renderer(it) for it in items)

    return f"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="UTF-8"/>
<style>{CARD_CSS}</style>
</head>
<body>
  <div class="card-canvas" id="capture-root">
    <div class="canvas-header">
      <div class="header-row">
        <div class="header-left">
          <h1>FC内容更新 <span class="title-sep">·</span> {cat_title}</h1>
          <div class="pills-row">
            <span class="pill-date">{html.escape(date_str)}</span>
            <span class="pill-count">{html.escape(count_text)}</span>
          </div>
        </div>
        <div class="header-brand">
          <img class="brand-logo-img" src="{logo_uri}" alt="FC INFO"/>
          <span class="brand-logo-text">FC INFO</span>
        </div>
      </div>
    </div>
    <div class="canvas-stack-body">
      {cards_html}
    </div>
    <div class="canvas-footer">
      <span class="footer-brand">FC INFO</span>
      <span class="footer-page">{page_idx} / {total_pages}</span>
    </div>
  </div>
</body>
</html>
"""


def render_module_pngs(
    context: BrowserContext,
    category: str,
    items: list[dict[str, Any]],
    date_str: str,
) -> list[Path]:
    if not items:
        return []
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    per_page = {
        "sbc": MAX_SBC_PER_PAGE,
        "objectives": MAX_OBJ_PER_PAGE,
        "evolutions": MAX_EVO_PER_PAGE,
    }[category]
    logo_uri = get_logo_data_uri()
    total_count = len(items)
    total_pages = math.ceil(total_count / per_page)
    png_paths: list[Path] = []

    render_page = context.new_page()
    render_page.set_viewport_size({"width": 720, "height": 1400})
    try:
        for idx in range(total_pages):
            chunk = items[idx * per_page : (idx + 1) * per_page]
            page_html = build_module_page_html(
                category=category,
                items=chunk,
                total_count=total_count,
                date_str=date_str,
                page_idx=idx + 1,
                total_pages=total_pages,
                logo_uri=logo_uri,
            )
            render_page.set_content(page_html, wait_until="load")
            render_page.evaluate(
                """async () => {
                  const imgs = Array.from(document.querySelectorAll('img'));
                  await Promise.all(imgs.map((img) => img.decode().catch(() => {})));
                }"""
            )
            render_page.wait_for_timeout(150)
            out_path = OUTPUT_DIR / f"fc_daily_{category}_{date_str.replace('/', '')}_p{idx + 1}.png"
            render_page.locator("#capture-root").screenshot(path=str(out_path), type="png")
            png_paths.append(out_path)
            print(f"[INFO] 已渲染 {category} 卡片: {out_path}")
    finally:
        render_page.close()

    return png_paths


# ==============================================================================
# Discord Webhook 推送（图片批次 + 纯文本状态/异常通知）
# ==============================================================================
def _build_webhook_url() -> str:
    if not DISCORD_WEBHOOK_URL:
        raise RuntimeError("未设置 DISCORD_WEBHOOK_URL 环境变量，无法推送到 Discord")
    url = DISCORD_WEBHOOK_URL
    if DISCORD_THREAD_ID:
        sep = "&" if "?" in url else "?"
        url = f"{url}{sep}thread_id={urllib.parse.quote(DISCORD_THREAD_ID)}"
    return url


def send_discord_text(content: str) -> None:
    if DRY_RUN:
        print(f"[INFO] DRY_RUN=true，跳过 Discord 文本推送:\n{content}")
        return
    if not DISCORD_WEBHOOK_URL:
        print(f"[WARN] 未设置 DISCORD_WEBHOOK_URL，仅打印通知:\n{content}", file=sys.stderr)
        return
    url = _build_webhook_url()
    payload = json.dumps({"content": content[:1950]}, ensure_ascii=False).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=payload,
        headers={
            "Content-Type": "application/json",
            "User-Agent": "FCInfo-DailyContentMonitor/1.0",
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=30) as resp:
            print(f"[INFO] Discord 文本通知推送成功 (HTTP {resp.status})")
    except urllib.error.HTTPError as exc:
        err_body = exc.read().decode("utf-8", errors="replace")
        raise RuntimeError(f"Discord 文本推送失败 (HTTP {exc.code}): {err_body}") from exc


def send_discord_images(png_paths: list[Path], header_text: str) -> None:
    if DRY_RUN:
        print(f"[INFO] DRY_RUN=true，跳过 Discord 图片推送 ({len(png_paths)} 张): {header_text}")
        return
    url = _build_webhook_url()
    batch_size = 4
    for start in range(0, len(png_paths), batch_size):
        batch = png_paths[start : start + batch_size]
        boundary = f"----FCInfoDaily{hashlib.md5(str(time.time_ns()).encode()).hexdigest()[:12]}"
        payload = {"content": header_text if start == 0 else ""}

        body_parts: list[bytes] = [
            (
                f"--{boundary}\r\n"
                f'Content-Disposition: form-data; name="payload_json"\r\n'
                f"Content-Type: application/json\r\n\r\n"
                f"{json.dumps(payload, ensure_ascii=False)}\r\n"
            ).encode("utf-8")
        ]
        for i, p in enumerate(batch):
            body_parts.append(
                (
                    f"--{boundary}\r\n"
                    f'Content-Disposition: form-data; name="files[{i}]"; filename="{p.name}"\r\n'
                    f"Content-Type: image/png\r\n\r\n"
                ).encode("utf-8")
                + p.read_bytes()
                + b"\r\n"
            )
        body_parts.append(f"--{boundary}--\r\n".encode("utf-8"))

        req = urllib.request.Request(
            url,
            data=b"".join(body_parts),
            headers={
                "Content-Type": f"multipart/form-data; boundary={boundary}",
                "User-Agent": "FCInfo-DailyContentMonitor/1.0",
            },
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=30) as resp:
                print(f"[INFO] Discord 图片推送成功 (HTTP {resp.status})，本批 {len(batch)} 张")
        except urllib.error.HTTPError as exc:
            err_body = exc.read().decode("utf-8", errors="replace")
            raise RuntimeError(f"Discord 图片推送失败 (HTTP {exc.code}): {err_body}") from exc


# ==============================================================================
# 单轮巡检核心逻辑
# ==============================================================================
def run_single_poll(
    context: BrowserContext,
    page: Page,
    snapshot: dict[str, Any],
    img_cache: dict[str, str],
    ps_dict: dict[str, dict[str, str]],
) -> dict[str, Any]:
    """
    执行一轮 EN/ZH 对比抓取与中文完整度校验。
    返回字典：
      status: "pushed" | "no_diff" | "zh_pending"
      counts: {"sbc": int, "objectives": int, "evolutions": int}
      issues: list[str]
    """
    seen_slugs = {
        cat: set(snapshot.get(cat, {}).keys())
        for cat in ("sbc", "objectives", "evolutions")
    }

    en_data = scrape_whats_new(page, WHATS_NEW_EN_URL)
    zh_data = scrape_whats_new(page, WHATS_NEW_ZH_URL)

    en_slugs = {cat: [x["slug"] for x in en_data[cat]] for cat in ("sbc", "objectives", "evolutions")}
    zh_slugs = {cat: [x["slug"] for x in zh_data[cat]] for cat in ("sbc", "objectives", "evolutions")}

    target_slugs: dict[str, list[str]] = {}
    if FORCE_TEST_COUNT > 0:
        cat_list_urls = {
            "sbc": f"{FUTGG_BASE}/zh-cn/sbc/",
            "objectives": f"{FUTGG_BASE}/zh-cn/objectives/",
            "evolutions": f"{FUTGG_BASE}/zh-cn/evolutions/",
        }
        for cat in ("sbc", "objectives", "evolutions"):
            # 进化测试模式多抓若干候选，过滤掉纯外观/卡面稀有度进化后仍可补足 FORCE_TEST_COUNT 项
            desired = FORCE_TEST_COUNT + 8 if cat == "evolutions" else FORCE_TEST_COUNT
            picked = list(zh_slugs[cat][:desired])
            if len(picked) < desired:
                extra = scrape_whats_new(page, cat_list_urls[cat]).get(cat, [])
                for item in extra:
                    if item["slug"] not in picked:
                        picked.append(item["slug"])
                        zh_data[cat].append(item)
                    if len(picked) >= desired:
                        break
            target_slugs[cat] = picked
    else:
        for cat in ("sbc", "objectives", "evolutions"):
            # 合并 EN 与 ZH 中所有未推送过的新条目
            ordered: list[str] = []
            for s in zh_slugs[cat] + en_slugs[cat]:
                if s not in seen_slugs[cat] and s not in ordered:
                    ordered.append(s)
            target_slugs[cat] = ordered

    total_new = sum(len(v) for v in target_slugs.values())
    if total_new == 0:
        return {"status": "no_diff", "counts": {c: 0 for c in target_slugs}, "issues": []}

    # 先检查英文区新增是否已全部出现在中文区列表中（非强制跳过中文闸门时）
    if not IGNORE_ZH_GATE and FORCE_TEST_COUNT == 0:
        pre_missing: list[str] = []
        cat_labels = {"sbc": "SBC", "objectives": "目标", "evolutions": "进化"}
        for cat in ("sbc", "objectives", "evolutions"):
            zh_set = set(zh_slugs[cat])
            miss = [s for s in en_slugs[cat] if s not in seen_slugs[cat] and s not in zh_set]
            if miss:
                pre_missing.append(f"{cat_labels[cat]} 英文区已上新但中文区未收录: {', '.join(miss[:4])}")
        if pre_missing:
            return {
                "status": "zh_pending",
                "counts": {c: len(v) for c, v in target_slugs.items()},
                "issues": pre_missing,
            }

    # 拉取所有新增条目的中文详情页
    extracted: dict[str, list[dict[str, Any]]] = {}
    for cat in ("sbc", "objectives", "evolutions"):
        if target_slugs[cat]:
            extracted[cat] = scrape_detail_items(page, cat, target_slugs[cat], img_cache, ps_dict, {x['slug']: x.get('img_url', '') for x in zh_data[cat]})
        else:
            extracted[cat] = []

    # 过滤掉纯卡面稀有度/外观进化（无任何数值、比赛风格、球员角色变化），不展示且不阻塞中文校验
    skipped_cosmetic_evos = [it for it in extracted.get("evolutions", []) if it.get("is_cosmetic_only")]
    if skipped_cosmetic_evos:
        print(
            "[INFO] 已过滤纯卡面稀有度/外观进化（不展示）: "
            + ", ".join(it.get("name") or it.get("slug", "") for it in skipped_cosmetic_evos)
        )
        extracted["evolutions"] = [it for it in extracted.get("evolutions", []) if not it.get("is_cosmetic_only")]
    if FORCE_TEST_COUNT > 0 and len(extracted.get("evolutions", [])) > FORCE_TEST_COUNT:
        extracted["evolutions"] = extracted["evolutions"][:FORCE_TEST_COUNT]

    if sum(len(v) for v in extracted.values()) == 0:
        if FORCE_TEST_COUNT == 0 and not DRY_RUN and skipped_cosmetic_evos:
            now_iso = now_beijing().isoformat(timespec="seconds")
            for it in skipped_cosmetic_evos:
                snapshot["evolutions"][it["slug"]] = {"name": it.get("name", ""), "first_seen_at": now_iso, "skipped_cosmetic": True}
            save_snapshot(snapshot)
        return {"status": "no_diff", "counts": {c: 0 for c in extracted}, "issues": []}

    # 执行严格中文完整度闸门校验
    if not IGNORE_ZH_GATE:
        zh_ok, issues = check_batch_zh_readiness(en_slugs, zh_slugs, extracted, seen_slugs)
        if not zh_ok:
            return {
                "status": "zh_pending",
                "counts": {c: len(v) for c, v in extracted.items()},
                "issues": issues,
            }

    # 全部中文就绪 -> 分模块渲染 V2.1 卡片并推送 Discord
    date_str = now_beijing().strftime("%Y/%m/%d")
    module_meta = [
        ("sbc", "🧩", "SBC", "项 SBC"),
        ("objectives", "🎯", "目标", "组目标"),
        ("evolutions", "🧬", "进化", "项进化"),
    ]
    for cat, emoji, label, unit in module_meta:
        items = extracted[cat]
        if not items:
            continue
        pngs = render_module_pngs(context, cat, items, date_str)
        header_text = (
            f"{emoji} **FC内容更新 · {label}**（{date_str} · 共 {len(items)} {unit}，{len(pngs)} 张图）"
        )
        send_discord_images(pngs, header_text)

    # 非测试模式更新快照
    if FORCE_TEST_COUNT == 0 and not DRY_RUN:
        now_iso = now_beijing().isoformat(timespec="seconds")
        for cat in ("sbc", "objectives", "evolutions"):
            for it in extracted[cat]:
                snapshot[cat][it["slug"]] = {
                    "name": it.get("name", ""),
                    "first_seen_at": now_iso,
                }
        for it in skipped_cosmetic_evos:
            snapshot["evolutions"][it["slug"]] = {
                "name": it.get("name", ""),
                "first_seen_at": now_iso,
                "skipped_cosmetic": True,
            }
        save_snapshot(snapshot)
        print(f"[INFO] 已更新快照: {SNAPSHOT_PATH}")

    return {
        "status": "pushed",
        "counts": {c: len(v) for c, v in extracted.items()},
        "issues": [],
    }


# ==============================================================================
# 主流程（窗口轮询 + 兜底状态/故障通知）
# ==============================================================================
def main() -> int:
    uk_now = now_uk()
    bj_now = now_beijing()
    use_window = should_use_window_loop()
    window: dict[str, Any] | None = None

    if use_window:
        window = resolve_uk_polling_window(uk_now)
        if window is None:
            print(
                f"[INFO] 当前英国时间 {uk_now.strftime('%Y-%m-%d %H:%M:%S %Z')} "
                f"不在目标轮询窗口内（冬/夏令时对冲触发），静默退出。"
            )
            return 0
        print(
            f"[INFO] 命中轮询窗口: {window['name']} | "
            f"当前英国时间 {uk_now.strftime('%H:%M:%S %Z')} / 北京时间 {bj_now.strftime('%H:%M:%S')}"
        )
        # 若提前触发（如 17:55），精准等待至窗口开启时间（18:01:00 / 08:01:00）
        if uk_now < window["start"]:
            wait_sec = (window["start"] - uk_now).total_seconds()
            print(f"[INFO] 距离窗口开启还有 {wait_sec:.1f}s，等待至 {window['start'].strftime('%H:%M:%S %Z')}...")
            time.sleep(max(0.0, wait_sec))

    snapshot = load_snapshot()
    rounds_run = 0
    last_result: dict[str, Any] = {"status": "no_diff", "counts": {}, "issues": []}

    try:
        with sync_playwright() as p:
            browser = p.chromium.launch(
                headless=True,
                args=["--no-sandbox", "--disable-dev-shm-usage"],
            )
            context = browser.new_context(
                viewport={"width": 1440, "height": 900},
                device_scale_factor=2,
                locale="zh-CN",
                user_agent=(
                    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                    "AppleWebKit/537.36 (KHTML, like Gecko) "
                    "Chrome/131.0.0.0 Safari/537.36"
                ),
            )
            context.route("**/*", block_ads_route)
            page = context.new_page()
            img_cache: dict[str, str] = {}
            ps_dict = load_playstyles_dict(page)

            try:
                while True:
                    rounds_run += 1
                    tick_uk = now_uk()
                    print(
                        f"[INFO] 第 {rounds_run} 轮巡检开始 | "
                        f"英国时间 {tick_uk.strftime('%H:%M:%S %Z')} / 北京时间 {now_beijing().strftime('%H:%M:%S')}"
                    )
                    last_result = run_single_poll(context, page, snapshot, img_cache, ps_dict)
                    status = last_result["status"]
                    print(f"[INFO] 第 {rounds_run} 轮结果: status={status}, counts={last_result['counts']}")

                    if status == "pushed":
                        print("[INFO] 本轮已完成全量中文校验、出图与推送，提前结束轮询。")
                        return 0

                    if status == "zh_pending":
                        print(f"[INFO] 中文尚未完全就绪，等待下一轮: {last_result['issues']}")

                    if not use_window or window is None:
                        break

                    cur_uk = now_uk()
                    if cur_uk >= window["end"]:
                        break

                    # 计算下一个整步长轮询点（如 18:03, 18:05...）
                    elapsed = max(0.0, (cur_uk - window["start"]).total_seconds())
                    interval = window["interval_sec"]
                    next_step = (int(elapsed // interval) + 1) * interval
                    next_tick = window["start"] + timedelta(seconds=next_step)
                    if next_tick > window["end"]:
                        break
                    sleep_sec = (next_tick - cur_uk).total_seconds()
                    if sleep_sec > 0:
                        print(f"[INFO] 休眠 {sleep_sec:.1f}s，下一轮时间 {next_tick.strftime('%H:%M:%S %Z')}")
                        time.sleep(sleep_sec)
            finally:
                browser.close()

        # 窗口结束（或单次巡检结束）仍未推送 -> 强制发送状态通知说明原因
        if NOTIFY_ON_NO_DIFF and (FORCE_TEST_COUNT == 0 or last_result['status'] == 'zh_pending'):
            uk_str = now_uk().strftime("%Y-%m-%d %H:%M %Z")
            bj_str = now_beijing().strftime("%Y-%m-%d %H:%M")
            win_label = window["name"] if window else "手动单次巡检"
            if last_result["status"] == "zh_pending":
                detail_lines = "\n".join(f"- {iss}" for iss in last_result["issues"][:6])
                msg = (
                    f"⏳ **FC内容更新巡检结束（中文版尚未就绪，未出图）**\n"
                    f"- 巡检窗口：{win_label}（共轮询 {rounds_run} 轮）\n"
                    f"- 结束时间：英国 {uk_str} / 北京 {bj_str}\n"
                    f"- 未就绪原因：\n{detail_lines}"
                )
            else:
                msg = (
                    f"ℹ️ **FC内容更新巡检结束（无内容更新）**\n"
                    f"- 巡检窗口：{win_label}（共轮询 {rounds_run} 轮）\n"
                    f"- 结束时间：英国 {uk_str} / 北京 {bj_str}\n"
                    f"- 结论：本时间段内未检测到新的 SBC、目标或进化更新。"
                )
            send_discord_text(msg)
        return 0

    except Exception as exc:
        err_summary = f"{type(exc).__name__}: {exc}"
        print(f"[ERROR] 监控任务执行失败: {err_summary}", file=sys.stderr)
        traceback.print_exc()
        uk_str = now_uk().strftime("%Y-%m-%d %H:%M %Z")
        bj_str = now_beijing().strftime("%Y-%m-%d %H:%M")
        run_link = f"\n- 日志链接：{GITHUB_RUN_URL}" if GITHUB_RUN_URL else ""
        try:
            send_discord_text(
                f"🚨 **FC内容更新监控执行失败**\n"
                f"- 发生时间：英国 {uk_str} / 北京 {bj_str}\n"
                f"- 错误摘要：`{err_summary[:300]}`{run_link}"
            )
        except Exception as notify_exc:
            print(f"[ERROR] 发送失败告警到 Discord 也失败: {notify_exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())