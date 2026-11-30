#!/usr/bin/env python3
"""Telegram bot that shares a Tile tracker's live location with approved users.

Owner commands : /users  /revoke  /auto
Everyone       : /request  /location  /stop

Run `python bot.py --list-tiles` once to find your Tile's UUID.
"""

from __future__ import annotations

import asyncio
import html
import logging
import os
import sqlite3
import sys
import time
from dataclasses import dataclass
from datetime import datetime, timezone
from zoneinfo import ZoneInfo

from aiohttp import ClientSession
from pytile import async_login
from telegram import (
    BotCommand,
    BotCommandScopeChat,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    Update,
)
from telegram.constants import ParseMode
from telegram.error import BadRequest, Forbidden, TelegramError
from telegram.ext import (
    Application,
    CallbackQueryHandler,
    CommandHandler,
    ContextTypes,
    filters,
)

try:
    from dotenv import load_dotenv

    load_dotenv()
except ImportError:
    pass

logging.basicConfig(
    format="%(asctime)s %(levelname)s %(name)s: %(message)s", level=logging.INFO
)
logging.getLogger("httpx").setLevel(logging.WARNING)
log = logging.getLogger("tilebot")

# --------------------------------------------------------------------------- #
# Constants
# --------------------------------------------------------------------------- #

# code -> (label, seconds or None for "forever")
DURATIONS: dict[str, tuple[str, int | None]] = {
    "1h": ("1 hour", 3600),
    "8h": ("8 hours", 8 * 3600),
    "24h": ("24 hours", 24 * 3600),
    "48h": ("48 hours", 48 * 3600),
    "1w": ("1 week", 7 * 24 * 3600),
    "forever": ("Forever", None),
}
AUTO_CODES = ("1h", "8h")
DENY_COOLDOWN = 3600  # a denied user can't re-request for 1 hour
TELEGRAM_MAX_LIVE = 86400
TELEGRAM_INDEFINITE_LIVE = 0x7FFFFFFF

SCHEMA = """
CREATE TABLE IF NOT EXISTS access (
    user_id INTEGER PRIMARY KEY, username TEXT, name TEXT,
    expires_at REAL                      -- NULL = forever
);
CREATE TABLE IF NOT EXISTS pending (
    user_id INTEGER PRIMARY KEY, username TEXT, name TEXT
);
CREATE TABLE IF NOT EXISTS sessions (
    user_id INTEGER PRIMARY KEY, chat_id INTEGER,
    loc_msg_id INTEGER, status_msg_id INTEGER,
    lat REAL, lon REAL, acc REAL, status_text TEXT
);
CREATE TABLE IF NOT EXISTS cooldown (user_id INTEGER PRIMARY KEY, until REAL);
CREATE TABLE IF NOT EXISTS settings (key TEXT PRIMARY KEY, value TEXT);
"""


# --------------------------------------------------------------------------- #
# Config / state
# --------------------------------------------------------------------------- #


@dataclass
class Config:
    bot_token: str
    owner_id: int
    tile_email: str
    tile_password: str
    tile_uuid: str | None
    tile_name: str | None
    poll_seconds: int
    max_failures: int
    tz: ZoneInfo
    db_path: str


def load_config(need_telegram: bool = True) -> Config:
    def need(key: str) -> str:
        val = os.environ.get(key)
        if not val:
            sys.exit(f"Missing required environment variable: {key}")
        return val

    return Config(
        bot_token=need("TELEGRAM_BOT_TOKEN") if need_telegram else "",
        owner_id=int(need("OWNER_ID")) if need_telegram else 0,
        tile_email=need("TILE_EMAIL"),
        tile_password=need("TILE_PASSWORD"),
        tile_uuid=os.environ.get("TILE_UUID") or None,
        tile_name=os.environ.get("TILE_NAME") or None,
        poll_seconds=max(15, int(os.environ.get("POLL_SECONDS", "60"))),
        max_failures=max(1, int(os.environ.get("MAX_FAILURES", "3"))),
        tz=ZoneInfo(os.environ.get("TIMEZONE", "Europe/London")),
        db_path=os.environ.get("DB_PATH", "tilebot.db"),
    )


class DB:
    def __init__(self, path: str):
        self.conn = sqlite3.connect(path, check_same_thread=False)
        self.conn.row_factory = sqlite3.Row
        self.conn.executescript(SCHEMA)
        self.conn.commit()

    def q(self, sql: str, args: tuple = ()) -> sqlite3.Cursor:
        cur = self.conn.execute(sql, args)
        self.conn.commit()
        return cur

    # settings
    def get_setting(self, key: str, default: str | None = None) -> str | None:
        row = self.q("SELECT value FROM settings WHERE key=?", (key,)).fetchone()
        return row["value"] if row else default

    def set_setting(self, key: str, value: str) -> None:
        self.q("INSERT OR REPLACE INTO settings VALUES (?, ?)", (key, value))

    # access
    def valid_access(self, user_id: int) -> sqlite3.Row | None:
        return self.q(
            "SELECT * FROM access WHERE user_id=? AND (expires_at IS NULL OR expires_at>?)",
            (user_id, time.time()),
        ).fetchone()

    def all_access(self) -> list[sqlite3.Row]:
        return self.q(
            "SELECT * FROM access WHERE expires_at IS NULL OR expires_at>? "
            "ORDER BY COALESCE(username, name) COLLATE NOCASE",
            (time.time(),),
        ).fetchall()


class TileError(Exception):
    """Any failure talking to the Tile API."""


class TileConfigError(TileError):
    """Misconfiguration (e.g. unknown TILE_UUID) - retrying won't help."""


class TileSource:
    """Wraps pytile: one shared login, one cached fix for all viewers."""

    def __init__(self, cfg: Config):
        self.cfg = cfg
        self.session: ClientSession | None = None
        self.api = None
        self.tile = None
        self.tile_uuid: str | None = None
        self.lock = asyncio.Lock()
        self.last_fix: Fix | None = None
        self.last_fetch = 0.0
        # error tracking
        self.fail_count = 0  # consecutive failed refreshes
        self.paused = False  # True -> polling stopped until /resume
        self.last_reported_error: str | None = None

    async def open(self) -> None:
        self.session = ClientSession()

    async def _login(self) -> None:
        assert self.session is not None
        self.api = await async_login(
            self.cfg.tile_email, self.cfg.tile_password, self.session
        )
        tiles = await self.api.async_get_tiles()
        if self.tile_uuid is None:
            self.tile_uuid = self._pick(tiles)
        if self.tile_uuid not in tiles:
            raise TileError(f"Tile {self.tile_uuid} is no longer on this account.")
        self.tile = tiles[self.tile_uuid]

    async def close(self) -> None:
        if self.session:
            await self.session.close()

    async def _login(self) -> None:
        assert self.session is not None
        self.api = await async_login(
            self.cfg.tile_email, self.cfg.tile_password, self.session
        )
        tiles = await self.api.async_get_tiles()
        if self.tile_uuid is None:
            self.tile_uuid = self._pick(tiles)
        self.tile = tiles[self.tile_uuid]

    def _pick(self, tiles: dict) -> str:
        if self.cfg.tile_uuid:
            if self.cfg.tile_uuid not in tiles:
                raise TileConfigError(
                    f"TILE_UUID {self.cfg.tile_uuid} not found on this account."
                )
            return self.cfg.tile_uuid
        if self.cfg.tile_name:
            for uuid, t in tiles.items():
                if t.name.lower() == self.cfg.tile_name.lower():
                    return uuid
            raise TileConfigError(f"No Tile named '{self.cfg.tile_name}' on this account.")
        if len(tiles) == 1:
            return next(iter(tiles))
        listing = ", ".join(f"{t.name} ({u})" for u, t in tiles.items())
        raise TileConfigError(
            f"Multiple Tiles found; set TILE_UUID or TILE_NAME. Found: {listing}"
        )

    async def refresh(self) -> Fix | None:
        """Fetch a fresh fix. Raises on API failure (after one re-login attempt)."""
        async with self.lock:
            if self.tile is None:
                await self._login()
            try:
                await self.tile.async_update()
            except Exception as exc:  # noqa: BLE001 - unofficial API, be tolerant
                log.warning("Tile update failed (%s); re-logging in", exc)
                await self._login()
                await self.tile.async_update()
            self.last_fetch = time.monotonic()
            fix = self._build_fix()
            if fix:
                self.last_fix = fix
            return self.last_fix

    def _build_fix(self) -> Fix | None:
        t = self.tile
        if t.latitude is None or t.longitude is None:
            return None
        acc = None
        if t.accuracy is not None:
            acc = max(0.0, min(float(t.accuracy), 1500.0))  # Telegram's limit
        return Fix(
            name=t.name,
            lat=float(t.latitude),
            lon=float(t.longitude),
            acc=acc,
            ts=_to_dt(t.last_timestamp),
        )


@dataclass
class Fix:
    name: str
    lat: float
    lon: float
    acc: float | None
    ts: datetime | None


@dataclass
class State:
    cfg: Config
    db: DB
    tile: TileSource


def _to_dt(ts) -> datetime | None:
    """pytile's timestamp type isn't documented; accept datetime or epoch."""
    if ts is None:
        return None
    if isinstance(ts, (int, float)):
        return datetime.fromtimestamp(ts / 1000 if ts > 1e11 else ts, tz=timezone.utc)
    if isinstance(ts, datetime):
        return ts if ts.tzinfo else ts.replace(tzinfo=timezone.utc)
    return None


# --------------------------------------------------------------------------- #
# Small helpers
# --------------------------------------------------------------------------- #


def S(ctx: ContextTypes.DEFAULT_TYPE) -> State:
    return ctx.application.bot_data["state"]


def is_owner(ctx: ContextTypes.DEFAULT_TYPE, user_id: int) -> bool:
    return user_id == S(ctx).cfg.owner_id


def esc(text: str | None) -> str:
    return html.escape(text or "")


def label(username: str | None, name: str | None, user_id: int) -> str:
    if username:
        return f"@{esc(username)}"
    return f"{esc(name) or 'Unknown'} (id {user_id})"


def fmt_remaining(seconds: float) -> str:
    seconds = max(0, int(seconds))
    d, rem = divmod(seconds, 86400)
    h, rem = divmod(rem, 3600)
    m = rem // 60
    parts = []
    if d:
        parts.append(f"{d}d")
    if h:
        parts.append(f"{h}h")
    if m or not parts:
        parts.append(f"{m}m")
    return " ".join(parts[:2])


def fmt_expiry(expires_at: float | None) -> str:
    if expires_at is None:
        return "forever"
    return f"{fmt_remaining(expires_at - time.time())} left"


def live_period_for(remaining: float | None) -> int:
    if remaining is None or remaining > TELEGRAM_MAX_LIVE:
        return TELEGRAM_INDEFINITE_LIVE  # we stop it ourselves on expiry
    return max(60, int(remaining))


def status_text(s: State, fix: Fix, expires_at: float | None, forever: bool) -> str:
    lines = [f"📍 <b>{esc(fix.name)}</b>"]
    if fix.ts:
        lines.append(f"Last seen: {fix.ts.astimezone(s.cfg.tz):%b %d, %H:%M %Z}")
    if fix.acc is not None:
        lines.append(f"Accuracy: ±{int(fix.acc)} m")
    if forever:
        lines.append("Sharing: no end date")
    elif expires_at:
        end = datetime.fromtimestamp(expires_at, tz=s.cfg.tz)
        lines.append(f"Sharing ends: {end:%b %d, %H:%M %Z}")
    lines.append(
        f'<a href="https://maps.google.com/?q={fix.lat},{fix.lon}">Open in Maps</a>'
    )
    return "\n".join(lines)


async def notify(bot, chat_id: int, text: str, **kwargs) -> bool:
    try:
        await bot.send_message(
            chat_id,
            text,
            parse_mode=ParseMode.HTML,
            disable_web_page_preview=True,
            **kwargs,
        )
        return True
    except TelegramError as exc:
        log.warning("Could not message %s: %s", chat_id, exc)
        return False


def grant_keyboard(uid: int) -> InlineKeyboardMarkup:
    def b(code: str) -> InlineKeyboardButton:
        return InlineKeyboardButton(DURATIONS[code][0], callback_data=f"g:{uid}:{code}")

    return InlineKeyboardMarkup(
        [
            [b("1h"), b("8h")],
            [b("24h"), b("48h")],
            [b("1w"), b("forever")],
            [InlineKeyboardButton("❌ Deny", callback_data=f"g:{uid}:deny")],
        ]
    )


# --------------------------------------------------------------------------- #
# Access + session management
# --------------------------------------------------------------------------- #


def grant(s: State, uid: int, username: str | None, name: str | None, code: str):
    seconds = DURATIONS[code][1]
    expires = None if seconds is None else time.time() + seconds
    s.db.q(
        "INSERT OR REPLACE INTO access VALUES (?, ?, ?, ?)",
        (uid, username, name, expires),
    )
    s.db.q("DELETE FROM pending WHERE user_id=?", (uid,))


async def stop_session(bot, s: State, uid: int) -> None:
    sess = s.db.q("SELECT * FROM sessions WHERE user_id=?", (uid,)).fetchone()
    if not sess:
        return
    try:
        await bot.stop_message_live_location(
            chat_id=sess["chat_id"], message_id=sess["loc_msg_id"]
        )
    except TelegramError:
        pass  # already stopped / deleted
    s.db.q("DELETE FROM sessions WHERE user_id=?", (uid,))


async def revoke_user(bot, s: State, uid: int, user_message: str):
    row = s.db.q("SELECT * FROM access WHERE user_id=?", (uid,)).fetchone()
    s.db.q("DELETE FROM access WHERE user_id=?", (uid,))
    await stop_session(bot, s, uid)
    if row:
        await notify(bot, uid, user_message)
    return row


# --------------------------------------------------------------------------- #
# Tile error handling: report once, retry a few times, then pause polling
# --------------------------------------------------------------------------- #


async def safe_refresh(bot, s: State) -> Fix | None:
    """Refresh the tile; on failure, record + report it instead of raising."""
    try:
        fix = await s.tile.refresh()
    except Exception as exc:  # noqa: BLE001
        await on_tile_failure(bot, s, exc)
        return None
    await on_tile_success(bot, s)
    return fix


async def safe_get(bot, s: State, max_age: float = 20.0) -> Fix | None:
    t = s.tile
    if t.last_fix and time.monotonic() - t.last_fetch < max_age:
        return t.last_fix
    return await safe_refresh(bot, s)


async def on_tile_failure(bot, s: State, exc: Exception) -> None:
    t = s.tile
    t.fail_count += 1
    desc = f"{type(exc).__name__}: {exc}"[:500]
    limit = s.cfg.max_failures
    log.error("Tile failure %d/%d: %s", t.fail_count, limit, desc, exc_info=exc)
    fatal = isinstance(exc, TileConfigError)

    # Only message the owner when the error text changes (no repeats every poll).
    if desc != t.last_reported_error:
        t.last_reported_error = desc
        hint = (
            ""
            if fatal
            else f"\nI'll keep retrying; after {limit} failures in a row I'll pause polling."
        )
        await notify(
            bot,
            s.cfg.owner_id,
            f"⚠️ <b>Tile API error</b>\n<pre>{esc(desc)}</pre>{hint}",
        )

    if (fatal or t.fail_count >= limit) and not t.paused:
        t.paused = True
        await notify(
            bot,
            s.cfg.owner_id,
            "⛔ <b>Tile polling paused</b> – the error keeps occurring.\n"
            "Once it's fixed (credentials, Tile API change, network…), send /resume.",
        )
        await mark_sessions_paused(bot, s)


async def on_tile_success(bot, s: State) -> None:
    t = s.tile
    if t.last_reported_error:
        await notify(bot, s.cfg.owner_id, "✅ Tile API is working again.")
    t.fail_count = 0
    t.last_reported_error = None


async def mark_sessions_paused(bot, s: State) -> None:
    """Tell active viewers their live location is no longer updating."""
    for sess in s.db.q("SELECT * FROM sessions").fetchall():
        text = (sess["status_text"] or "") + "\n⚠️ Updates paused – tracker unavailable"
        try:
            await bot.edit_message_text(
                chat_id=sess["chat_id"],
                message_id=sess["status_msg_id"],
                text=text,
                parse_mode=ParseMode.HTML,
                disable_web_page_preview=True,
            )
        except TelegramError:
            continue
        s.db.q("UPDATE sessions SET status_text=? WHERE user_id=?", (text, sess["user_id"]))


# --------------------------------------------------------------------------- #
# Commands: everyone
# --------------------------------------------------------------------------- #


async def cmd_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    if is_owner(ctx, update.effective_user.id):
        text = (
            "👋 Hi! You're the owner.\n\n"
            "/location – see the tile's live location\n"
            "/users – who has access\n"
            "/revoke – remove someone's access\n"
            "/auto – auto-approve incoming requests (1h / 8h)\n"
            "/resume – retry Tile polling after an error\n\n"
            "Incoming requests show up here with duration buttons."
        )
    else:
        text = (
            "👋 This bot shares the location of a Tile tracker.\n\n"
            "/request – ask for access\n"
            "/location – see the live location (once approved)\n"
            "/stop – stop the live location"
        )
    await update.message.reply_text(text)


async def cmd_request(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    s, user = S(ctx), update.effective_user
    if is_owner(ctx, user.id):
        await update.message.reply_text("You're the owner – just use /location.")
        return

    row = s.db.valid_access(user.id)
    if row:
        await update.message.reply_text(
            f"You already have access ({fmt_expiry(row['expires_at'])}). "
            "Send /location to see it."
        )
        return
    if s.db.q("SELECT 1 FROM pending WHERE user_id=?", (user.id,)).fetchone():
        await update.message.reply_text("Your request is already pending. Hang tight!")
        return
    cd = s.db.q("SELECT until FROM cooldown WHERE user_id=?", (user.id,)).fetchone()
    if cd and cd["until"] > time.time():
        await update.message.reply_text(
            f"Please wait {fmt_remaining(cd['until'] - time.time())} before requesting again."
        )
        return

    who = label(user.username, user.full_name, user.id)
    auto = s.db.get_setting("auto", "off")

    if auto in AUTO_CODES:
        grant(s, user.id, user.username, user.full_name, auto)
        dur = DURATIONS[auto][0]
        await update.message.reply_text(
            f"✅ Access granted for {dur}. Send /location to see it."
        )
        await notify(
            ctx.bot,
            s.cfg.owner_id,
            f"🤖 Auto-approved {who} for {dur}.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("🚫 Revoke", callback_data=f"r:{user.id}")]]
            ),
        )
        return

    s.db.q(
        "INSERT OR REPLACE INTO pending VALUES (?, ?, ?)",
        (user.id, user.username, user.full_name),
    )
    ok = await notify(
        ctx.bot,
        s.cfg.owner_id,
        f"🔔 <b>Access request</b> from {who}\nHow long should they have access?",
        reply_markup=grant_keyboard(user.id),
    )
    if ok:
        await update.message.reply_text("📨 Request sent. You'll be notified once it's answered.")
    else:
        s.db.q("DELETE FROM pending WHERE user_id=?", (user.id,))
        await update.message.reply_text(
            "Sorry, I couldn't reach the owner right now. Try again later."
        )


async def cmd_location(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    s, user, chat = S(ctx), update.effective_user, update.effective_chat
    owner = is_owner(ctx, user.id)
    row = None if owner else s.db.valid_access(user.id)
    if not owner and not row:
        await update.message.reply_text("You don't have access. Use /request to ask.")
        return
    if row and (row["username"] != user.username or row["name"] != user.full_name):
        s.db.q(
            "UPDATE access SET username=?, name=? WHERE user_id=?",
            (user.username, user.full_name, user.id),
        )

    if s.tile.paused:
        await update.message.reply_text(
            "⚠️ Tile polling is paused after errors. Use /resume to retry."
            if owner
            else "⚠️ The tracker is temporarily unavailable. The owner has been notified."
        )
        return
    fix = await safe_get(ctx.bot, s, max_age=20)
    if fix is None:
        await update.message.reply_text(
            "I couldn't get a location for the tile right now. Try again shortly."
        )
        return

    expires_at = None if owner else row["expires_at"]
    remaining = None if expires_at is None else expires_at - time.time()

    await stop_session(ctx.bot, s, user.id)  # replace any existing live message
    loc_msg = await ctx.bot.send_location(
        chat_id=chat.id,
        latitude=fix.lat,
        longitude=fix.lon,
        horizontal_accuracy=fix.acc,
        live_period=live_period_for(remaining),
    )
    text = status_text(s, fix, expires_at, expires_at is None)
    status_msg = await ctx.bot.send_message(
        chat.id, text, parse_mode=ParseMode.HTML, disable_web_page_preview=True
    )
    s.db.q(
        "INSERT OR REPLACE INTO sessions VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
        (
            user.id,
            chat.id,
            loc_msg.message_id,
            status_msg.message_id,
            fix.lat,
            fix.lon,
            fix.acc,
            text,
        ),
    )


async def cmd_stop(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    await stop_session(ctx.bot, S(ctx), update.effective_user.id)
    await update.message.reply_text("⏹ Stopped. Send /location to start again.")


# --------------------------------------------------------------------------- #
# Commands: owner only
# --------------------------------------------------------------------------- #


async def cmd_users(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    s = S(ctx)
    rows = s.db.all_access()
    lines = ["<b>Users with access</b>"]
    if rows:
        for r in rows:
            lines.append(
                f"• {label(r['username'], r['name'], r['user_id'])} — "
                f"{fmt_expiry(r['expires_at'])}"
            )
    else:
        lines.append("<i>Nobody yet.</i>")

    pending = s.db.q("SELECT * FROM pending").fetchall()
    if pending:
        lines.append("\n<b>Pending requests</b>")
        for r in pending:
            lines.append(f"• {label(r['username'], r['name'], r['user_id'])}")

    auto = s.db.get_setting("auto", "off")
    lines.append(
        f"\nAuto-approve: <b>{DURATIONS[auto][0] if auto in AUTO_CODES else 'off'}</b>"
    )
    lines.append(
        "Tile polling: <b>paused</b> (use /resume)" if s.tile.paused else "Tile polling: <b>active</b>"
    )
    await update.message.reply_text("\n".join(lines), parse_mode=ParseMode.HTML)


async def cmd_revoke(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    s = S(ctx)
    rows = s.db.all_access()
    if not rows:
        await update.message.reply_text("Nobody has access right now.")
        return

    if ctx.args:  # /revoke @username
        target = ctx.args[0].lstrip("@").lower()
        match = [r for r in rows if (r["username"] or "").lower() == target]
        if not match:
            await update.message.reply_text(f"No active user @{target}. Try /revoke.")
            return
        r = match[0]
        await revoke_user(ctx.bot, s, r["user_id"], "🚫 Your access to the tile location was revoked.")
        await update.message.reply_text(
            f"🚫 Revoked {label(r['username'], r['name'], r['user_id'])}.",
            parse_mode=ParseMode.HTML,
        )
        return

    buttons = [
        [
            InlineKeyboardButton(
                f"🚫 {('@' + r['username']) if r['username'] else (r['name'] or r['user_id'])}"
                f" ({fmt_expiry(r['expires_at'])})",
                callback_data=f"r:{r['user_id']}",
            )
        ]
        for r in rows
    ]
    await update.message.reply_text(
        "Whose access do you want to revoke?", reply_markup=InlineKeyboardMarkup(buttons)
    )


def auto_keyboard(current: str) -> InlineKeyboardMarkup:
    def b(code: str, text: str) -> InlineKeyboardButton:
        mark = "✓ " if code == current else ""
        return InlineKeyboardButton(mark + text, callback_data=f"a:{code}")

    return InlineKeyboardMarkup(
        [[b("off", "Off"), b("1h", "1 hour"), b("8h", "8 hours")]]
    )


def auto_text(current: str) -> str:
    state = DURATIONS[current][0] if current in AUTO_CODES else "off"
    return f"Auto-approve is <b>{state}</b>.\nIncoming requests are granted automatically for the chosen duration."


async def cmd_auto(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    current = S(ctx).db.get_setting("auto", "off")
    await update.message.reply_text(
        auto_text(current), parse_mode=ParseMode.HTML, reply_markup=auto_keyboard(current)
    )


async def cmd_resume(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    s = S(ctx)
    t = s.tile
    t.paused = False
    t.fail_count = 0
    t.last_reported_error = None  # so a still-failing error is shown again
    await update.message.reply_text("🔄 Retrying the Tile API…")
    fix = await safe_refresh(ctx.bot, s)
    if t.fail_count:
        t.paused = True
        await update.message.reply_text(
            "Still failing – polling stays paused. Fix the issue, then /resume again."
        )
    else:
        extra = f" Latest fix: {fix.lat:.5f}, {fix.lon:.5f}." if fix else ""
        await update.message.reply_text(f"✅ Tile polling resumed.{extra}")


# --------------------------------------------------------------------------- #
# Inline-button callbacks (owner only)
# --------------------------------------------------------------------------- #


async def on_grant(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    q, s = update.callback_query, S(ctx)
    if not is_owner(ctx, q.from_user.id):
        await q.answer("Not allowed.", show_alert=True)
        return
    await q.answer()
    _, uid_s, code = q.data.split(":")
    uid = int(uid_s)

    row = s.db.q("SELECT * FROM pending WHERE user_id=?", (uid,)).fetchone()
    if not row:
        await q.edit_message_text("This request is no longer pending.")
        return
    who = label(row["username"], row["name"], uid)

    if code == "deny":
        s.db.q("DELETE FROM pending WHERE user_id=?", (uid,))
        s.db.q(
            "INSERT OR REPLACE INTO cooldown VALUES (?, ?)",
            (uid, time.time() + DENY_COOLDOWN),
        )
        await q.edit_message_text(f"❌ Denied {who}.", parse_mode=ParseMode.HTML)
        await notify(ctx.bot, uid, "Your access request was declined.")
        return

    grant(s, uid, row["username"], row["name"], code)
    dur = DURATIONS[code][0]
    await q.edit_message_text(
        f"✅ {who} has access: {dur}.",
        parse_mode=ParseMode.HTML,
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("🚫 Revoke", callback_data=f"r:{uid}")]]
        ),
    )
    await notify(
        ctx.bot,
        uid,
        f"✅ Your request was approved ({dur}). Send /location to see it.",
    )


async def on_revoke(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    q, s = update.callback_query, S(ctx)
    if not is_owner(ctx, q.from_user.id):
        await q.answer("Not allowed.", show_alert=True)
        return
    await q.answer()
    uid = int(q.data.split(":")[1])
    row = await revoke_user(
        ctx.bot, s, uid, "🚫 Your access to the tile location was revoked."
    )
    if row:
        text = f"🚫 Revoked {label(row['username'], row['name'], uid)}."
    else:
        text = "That user no longer has access."
    await q.edit_message_text(text, parse_mode=ParseMode.HTML)


async def on_auto(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    q, s = update.callback_query, S(ctx)
    if not is_owner(ctx, q.from_user.id):
        await q.answer("Not allowed.", show_alert=True)
        return
    code = q.data.split(":")[1]
    if code != "off" and code not in AUTO_CODES:
        await q.answer()
        return
    s.db.set_setting("auto", code)
    await q.answer("Saved")
    try:
        await q.edit_message_text(
            auto_text(code), parse_mode=ParseMode.HTML, reply_markup=auto_keyboard(code)
        )
    except BadRequest:
        pass  # unchanged


# --------------------------------------------------------------------------- #
# Background jobs
# --------------------------------------------------------------------------- #


async def expiry_tick(ctx: ContextTypes.DEFAULT_TYPE) -> None:
    s = S(ctx)
    expired = s.db.q(
        "SELECT * FROM access WHERE expires_at IS NOT NULL AND expires_at<=?",
        (time.time(),),
    ).fetchall()
    for r in expired:
        await revoke_user(
            ctx.bot,
            s,
            r["user_id"],
            "⌛ Your access to the tile location has expired. Use /request to ask again.",
        )
        log.info("Access expired for %s", r["user_id"])


async def location_tick(ctx: ContextTypes.DEFAULT_TYPE) -> None:
    s = S(ctx)
    sessions = s.db.q("SELECT * FROM sessions").fetchall()
    if not sessions:
        return  # nobody watching -> don't poll Tile's API
    if s.tile.paused:
        return  # waiting for the owner to /resume
    fix = await safe_refresh(ctx.bot, s)
    if fix is None:
        return
    for sess in sessions:
        await push_update(ctx.bot, s, sess, fix)


async def push_update(bot, s: State, sess: sqlite3.Row, fix: Fix) -> None:
    uid = sess["user_id"]
    moved = (sess["lat"], sess["lon"], sess["acc"]) != (fix.lat, fix.lon, fix.acc)
    if moved:
        try:
            await bot.edit_message_live_location(
                chat_id=sess["chat_id"],
                message_id=sess["loc_msg_id"],
                latitude=fix.lat,
                longitude=fix.lon,
                horizontal_accuracy=fix.acc,
            )
        except BadRequest as exc:
            if "not modified" not in str(exc).lower():
                # live period ended or message deleted
                s.db.q("DELETE FROM sessions WHERE user_id=?", (uid,))
                await notify(bot, sess["chat_id"], "⏹ Live location ended. Send /location to restart it.")
                return
        except Forbidden:
            s.db.q("DELETE FROM sessions WHERE user_id=?", (uid,))
            return
        except TelegramError as exc:
            log.warning("Live location edit failed for %s: %s", uid, exc)
            return

    owner = uid == s.cfg.owner_id
    access = None if owner else s.db.valid_access(uid)
    expires_at = access["expires_at"] if access else None
    text = status_text(s, fix, expires_at, owner or (access is not None and expires_at is None))
    if text != sess["status_text"]:
        try:
            await bot.edit_message_text(
                chat_id=sess["chat_id"],
                message_id=sess["status_msg_id"],
                text=text,
                parse_mode=ParseMode.HTML,
                disable_web_page_preview=True,
            )
        except BadRequest as exc:
            if "not modified" not in str(exc).lower():
                log.warning("Status edit failed for %s: %s", uid, exc)
        except TelegramError as exc:
            log.warning("Status edit failed for %s: %s", uid, exc)

    s.db.q(
        "UPDATE sessions SET lat=?, lon=?, acc=?, status_text=? WHERE user_id=?",
        (fix.lat, fix.lon, fix.acc, text, uid),
    )


# --------------------------------------------------------------------------- #
# App wiring
# --------------------------------------------------------------------------- #


async def post_init(app: Application) -> None:
    s: State = app.bot_data["state"]
    await s.tile.open()
    fix = await safe_refresh(app.bot, s)
    if fix:
        log.info(
            "Tile '%s' at %.5f,%.5f (raw last_timestamp=%r)",
            fix.name,
            fix.lat,
            fix.lon,
            s.tile.tile.last_timestamp,
        )
    elif not s.tile.fail_count:
        log.warning("Tile has no location yet.")

    everyone = [
        BotCommand("request", "Ask for access to the tile's location"),
        BotCommand("location", "Show the live location"),
        BotCommand("stop", "Stop the live location"),
    ]
    owner_cmds = everyone + [
        BotCommand("users", "List users with access"),
        BotCommand("revoke", "Revoke a user's access"),
        BotCommand("auto", "Configure auto-approve"),
        BotCommand("resume", "Resume Tile polling after an error"),
    ]
    await app.bot.set_my_commands(everyone)
    try:
        await app.bot.set_my_commands(
            owner_cmds, scope=BotCommandScopeChat(s.cfg.owner_id)
        )
    except TelegramError:
        log.info("Owner hasn't opened the bot yet; send /start to it from your account.")


async def post_shutdown(app: Application) -> None:
    await app.bot_data["state"].tile.close()


def build_app(cfg: Config) -> Application:
    app = (
        Application.builder()
        .token(cfg.bot_token)
        .post_init(post_init)
        .post_shutdown(post_shutdown)
        .build()
    )
    app.bot_data["state"] = State(cfg=cfg, db=DB(cfg.db_path), tile=TileSource(cfg))

    private = filters.ChatType.PRIVATE
    owner_only = private & filters.User(user_id=cfg.owner_id)

    app.add_handler(CommandHandler(["start", "help"], cmd_start, filters=private))
    app.add_handler(CommandHandler("request", cmd_request, filters=private))
    app.add_handler(CommandHandler("location", cmd_location, filters=private))
    app.add_handler(CommandHandler("stop", cmd_stop, filters=private))
    app.add_handler(CommandHandler("users", cmd_users, filters=owner_only))
    app.add_handler(CommandHandler("revoke", cmd_revoke, filters=owner_only))
    app.add_handler(CommandHandler("auto", cmd_auto, filters=owner_only))
    app.add_handler(CommandHandler("resume", cmd_resume, filters=owner_only))

    app.add_handler(CallbackQueryHandler(on_grant, pattern=r"^g:\d+:\w+$"))
    app.add_handler(CallbackQueryHandler(on_revoke, pattern=r"^r:\d+$"))
    app.add_handler(CallbackQueryHandler(on_auto, pattern=r"^a:\w+$"))

    app.job_queue.run_repeating(expiry_tick, interval=20, first=5)
    app.job_queue.run_repeating(location_tick, interval=cfg.poll_seconds, first=15)
    return app


async def list_tiles() -> None:
    cfg = load_config(need_telegram=False)
    async with ClientSession() as session:
        api = await async_login(cfg.tile_email, cfg.tile_password, session)
        for uuid, t in (await api.async_get_tiles()).items():
            print(f"{t.name!r:30} kind={t.kind:6} uuid={uuid}")


def main() -> None:
    if "--list-tiles" in sys.argv:
        asyncio.run(list_tiles())
        return
    build_app(load_config()).run_polling(allowed_updates=Update.ALL_TYPES)


if __name__ == "__main__":
    main()
