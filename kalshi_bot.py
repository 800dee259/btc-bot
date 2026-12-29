#!/usr/bin/env python3
"""
Kalshi 15-minute Bitcoin (KXBTC15M) bot, v3: trades only when it has PROVEN it beats the market.

Why v3
  v2 sent lots of alerts (open calls, scalps, end calls) from a model that had never been shown
  to beat Kalshi's own prices. v3 removes the noise and changes three things:
    1. Settlement-aware model. Kalshi settles on a 60-second average. Late in the window part of
       that average is already known; v3 uses the real recorded prices for it, then models only
       the remaining uncertainty.
    2. Own volatility from live ticks (last 5 and 15 minutes, takes the larger), not stale candles.
    3. A PROOF GATE. Every would-be trade is tracked on paper through settlement with fees.
       --live only sends real orders while the paper record is positive AND statistically
       better than zero AND the model beats the market's own price (Brier). Otherwise it
       keeps paper-trading and sends nothing.

  Scalp signals (added): repeated ENTER alerts for the low-% side across most of the window,
  plus a regular pulse update. Alerts only, no orders.

Modes
  python kalshi_bot_v3.py            DRY RUN / paper (no orders)
  python kalshi_bot_v3.py --demo     orders to Kalshi DEMO (fake money, gate ignored)
  python kalshi_bot_v3.py --live     real orders, but only while the gate is open
  python kalshi_bot_v3.py --stats    print the paper record and gate status, then exit

Setup
  pip install cryptography
  KALSHI_KEY_ID, KALSHI_KEY_PATH (or KALSHI_PRIVATE_KEY), optional TELEGRAM_TOKEN / TELEGRAM_CHAT_ID

Check the settlement rules of the market on Kalshi and set SETTLE_AVG_SECS to match.
NOT financial advice. Most traders in these markets lose money.
"""
import argparse
import base64
import http.client
import json
import math
import os
import queue
import socket
import statistics
import threading
import time
import urllib.parse
import urllib.request
import uuid
from collections import deque
from datetime import datetime, timezone

PROD = "https://external-api.kalshi.com/trade-api/v2"
DEMO = "https://external-api.demo.kalshi.co/trade-api/v2"
SERIES = "KXBTC15M"
LABEL = "BTC"

SPOT_SOURCES = {
    "coinbase": ("api.exchange.coinbase.com", "/products/BTC-USD/ticker", lambda d: float(d["price"])),
    "kraken": ("api.kraken.com", "/0/public/Ticker?pair=XBTUSD",
               lambda d: float(next(iter(d["result"].values()))["c"][0])),
    "bitstamp": ("www.bitstamp.net", "/api/v2/ticker/btcusd/", lambda d: float(d["last"])),
    "gemini": ("api.gemini.com", "/v1/pubticker/btcusd", lambda d: float(d["last"])),
}
FEED_GAP = {"coinbase": 0.25, "kraken": 1.0, "bitstamp": 0.5, "gemini": 1.0}

# ---- settings ----
STAKE_USD = 5.0
SETTLE_AVG_SECS = 60        # VERIFY on Kalshi: seconds averaged at settlement (0 = single price)
MIN_SECS = 15
MAX_SECS = int(os.environ.get("CALL_START_SECS", "240"))   # main call window opens with this many seconds left (default 4 min). Try 180 or 120 to call later; compare the records
# (MAX_SECS = only trade late, when the settlement average is mostly determined)
MIN_EDGE = 0.05             # blended edge after fee must beat this
MAX_EDGE = 0.25             # larger "edges" are almost always bad data
MIN_PRICE, MAX_PRICE = 0.10, 0.92
MAX_SPREAD = 0.06
MARKET_WEIGHT = 0.5         # final probability = (1-w)*model + w*market mid; shrinks model overconfidence
VOL_MULT = 1.15             # inflate volatility a bit: overconfidence is what loses money
BASIS_FRAC = 0.0001         # allowance for our spot differing from Kalshi's reference index
MAX_SOURCE_DISAGREE = 0.0015
FEE_RATE = 0.07             # taker fee ~ FEE_RATE*p*(1-p) per contract; verify on Kalshi
POLL_SECS = 0.1
QUOTE_GAP, BOUNDARY_GAP, BOUNDARY_SECS = 0.3, 0.1, 3
QUOTE_MAX_AGE, FEED_MAX_AGE, REQUEST_TIMEOUT = 2.0, 3.0, 4
MAX_TRADES_PER_DAY = 20
MAX_DAILY_LOSS_USD = 20.0
MAX_ATTEMPTS, RETRY_SECS = 3, 5
BALANCE_REFRESH_SECS = 15
# proof gate
GATE_MIN_TRADES = 100       # paper/real trades needed before real money is allowed
GATE_MIN_MEAN = 0.01        # average profit per contract (after fees) must exceed this...
GATE_Z = 1.0                # ...and stay positive even one standard error lower
CALIB_LOG = "kalshi_v3_log.jsonl"
STATE_FILE = "kalshi_v3_state.json"
HEARTBEAT_SECS = 3600
CLOSED_STATES = {"closed", "settled", "finalized", "determined", "inactive"}

# ---- scalp signals (low-% side) ----
SCALP_MIN_PRICE = 0.15   # never scalp a side this cheap or cheaper (no 1c-10c lottery tickets)
SCALP_MAX_PRICE = 0.35   # ...and at most this (the "low percentage" side)
SCALP_MIN_SECS = 300     # no scalp entries in the last 5 min: too little time for a swing
SCALP_MAX_SECS = 840     # start signaling about 1 minute into the window
SCALP_MIN_EDGE = 0.05    # model win chance must beat price + fee by this
SCALP_COOLDOWN = 20      # seconds between ENTER alerts per window
SCALP_TARGET = 0.10      # take-profit: exit when price is 10c above entry
PULSE_SECS = 30          # status update interval when there's no entry
SURGE_MOVE = 0.35        # market price jump (35 points) from early in the window = "unexpected surge"
SCALP_MAX_SPREAD = 0.03  # bid/ask gap must be tight so you can actually get out
DECIDED_PRICE = 0.88     # if either side is priced 88%+ the round is decided: no scalps
VERDICT_MIN_EDGE = 0.05  # VALUE call: BTC model must beat Kalshi's price by this much after fees
VALUE_MIN_SECS = 90      # no VALUE alerts with under 1.5 min left
VALUE_MIN_PRICE, VALUE_MAX_PRICE = 0.15, 0.85   # never call value on a side priced outside this range
VALUE_COOLDOWN = 90      # secs between VALUE alerts for the same side
SWING_WINDOW = 180       # swing proof: look at the last 3 minutes of this side's price
SWING_MIN_MOVE = 0.04    # a swing = a move of at least 4 points one way, then back
SWING_MIN_REVERSALS = 2  # needs at least 2 reversals, and the price must have been at the exit level recently
SCALP_STOP = 0.08        # CUT alert if the exit price falls this far below entry
FLIP_WARN_PEAK_DROP = 0.05  # FLIP WARNING if your side falls 5c from its high since entry...
FLIP_WARN_FAST_DROP = 0.05  # ...or falls 5c in under 30s (a sudden flip)
FLIP_FAST_SECS = 30
HOLD_SECS = 45           # how often to send HOLD updates while a scalp is open
END_WARN_SECS = 45       # warn this many secs before the window ends if a scalp is still open
# market regime (choppy vs steady one-sided), measured on the Kalshi price
REGIME_WINDOW = 120      # look at the last 2 minutes
REGIME_STEP = 5          # sample the price every 5s
CHOP_MIN_PATH = 0.15     # price must have travelled at least 15 points...
CHOP_MAX_ER = 0.35       # ...while making little net progress = CHOPPY
TREND_MIN_NET = 0.10     # net move of at least 10 points...
TREND_MIN_ER = 0.55      # ...mostly in one direction = STEADY ONE-SIDED
OPEN_CALL_WINDOW = 45     # send the opening call within the first 45s of a window
WINDOW_SECS = 900         # length of a window (15 minutes)
SURGE_START_SECS = 600   # only measure the surge against prices seen with more than this many secs left
# ---- unexpected SNIPE: Kalshi's price jumps by more than BTC's move can explain, leaving one side underpriced ----
SNIPE_MIN_SECS, SNIPE_MAX_SECS = 150, 780   # only snipe with 2.5 to 13 min left
SNIPE_LOOKBACK = 20      # compare the Kalshi price now with ~20 seconds ago
SNIPE_MOVE_MIN = 0.05    # the Kalshi price must have moved 5+ points MORE than the BTC model says it should
SNIPE_MIN_EDGE = 0.10    # the cheap side must be underpriced by 10+ points after fees (raw BTC model)
SNIPE_MAX_EDGE = 0.35    # a bigger "edge" is almost always bad data: no snipe
SNIPE_CONFIRM_SECS = float(os.environ.get("SNIPE_CONFIRM_SECS", "1.0"))  # mispricing must persist this long before the alert goes out (was 3.0, then 2.0; lower = faster alerts but more false snipes)
SNIPE_WAIT_STILL = os.environ.get("SNIPE_WAIT_STILL", "0") == "1"   # 1 = a snipe also waits for the price to stop running (slower; the MAX price already guards against chasing)
FAST_PAY_SECS = 10       # a snipe that reaches its target this soon after its alert is too fast for most people to catch by hand
SNIPE_MIN_PRICE, SNIPE_MAX_PRICE = 0.10, 0.90
SNIPE_MAX_SPREAD = 0.04  # bid/ask gap must be tight so you can actually get out
SNIPE_COOLDOWN = 60      # seconds between snipes in one window
SNIPE_MAX_PER_WINDOW = 2
SNIPE_STOP = 0.08        # PAID/EXIT alert if the exit price falls this far under entry
SNIPE_STOP_FAIR = 0.50   # the price-drop stop only fires if the BTC model ALSO no longer backs the side (fair under this)
SNIPE_HARD_STOP = 0.20   # ...unless the exit price has fallen this far under the entry sell price: then stop regardless
SNIPE_STOP_CONFIRM = 2.0 # ...and stays that low this many seconds (a one-tick dip doesn't count). A drop of 2x the stop is immediate.
SNIPE_CHASE_MAX = 0.03   # buy limit = alert price + this; if the ask is already above it, skip the snipe
# ---- "sweet spot" filter: no call while the price is running ----
ALERT_RUN_SECS = 6.0     # look at how far this side's ask moved over the last this-many seconds...
ALERT_RUN_MAX = 0.05     # ...and if it moved this much (up OR down), the price is running: followers would arrive late
ALERT_RUN_WAIT = 8.0     # a snipe waits this long for the price to settle, then is dropped
CALL_WAIT_STILL = os.environ.get("CALL_WAIT_STILL", "1") != "0"   # main call waits for the price to settle (0 = old behavior)
CALL_FORCE_SECS = 150    # ...but is sent anyway once this few seconds are left, so every round still gets a call
CALL_CHASE_MAX = 0.03    # main call shows a max price = call price + this
# ---- optional AUTO-TRADING of snipes on YOUR Kalshi account ----
# Only runs when the bot is started with --demo (fake money) or --live (real money). A plain dry run never places orders.
# Turn it off without touching code: set AUTO_SNIPE=0. Alerts to the group are unchanged either way.
AUTO_SNIPE = os.environ.get("AUTO_SNIPE", "1") != "0"
AUTO_SNIPE_STAKE_USD = float(os.environ.get("AUTO_SNIPE_STAKE_USD", "0.30"))      # max spend per snipe
AUTO_SNIPE_MAX_LOSS_USD = float(os.environ.get("AUTO_SNIPE_MAX_LOSS_USD", "2.00"))  # stop auto-buying after losing this much today
AUTO_EXIT_SLIP = 0.03    # when auto-selling, accept up to this much worse than the current quote so the sale actually fills
AUTO_EXIT_TRIES = 3      # sell attempts before telling you to finish by hand
SNIPE_FAKE_FAIR = 0.50   # if the model's chance for your side dips under this (other side ahead), say FAKE + HOLD...
SNIPE_FAKE_CONFIRM = 2.0 # ...once it has stayed there this many seconds
SNIPE_FAKE_RESET = 0.05  # re-arm the FAKE/HOLD alert once your side is back above SNIPE_FAKE_FAIR + this
SNIPE_FLIP_FAIR = 0.30   # REVERSED (real exit) alert only if the model's chance for your side drops under this...
SNIPE_FLIP_CONFIRM = 3.0 # ...and stays there this many seconds
SNIPE_LATE_SECS = 180    # in the last 3 minutes there is no time to recover: no HOLD alerts, and exits come sooner
SNIPE_LATE_FLIP_FAIR = 0.45     # late window: REVERSED if the model gives your side under this...
SNIPE_LATE_FLIP_CONFIRM = 2.0   # ...for this many seconds
SNIPE_TIME_CHECK = 90    # with this many secs left, say whether your snipe side is still on the right side
SNIPE_CAPTURE = 0.6      # PAID target: the price has closed 60% of the gap between your entry and the model's fair value
SNIPE_PROOF_N = 100
SIMPLE_ALERTS = os.environ.get("SIMPLE_ALERTS", "1") != "0"   # 1 = Telegram gets ONE main call + snipes only      # snipes needed before the record means anything


def stamp():
    return datetime.now().strftime("%H:%M:%S")


def mins(secs):
    """Time left as minutes, e.g. 12.5 min."""
    return f"{max(secs, 0) / 60:.1f} min"


def parse_time(s):
    return datetime.fromisoformat(s.replace("Z", "+00:00"))


# ---------- HTTP with kept-alive connections ----------
class _Conn(http.client.HTTPSConnection):
    def connect(self):
        super().connect()
        try:
            self.sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        except OSError:
            pass


_tls = threading.local()


def _conn(host):
    conns = getattr(_tls, "conns", None)
    if conns is None:
        conns = _tls.conns = {}
    if host not in conns:
        conns[host] = _Conn(host, timeout=REQUEST_TIMEOUT)
    return conns[host]


def _drop(host):
    c = getattr(_tls, "conns", {}).pop(host, None)
    if c is not None:
        try:
            c.close()
        except Exception:
            pass


def request(host, method, path, headers=None, body=None):
    hdrs = {"User-Agent": "kalshi-bot/3.0", "Accept": "application/json"}
    if headers:
        hdrs.update(headers)
    for attempt in (0, 1):
        try:
            c = _conn(host)
            c.request(method, path, body=body, headers=hdrs)
            r = c.getresponse()
            data = r.read()
        except (http.client.HTTPException, OSError):
            _drop(host)
            if attempt:
                raise
            continue
        if r.status >= 400:
            raise RuntimeError(f"{method} {path} -> HTTP {r.status}: {data.decode(errors='replace')[:300]}")
        return json.loads(data) if data else {}


# ---------- Kalshi API ----------
class Kalshi:
    def __init__(self, base, key_id=None, key_path=None):
        u = urllib.parse.urlparse(base)
        self.host, self.prefix = u.netloc, u.path
        self.key_id, self.key = key_id, None
        if key_id and key_path:
            from cryptography.hazmat.primitives import serialization
            with open(key_path, "rb") as f:
                self.key = serialization.load_pem_private_key(f.read(), password=None)

    def _sign(self, ts, method, path):
        from cryptography.hazmat.primitives import hashes
        from cryptography.hazmat.primitives.asymmetric import padding
        from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
        msg = f"{ts}{method}{path}".encode()
        if isinstance(self.key, Ed25519PrivateKey):
            sig = self.key.sign(msg)
        else:
            sig = self.key.sign(msg, padding.PSS(mgf=padding.MGF1(hashes.SHA256()),
                                                 salt_length=padding.PSS.DIGEST_LENGTH), hashes.SHA256())
        return base64.b64encode(sig).decode()

    def call(self, method, endpoint, params=None, body=None):
        path = self.prefix + endpoint
        full = path + ("?" + urllib.parse.urlencode(params) if params else "")
        headers = {"Content-Type": "application/json"}
        if self.key:
            ts = str(int(time.time() * 1000))
            headers.update({"KALSHI-ACCESS-KEY": self.key_id, "KALSHI-ACCESS-TIMESTAMP": ts,
                            "KALSHI-ACCESS-SIGNATURE": self._sign(ts, method, path)})
        data = json.dumps(body).encode() if body is not None else None
        return request(self.host, method, full, headers, data)

    def open_market(self, series):
        res = self.call("GET", "/markets", {"series_ticker": series, "status": "open", "limit": 20})
        now = datetime.now(timezone.utc)
        live = [m for m in res.get("markets", []) if parse_time(m["close_time"]) > now]
        live.sort(key=lambda m: m["close_time"])
        return live[0] if live else None

    def get_market(self, ticker):
        return self.call("GET", f"/markets/{ticker}")["market"]

    def balance_usd(self):
        return self.call("GET", "/portfolio/balance")["balance"] / 100.0

    def place(self, ticker, side, price, count):
        body = {"ticker": ticker, "side": side, "count": f"{count:.2f}", "price": f"{price:.4f}",
                "time_in_force": "immediate_or_cancel", "self_trade_prevention_type": "taker_at_cross",
                "client_order_id": str(uuid.uuid4())}
        return self.call("POST", "/portfolio/events/orders", body=body)


# ---------- background data ----------
class Feeds:
    def __init__(self):
        self.latest, self.stop = {}, threading.Event()

    def start(self):
        for name in SPOT_SOURCES:
            threading.Thread(target=self._loop, args=(name,), daemon=True).start()

    def _loop(self, name):
        host, path, parse = SPOT_SOURCES[name]
        gap = FEED_GAP.get(name, 1.0)
        while not self.stop.is_set():
            t0 = time.time()
            try:
                self.latest[name] = (parse(request(host, "GET", path)), time.time())
            except Exception:
                self.stop.wait(2.0)
            self.stop.wait(max(0.0, gap - (time.time() - t0)))

    def quotes(self):
        now = time.time()
        return {n: p for n, (p, t) in list(self.latest.items()) if now - t <= FEED_MAX_AGE}


class MarketWatcher:
    def __init__(self, api):
        self.api, self.snap, self.stop = api, (None, 0.0), threading.Event()
        self.no_mkt_since, self._err_t = None, 0.0

    def start(self):
        threading.Thread(target=self._loop, daemon=True).start()

    def step(self):
        gap, cur, now = QUOTE_GAP, self.snap[0], datetime.now(timezone.utc)
        if cur is None or parse_time(cur["close_time"]) <= now:
            m, gap = self.api.open_market(SERIES), BOUNDARY_GAP
        else:
            m = self.api.get_market(cur["ticker"])
            if (parse_time(m["close_time"]) - now).total_seconds() <= BOUNDARY_SECS:
                gap = BOUNDARY_GAP
        if m is not None and m.get("status") in CLOSED_STATES:
            m = None
        if m is None:
            self.no_mkt_since = self.no_mkt_since or time.time()
            if time.time() - self.no_mkt_since > 20:
                gap = 1.0
        else:
            self.no_mkt_since = None
        self.snap = (m, time.time())
        return gap

    def _loop(self):
        while not self.stop.is_set():
            t0 = time.time()
            try:
                gap = self.step()
            except Exception as e:
                gap = 0.5
                if time.time() - self._err_t > 10:
                    self._err_t = time.time()
                    print(f"[{stamp()}] Kalshi quote error: {e}")
            self.stop.wait(max(0.0, gap - (time.time() - t0)))


def combine(quotes):
    vals = [v for v in quotes.values() if v and v > 0]
    if not vals:
        return None, "no spot data"
    med = statistics.median(vals)
    vals = [v for v in vals if abs(v - med) / med <= 0.005]
    spot = statistics.median(vals)
    if len(vals) > 1 and (max(vals) - min(vals)) / spot > MAX_SOURCE_DISAGREE:
        return None, f"exchange prices disagree ({min(vals):,.0f}-{max(vals):,.0f})"
    return spot, f"{len(vals)}/{len(SPOT_SOURCES)} feeds"


# ---------- model ----------
def realized_sigma(hist, window, step=10.0):
    """Dollar volatility per sqrt(second) from our own recorded prices over the last `window` secs."""
    if not hist:
        return None
    now, pts, last = hist[-1][0], [], None
    for t, p in hist:
        if t < now - window:
            continue
        if last is None or t - last >= step:
            pts.append((t, p))
            last = t
    if len(pts) < 12:
        return None
    r = [(b[1] - a[1]) / math.sqrt(b[0] - a[0]) for a, b in zip(pts, pts[1:])]
    return math.sqrt(sum(x * x for x in r) / len(r))


def t4_cdf(x):
    u = 1 + x * x / 4.0
    return 0.5 + 0.375 * (x / math.sqrt(u)) * (1 - (x * x / u) / 12.0)


def settle_distribution(spot, hist, now_t, close_t, sigma):
    """Mean and variance of the final settlement value (the average of the last SETTLE_AVG_SECS).
    The part of that average that has already happened is taken from recorded prices."""
    s, W = close_t - now_t, float(SETTLE_AVG_SECS)
    if W <= 0:
        return spot, sigma ** 2 * s
    if s >= W:
        return spot, sigma ** 2 * ((s - W) + W / 3.0)
    pts = [p for t, p in hist if close_t - W <= t <= now_t]
    if len(pts) < 5:
        return None
    a_obs = sum(pts) / len(pts)
    mean = ((W - s) * a_obs + s * spot) / W
    return mean, (s / W) ** 2 * sigma ** 2 * s / 3.0


def prob_up(spot, strike, hist, now_t, close_t, sigma):
    d = settle_distribution(spot, hist, now_t, close_t, sigma * VOL_MULT)
    if d is None:
        return None
    mean, var = d
    sd = math.sqrt(var + (BASIS_FRAC * spot) ** 2)
    p = t4_cdf((mean - strike) / sd * math.sqrt(2))     # t4 has variance 2: rescale to unit variance
    return min(0.97, max(0.03, p))


def fee(p):
    return FEE_RATE * p * (1 - p)


def lean_tag(p_up):
    """Green/red indicator plus how close the call is to a coin flip.
    Returns (text, side, win_chance). 'risk' = chance the call is wrong."""
    side = "UP" if p_up >= 0.5 else "DOWN"
    conf = p_up if side == "UP" else 1 - p_up
    dot = "\U0001F7E2" if side == "UP" else "\U0001F534"
    label = ("COIN FLIP" if conf < 0.60 else "RISKY" if conf < 0.75
             else "LEANING" if conf < 0.90 else "STRONG")
    return f"{dot} {side} {conf:.0%} ({label}, {1 - conf:.0%} risk)", side, conf


def dot_of(name):
    """Red/green circle: green = UP (YES), red = DOWN (NO)."""
    return "\U0001F7E2" if name == "UP" else "\U0001F534"


def snipe_strength(edge, move, spread, secs):
    """0-100 score of how strong a snipe looks. NOT a win probability.
    50 pts: how underpriced (edge 25c = full). 30 pts: how big the unexplained jump was (15c = full).
    10 pts: tight spread. 10 pts: time left (10 min = full)."""
    clip = lambda x: max(0.0, min(1.0, x))
    return round(50 * clip(edge / 0.25) + 30 * clip(abs(move) / 0.15)
                 + 10 * clip(1 - spread / SNIPE_MAX_SPREAD) + 10 * clip(secs / 600))


def strength_label(score):
    return "WEAK" if score < 35 else "MODERATE" if score < 65 else "STRONG"


def strength_bar(score):
    n = round(score / 10)
    return "\u2588" * n + "\u2591" * (10 - n)


def pressure_score(hist, strike, mid_move, sigma, now_t):
    """-100..+100: which side is pushing harder right now. Positive = UP.
    Blends BTC momentum (30s and 2 min), time spent above/below the strike, and the Kalshi price move."""
    if not hist or not sigma:
        return None
    clip = lambda x: max(-1.0, min(1.0, x))

    def spot_ago(age):
        for t, p in hist:
            if t >= now_t - age:
                return p
        return None

    cur = hist[-1][1]
    s30, s120 = spot_ago(30), spot_ago(120)
    z30 = clip((cur - s30) / (sigma * math.sqrt(30)) / 2) if s30 else 0.0
    z120 = clip((cur - s120) / (sigma * math.sqrt(120)) / 2) if s120 else 0.0
    win = [p for t, p in hist if t >= now_t - 120]
    share = (sum(1 for p in win if p > strike) / len(win) - 0.5) * 2 if win else 0.0
    kd = clip(mid_move / 0.10)
    return round(100 * (0.35 * z30 + 0.20 * z120 + 0.25 * share + 0.20 * kd))


def num(m, key):
    try:
        return float(m.get(key) or 0)
    except (TypeError, ValueError):
        return 0.0


def decide(m, spot, sigma, hist, now_t):
    """Returns (action or None, info, snapshot or None)."""
    strike = m.get("floor_strike")
    if strike is None:
        return None, "no strike yet", None
    strike = float(strike)
    close_t = parse_time(m["close_time"]).timestamp()
    secs = close_t - now_t
    if not (MIN_SECS <= secs <= MAX_SECS):
        return None, f"outside trading window ({mins(secs)} left)", None
    p_model = prob_up(spot, strike, hist, now_t, close_t, sigma)
    if p_model is None:
        return None, "not enough recorded prices yet", None
    ya, yb, na = num(m, "yes_ask_dollars"), num(m, "yes_bid_dollars"), num(m, "no_ask_dollars")
    mid = (ya + yb) / 2 if 0 < yb <= ya < 1 else None
    if mid is None:
        return None, "no two-sided book", None
    p = (1 - MARKET_WEIGHT) * p_model + MARKET_WEIGHT * mid
    snap = {"secs_left": round(secs), "spot": spot, "strike": strike, "p_model": round(p_model, 4),
            "p_blend": round(p, 4), "mid": mid, "sigma": round(sigma, 3)}
    info = f"{lean_tag(p)[0]} | {mins(secs)} model={p_model:.0%} mid={mid:.0%} blend={p:.0%} gap=${spot - strike:+,.0f}"
    if ya - yb > MAX_SPREAD:
        return None, info + f" | spread {ya - yb:.2f} too wide", snap
    opts = []
    if MIN_PRICE <= ya <= MAX_PRICE:
        opts.append(("UP", "bid", ya, ya, p - ya - fee(ya), p_model - ya - fee(ya)))
    if MIN_PRICE <= na <= MAX_PRICE:
        opts.append(("DOWN", "ask", yb, na, (1 - p) - na - fee(na), (1 - p_model) - na - fee(na)))
    if not opts:
        return None, info + " | price too extreme", snap
    name, side, order_price, cost, edge, raw_edge = max(opts, key=lambda o: o[4])
    info += f" | best={name} edge={edge:+.2f}"
    if edge < MIN_EDGE or raw_edge < MIN_EDGE:         # blended AND raw model must both clear the bar
        return None, info + " | no trade", snap
    if raw_edge > MAX_EDGE:
        return None, info + " | edge too large, likely bad data", snap
    count = int(STAKE_USD // cost)
    if count < 1:
        return None, info + " | stake too small", snap
    return {"name": name, "side": side, "price": order_price, "count": count,
            "cost": round(cost, 4), "edge": round(edge, 4),
            "p_win": round(p if name == "UP" else 1 - p, 4)}, info, snap


def scalp_signal(m, spot, sigma, hist, now_t):
    """Low-% side scalp signal. Returns a dict (with 'enter' True/False) or None. Alert only."""
    strike = m.get("floor_strike")
    if strike is None:
        return None
    close_t = parse_time(m["close_time"]).timestamp()
    secs = close_t - now_t
    if not (SCALP_MIN_SECS <= secs <= SCALP_MAX_SECS):
        return None
    pm = prob_up(spot, float(strike), hist, now_t, close_t, sigma)
    if pm is None:
        return None
    ya, yb, na = num(m, "yes_ask_dollars"), num(m, "yes_bid_dollars"), num(m, "no_ask_dollars")
    if not (0 < yb <= ya < 1) or ya - yb > SCALP_MAX_SPREAD:
        return None
    p = (1 - MARKET_WEIGHT) * pm + MARKET_WEIGHT * (ya + yb) / 2
    name, cost, p_side = ("UP", ya, p) if ya <= na else ("DOWN", na, 1 - p)
    if not (SCALP_MIN_PRICE <= cost <= SCALP_MAX_PRICE):
        return None
    edge = p_side - cost - fee(cost)
    return {"name": name, "cost": cost, "p_side": p_side, "p_up": p, "edge": edge,
            "target": min(0.95, cost + SCALP_TARGET), "secs": secs,
            "enter": edge >= SCALP_MIN_EDGE}


def mark(ok):
    return "\u2705" if ok else "\u274C"


def streak_text(seq):
    """seq is a list of 1 (win) / 0 (loss) in order. Returns e.g. '12W-8L (60%) | \U0001F525 3 win streak (best 6)'."""
    n = len(seq)
    if not n:
        return "no results yet"
    w = sum(seq)
    run, last = 0, seq[-1]
    for x in reversed(seq):
        if x != last:
            break
        run += 1
    best = cur = 0
    for x in seq:
        cur = cur + 1 if x == 1 else 0
        best = max(best, cur)
    now = f"\U0001F525 {run} win streak" if last == 1 else f"{run} loss streak"
    return f"{w}W-{n - w}L ({w / n:.0%}) | {now} (best {best})"


# ---------- ledger: tracks every trade to settlement and runs the proof gate ----------
def snipe_pnls(cost, limit, exit_bid=None, won=None):
    """Approximate profit per contract for a follower who bought at the alert price vs at the max price.
    Sold at exit_bid, or held to settlement (won True/False). Fees are approximate (see FEE_RATE)."""
    def one(p):
        if exit_bid is not None:
            return exit_bid - p - fee(p) - fee(exit_bid)
        return (1.0 if won else 0.0) - p - fee(p)
    return one(cost), one(limit)


def bankroll_sim(rets):
    """Start with $1 and put the WHOLE balance on every snipe: a win multiplies the balance, a loss shrinks it.
    If the balance drops under $1 it is topped back up to $1 (money added). Returns (balance, total put in, profit)."""
    bal, put = 1.0, 1.0
    for r in rets:
        bal *= max(0.0, 1.0 + r)
        if bal < 1.0:
            put += 1.0 - bal
            bal = 1.0
    return bal, put, bal - put


class Ledger:
    def __init__(self, api):
        self.api, self.lock = api, threading.Lock()
        self.snaps, self.trades, self.opens = {}, {}, {}
        self.open_n, self.open_hit = 0, 0
        self.calls, self.call_seq, self.scalp_seq = {}, [], []
        self.snipe_seq = []
        self.round_snipes = {}                   # ticker -> snipes already finished this round (hit target / stopped), for the round recap
        self.snipe_paid = 0                      # snipes that reached their target (PAID)
        self.snipe_fast = 0                      # ...of which reached it within FAST_PAY_SECS of the alert (too fast to catch by hand)
        self.stop_n, self.stop_later_hit = 0, 0  # snipes stopped out / how many of those still reached the target afterwards
        self.call_pa, self.call_pm = [], []      # profit per contract on main calls: at the call price / at the max price
        self.snipe_pa, self.snipe_pl = [], []    # same for snipes: at the alert price / at the max price
        self.snipe_ra, self.snipe_rl = [], []    # return on a $1 stake per snipe: at the alert price / at the max price
        self.pnl, self.bm, self.bk, self.nb = [], 0.0, 0.0, 0
        try:
            with open(CALIB_LOG) as f:
                for line in f:
                    r = json.loads(line)
                    if r.get("pnl") is not None:
                        self.pnl.append(r["pnl"])
                    if r.get("call_hit") is not None:
                        self.call_seq.append(int(r["call_hit"]))
                    if r.get("scalp_hit") is not None:
                        self.scalp_seq.append(int(r["scalp_hit"]))
                    if r.get("snipe_hit") is not None:
                        self.snipe_seq.append(int(r["snipe_hit"]))
                        if r.get("how") == "paid":
                            self.snipe_paid += 1
                            if r.get("secs_to_pay") is not None and r["secs_to_pay"] < FAST_PAY_SECS:
                                self.snipe_fast += 1
                    if r.get("snipe_stop_later_hit") is not None:
                        self.stop_n += 1
                        self.stop_later_hit += int(r["snipe_stop_later_hit"])
                    if r.get("snipe_pnl_alert") is not None and r.get("snipe_pnl_limit") is not None:
                        self.snipe_pa.append(r["snipe_pnl_alert"])
                        self.snipe_pl.append(r["snipe_pnl_limit"])
                    if r.get("snipe_ret_alert") is not None and r.get("snipe_ret_limit") is not None:
                        self.snipe_ra.append(r["snipe_ret_alert"])
                        self.snipe_rl.append(r["snipe_ret_limit"])
                    if r.get("call_pnl_alert") is not None and r.get("call_pnl_max") is not None:
                        self.call_pa.append(r["call_pnl_alert"])
                        self.call_pm.append(r["call_pnl_max"])
                    if r.get("open_hit") is not None:
                        self.open_n += 1
                        self.open_hit += int(r["open_hit"])
                    if "p_model" in r and r.get("y") is not None:
                        self._brier(r["p_model"], r["mid"], r["y"])
        except Exception:
            pass

    def _brier(self, pm, mid, y):
        self.nb += 1
        self.bm += (pm - y) ** 2
        self.bk += (mid - y) ** 2

    def record_snap(self, tk, snap):
        if snap["secs_left"] <= 120 and tk not in self.snaps:
            self.snaps[tk] = snap               # one comparable forecast per window, ~2 min out

    def add_call(self, tk, side, conf):
        self.calls[tk] = {"side": side, "conf": round(conf, 4)}

    def set_call_price(self, tk, price, cmax):
        """Remember the price the call was made at and its max price, so the result can show what a follower earned."""
        if tk in self.calls:
            self.calls[tk].update(price=round(price, 4), cmax=round(cmax, 4))

    def record_scalp(self, tk, hit, how):
        """Log a finished scalp (take-profit = win, cut = loss, or judged at settlement). Returns record text."""
        with self.lock:
            self.scalp_seq.append(1 if hit else 0)
            txt = streak_text(self.scalp_seq)
        log_line(CALIB_LOG, {"t": datetime.now(timezone.utc).isoformat(), "market": tk,
                             "scalp_hit": 1 if hit else 0, "how": how})
        return txt

    def record_snipe(self, tk, hit, how, strength=None, pnl_alert=None, pnl_limit=None, secs_to_pay=None, cost=None, limit=None):
        """Log a finished snipe (graded by profit at exit, or by settlement). Returns record text.
        pnl_alert / pnl_limit = profit per contract if bought at the alert price / at the max price."""
        with self.lock:
            self.snipe_seq.append(1 if hit else 0)
            if how == "paid":
                self.snipe_paid += 1
                if secs_to_pay is not None and secs_to_pay < FAST_PAY_SECS:
                    self.snipe_fast += 1
            if how in ("paid", "stop"):
                self.round_snipes.setdefault(tk, []).append(bool(hit))
            if pnl_alert is not None and pnl_limit is not None:
                self.snipe_pa.append(pnl_alert)
                self.snipe_pl.append(pnl_limit)
                if cost and limit:               # what $1 put on this snipe would have made or lost
                    self.snipe_ra.append(pnl_alert / cost)
                    self.snipe_rl.append(pnl_limit / limit)
            txt = self.snipe_record()
        rec = {"t": datetime.now(timezone.utc).isoformat(), "market": tk,
               "snipe_hit": 1 if hit else 0, "how": how, "strength": strength}
        if secs_to_pay is not None:
            rec["secs_to_pay"] = round(secs_to_pay, 1)
        if pnl_alert is not None and pnl_limit is not None:
            rec["snipe_pnl_alert"], rec["snipe_pnl_limit"] = round(pnl_alert, 4), round(pnl_limit, 4)
            if cost and limit:
                rec["snipe_ret_alert"], rec["snipe_ret_limit"] = round(pnl_alert / cost, 4), round(pnl_limit / limit, 4)
        log_line(CALIB_LOG, rec)
        return txt

    def snipe_record(self):
        n = len(self.snipe_seq)
        base = streak_text(self.snipe_seq)
        if n:
            reached = self.snipe_paid + self.stop_later_hit
            base += f" | reached its target: {reached}/{n} ({reached / n:.0%})"
        if self.snipe_paid:
            base += f" | paid within {FAST_PAY_SECS}s of the alert: {self.snipe_fast}/{self.snipe_paid}"
        if self.snipe_pa:
            if self.snipe_ra:
                won = sum(x for x in self.snipe_ra if x > 0)
                lost = -sum(x for x in self.snipe_ra if x < 0)
                wl = sum(x for x in self.snipe_rl if x > 0)
                ll = -sum(x for x in self.snipe_rl if x < 0)
                base += (f" | TOTAL if you put $1 on every snipe (bought at the alert price): won ${won:.2f}, "
                         f"lost ${lost:.2f}, net ${won - lost:+.2f} over {len(self.snipe_ra)} snipes "
                         f"(at the max price: net ${wl - ll:+.2f})")
                bal, put, prof = bankroll_sim(self.snipe_ra)
                base += (f" | BANKROLL (start $1, whole balance on every snipe, wins stack on top, topped up to $1 if it dips under): "
                         f"you can play with ${bal:,.2f} now, you've put in ${put:,.2f} total, profit ${prof:+,.2f}")
            base += (f" | avg per contract {sum(self.snipe_pa) / len(self.snipe_pa) * 100:+.1f}c at alert price, "
                     f"{sum(self.snipe_pl) / len(self.snipe_pl) * 100:+.1f}c at max price (n={len(self.snipe_pa)})")
        if n < SNIPE_PROOF_N:
            return f"{base} | UNPROVEN ({n}/{SNIPE_PROOF_N} snipes needed before this means anything)"
        return base

    def add_open(self, tk, side, conf):
        self.opens[tk] = {"side": side, "conf": round(conf, 4)}

    def open_stats(self):
        with self.lock:
            return self.open_hit, self.open_n

    def add_trade(self, tk, a):
        self.trades[tk] = dict(a)

    def stats(self):
        with self.lock:
            n = len(self.pnl)
            mean = sum(self.pnl) / n if n else 0.0
            se = (statistics.stdev(self.pnl) / math.sqrt(n)) if n > 1 else float("inf")
            bm = self.bm / self.nb if self.nb else None
            bk = self.bk / self.nb if self.nb else None
        return n, mean, se, bm, bk

    def gate(self):
        n, mean, se, bm, bk = self.stats()
        if n < GATE_MIN_TRADES:
            return False, f"need {GATE_MIN_TRADES} tracked trades, have {n}"
        if mean - GATE_Z * se <= GATE_MIN_MEAN:
            return False, f"avg {mean * 100:+.1f}c/contract (+/-{se * 100:.1f}c) is not clearly profitable"
        if bm is None or bm >= bk:
            return False, "model does not beat the market's own price (Brier)"
        return True, f"avg {mean * 100:+.1f}c/contract over {n} trades"

    def finish(self, tk, open_scalp=None, open_snipe=None, shadow=None):
        snap, trade, opn = self.snaps.pop(tk, None), self.trades.pop(tk, None), self.opens.pop(tk, None)
        call = self.calls.pop(tk, None)
        if snap or trade or opn or call or open_scalp or open_snipe or shadow or tk in self.round_snipes:
            threading.Thread(target=self._settle, args=(tk, snap, trade, opn, call, open_scalp, open_snipe, shadow),
                             daemon=True).start()

    def _settle(self, tk, snap, trade, opn=None, call=None, open_scalp=None, open_snipe=None, shadow=None):
        result = None
        for _ in range(20):
            time.sleep(15)
            try:
                result = self.api.get_market(tk).get("result")
            except Exception:
                continue
            if result in ("yes", "no"):
                break
        else:
            return
        y = 1.0 if result == "yes" else 0.0
        rec = {"t": datetime.now(timezone.utc).isoformat(), "market": tk, "result": result, "y": y}
        if snap:
            rec.update(snap)
            with self.lock:
                self._brier(snap["p_model"], snap["mid"], y)
        if trade:
            win = (trade["name"] == "UP") == (y == 1.0)
            pnl = (1.0 if win else 0.0) - trade["cost"] - fee(trade["cost"])
            rec["trade"], rec["pnl"] = trade, round(pnl, 4)
            with self.lock:
                self.pnl.append(pnl)
        lines = []
        if call:
            chit = (call["side"] == "UP") == (y == 1.0)
            rec["call"], rec["call_hit"] = call, int(chit)
            with self.lock:
                self.call_seq.append(int(chit))
                ctxt = streak_text(self.call_seq)
            lines.append(f"{mark(chit)} Call: {call['side']} at {call['conf']:.0%} "
                         f"{'WON' if chit else 'LOST'} (ended {result.upper()})\nCalls: {ctxt}")
            if call.get("price") is not None and call.get("cmax") is not None:
                won = 1.0 if chit else 0.0
                pa = won - call["price"] - fee(call["price"])
                pmx = won - call["cmax"] - fee(call["cmax"])
                rec["call_pnl_alert"], rec["call_pnl_max"] = round(pa, 4), round(pmx, 4)
                with self.lock:
                    self.call_pa.append(pa)
                    self.call_pm.append(pmx)
                    n_p = len(self.call_pa)
                    avg_a, avg_m = sum(self.call_pa) / n_p * 100, sum(self.call_pm) / n_p * 100
                lines.append(f"This call per contract: {pa * 100:+.0f}c if bought at the call price "
                             f"({call['price'] * 100:.0f}c), {pmx * 100:+.0f}c at the max price ({call['cmax'] * 100:.0f}c)\n"
                             f"Average over {n_p} calls: {avg_a:+.1f}c at call price, {avg_m:+.1f}c at max price")
        if opn:
            hit = (opn["side"] == "UP") == (y == 1.0)
            rec["open_call"], rec["open_hit"] = opn, int(hit)
            with self.lock:
                self.open_n += 1
                self.open_hit += int(hit)
                oh, on = self.open_hit, self.open_n
            lines.append(f"{mark(hit)} Opening call: {opn['side']} at {opn['conf']:.0%} "
                         f"{'HIT' if hit else 'MISSED'}\nOpening calls: {oh}/{on} ({oh / on:.0%})")
        if open_scalp:
            shit = (open_scalp["name"] == "UP") == (y == 1.0)
            stxt = self.record_scalp(tk, shit, "settlement")
            lines.append(f"{mark(shit)} Scalp held to settlement: {open_scalp['name']} "
                         f"{'WON' if shit else 'LOST'}\nScalps: {stxt}")
        if open_snipe and not open_snipe.get("graded"):      # already graded at the time check? then the round's end doesn't matter
            nhit = (open_snipe["name"] == "UP") == (y == 1.0)
            sp_a, sp_l = snipe_pnls(open_snipe["cost"], open_snipe.get("limit", open_snipe["cost"]), won=nhit)
            ntxt = self.record_snipe(tk, nhit, "settlement", open_snipe.get("strength"), sp_a, sp_l,
                                     cost=open_snipe["cost"], limit=open_snipe.get("limit", open_snipe["cost"]))
            lines.append(f"{mark(nhit)} Snipe held to settlement: {dot_of(open_snipe['name'])} {open_snipe['name']} "
                         f"{'WON' if nhit else 'LOST'} (ended {result.upper()})\nSnipes: {ntxt}")
        with self.lock:
            earlier = self.round_snipes.pop(tk, [])
        if earlier:                      # snipes that already finished during the round: show them next to the main call result
            parts = ", ".join("hit its target (WIN)" if h else "was stopped out (loss)" for h in earlier)
            lines.append(f"Snipes this round: {parts}. Snipes are graded on reaching their target, "
                         f"separately from where the round ends.")
        if shadow:                       # a snipe that was stopped out earlier this round: did it reach its target anyway?
            later = bool(shadow["hit"])
            rec["snipe_stop_later_hit"] = int(later)
            with self.lock:
                self.stop_n += 1
                self.stop_later_hit += int(later)
            if later:
                lines.append(f"\u2139\uFE0F The {shadow['name']} snipe that was stopped out did reach its target afterwards "
                             f"(~{shadow.get('hit_bid', shadow['target']) * 100:.0f}c). It stays a loss in the record because the "
                             f"stop sold it before that, but it counts under \"reached its target\".")
        log_line(CALIB_LOG, rec)
        if lines:
            report = "\n".join(lines)
            print(f"[{stamp()}] ROUND RESULT {tk}: " + report.replace("\n", " | "))
            notify(f"\U0001F4CA {LABEL} round result", report)
        n, mean, se, bm, bk = self.stats()
        msg = f"settled {tk}: {result.upper()}"
        if trade:
            msg += f" | {trade['name']} {'WON' if rec['pnl'] > 0 else 'LOST'} {rec['pnl'] * 100:+.0f}c/contract"
        msg += f" | record: {n} trades, avg {mean * 100:+.1f}c"
        if bm is not None:
            msg += f" | Brier model {bm:.3f} vs market {bk:.3f}"
        print(f"[{stamp()}] {msg}")


# ---------- alerts / logs / state ----------
def log_line(path, rec):
    with open(path, "a") as f:
        f.write(json.dumps(rec) + "\n")


_pending = []          # one threading.Event per queued Telegram message (set once it has been sent or has failed)
_tg_lock = threading.Lock()
_tg_workers = {}       # chat id -> queue of messages for that chat's worker thread
TG_KEEPALIVE_SECS = 20


def _tg_worker(token, cid, q):
    """One thread per chat. It keeps a warm HTTPS connection to Telegram (no new TLS handshake per alert) and sends
    to its chat in parallel with the other chats. When idle it pings Telegram so the connection stays open."""
    while True:
        try:
            item = q.get(timeout=TG_KEEPALIVE_SECS)
        except queue.Empty:
            item = None
        try:
            if item is None:
                request("api.telegram.org", "GET", f"/bot{token}/getMe")
                continue
            text, done, queued_at = item
            try:
                body = json.dumps({"chat_id": cid, "text": text}).encode()
                for attempt in (0, 1):
                    try:
                        request("api.telegram.org", "POST", f"/bot{token}/sendMessage",
                                {"Content-Type": "application/json"}, body)
                        # timing log: how long from "alert queued" to "Telegram confirmed it" (grep the log for "alert timing")
                        print(f"[{stamp()}] alert timing: Telegram confirmed in {(time.time() - queued_at) * 1000:.0f} ms | "
                              f"chat {cid} | {text.splitlines()[0][:50]}")
                        break
                    except RuntimeError as e:
                        if "HTTP 429" in str(e) and attempt == 0:
                            time.sleep(1.0)       # Telegram asked us to slow down once; retry
                            continue
                        raise
            except Exception as e:
                print(f"[{stamp()}] could not send alert to {cid}: {e}")
            finally:
                done.set()
        except Exception as e:
            print(f"[{stamp()}] telegram keepalive error: {e}")


def _tg_queue(token, cid):
    with _tg_lock:
        q = _tg_workers.get(cid)
        if q is None:
            q = _tg_workers[cid] = queue.Queue()
            threading.Thread(target=_tg_worker, args=(token, cid, q), daemon=True).start()
        return q


def _tg_send(chat_ids, text, block=False):
    token = os.environ.get("TELEGRAM_TOKEN")
    if not token:
        return
    events = []
    for cid in chat_ids:
        done = threading.Event()
        events.append(done)
        _tg_queue(token, cid).put((text, done, time.time()))
    with _tg_lock:
        _pending[:] = [e for e in _pending if not e.is_set()] + events
    if block:
        end = time.time() + 10
        for e in events:
            e.wait(max(0.0, end - time.time()))


def tg_warm():
    """Open the Telegram connections at startup so the first alert of the day is as fast as the rest."""
    token = os.environ.get("TELEGRAM_TOKEN")
    if not token:
        return
    ids = [c.strip() for c in (os.environ.get("TELEGRAM_CHAT_ID") or "").split(",") if c.strip()]
    owner = (os.environ.get("OWNER_CHAT_ID") or "").strip()
    if owner and owner not in ids:
        ids.append(owner)
    for cid in ids:
        _tg_queue(token, cid).put(None)      # None = just ping Telegram (opens the connection)


def notify(title, message, block=False):
    token, chat = os.environ.get("TELEGRAM_TOKEN"), os.environ.get("TELEGRAM_CHAT_ID")
    if not (token and chat):
        return
    ids = [c.strip() for c in chat.split(",") if c.strip()]
    _tg_send(ids, f"{title}\n{message}", block)


def side_note(title, message, block=False):
    """Everything that is not the main call or a snipe. In SIMPLE_ALERTS mode it only prints to the log."""
    if SIMPLE_ALERTS:
        print(f"[{stamp()}] (quiet) {title} | {message.splitlines()[0] if message else ''}")
    else:
        notify(title, message, block)


def notify_owner(title, message, block=False):
    """Your own auto-trade messages. Goes to OWNER_CHAT_ID (your private chat) if set, otherwise to the normal chat(s)
    so a failed order or a sale that needs finishing by hand is never silent."""
    token, owner = os.environ.get("TELEGRAM_TOKEN"), os.environ.get("OWNER_CHAT_ID")
    print(f"[{stamp()}] (auto) {title} | {message.splitlines()[0] if message else ''}")
    if not (token and owner):
        return notify(title, message, block)

    _tg_send([owner.strip()], f"{title}\n{message}", block)


def flush_alerts(timeout=15):
    end = time.time() + timeout
    with _tg_lock:
        waiting = list(_pending)
    for e in waiting:
        e.wait(max(0.0, end - time.time()))


def load_state():
    try:
        with open(STATE_FILE) as f:
            return json.load(f)
    except Exception:
        return {}


# ---------- the bot ----------
class Bot:
    def __init__(self, api, send_orders, gated, once):
        self.api, self.send, self.gated, self.once = api, send_orders, gated, once
        self.feeds, self.watch, self.ledger = Feeds(), MarketWatcher(api), Ledger(api)
        self.hist = deque(maxlen=4000)           # (time, spot) every ~0.4s, about 27 minutes
        self.market, self.attempts, self._said = None, {}, {}
        self.sig_cache = (0.0, None)
        self.called, self.sat_out, self.coinflip, self.reason = set(), set(), set(), {}
        self._err_alert = 0.0
        self.lean = {}                           # ticker -> (current side, flip count)
        self.last_scalp, self.last_pulse = {}, {}  # scalp signal timers per ticker
        self.opened = set()
        self.mids, self.cur_regime, self.last_regime_alert = deque(maxlen=600), ("WARMING", None), 0.0
        self.scalp_pos, self.rotate_from, self.last_hold = {}, {}, {}
        self.tp_sent, self.end_sent, self.warn_sent = set(), set(), set()
        self.cur_press, self.press_hist, self.last_shift = None, deque(maxlen=200), {}
        self.cur_verdict, self.last_value = None, {}
        self.first_mid, self.surged = {}, {}       # surge detection per ticker
        self.scalp_lean = {}                       # ticker -> (side, flip count) for scalp messages
        self.snipe_hist = deque(maxlen=400)        # (time, ticker, spot, yes_ask, yes_bid, no_ask) about every 0.25s
        self.snipe_pos, self.snipe_pending = {}, {}  # open snipes / mispricings waiting to be confirmed
        self.snipe_shadow = {}                       # snipes that were stopped out: still watched, to see if they reached the target later
        self.snipe_last, self.snipe_n = {}, {}
        self.last_log, self.last_hb = 0.0, time.time()
        self.bal, self.bal_t = None, 0.0
        self.day = datetime.now(timezone.utc).date()
        st = load_state()
        if st.get("day") != str(self.day):
            st = {"day": str(self.day), "traded": [], "trades_today": 0, "start_bal": None}
        self.traded, self.trades_today, self.start_bal = set(st["traded"]), st["trades_today"], st["start_bal"]

    def save(self):
        with open(STATE_FILE, "w") as f:
            json.dump({"day": str(self.day), "traded": sorted(self.traded),
                       "trades_today": self.trades_today, "start_bal": self.start_bal}, f)

    def refresh_balance(self):
        self.bal, self.bal_t = self.api.balance_usd(), time.time()
        return self.bal

    def _say(self, key, msg, every=5.0):
        if time.time() - self._said.get(key, 0.0) >= every:
            self._said[key] = time.time()
            print(f"[{stamp()}] {msg}")

    def sigma(self):
        t, v = self.sig_cache
        if time.time() - t < 3.0:
            return v
        h = list(self.hist)
        a, b = realized_sigma(h, 900), realized_sigma(h, 300)
        v = max(a, b) if a and b else None       # take the larger: err toward less confidence
        if v is not None:
            spot = h[-1][1]
            v = min(max(v, 0.00002 * spot), 0.0003 * spot)
        self.sig_cache = (time.time(), v)
        return v

    def startup(self):
        if self.api.key:
            try:
                if self.start_bal is None:
                    self.start_bal = self.refresh_balance()
                print(f"[{stamp()}] starting balance ${self.start_bal:,.2f}")
            except Exception as e:
                print(f"[{stamp()}] could not read balance: {e}")
        self.save()
        if self.send and self.start_bal is None:
            print("Refusing to send orders without a readable balance (needed for the loss limit).")
            return False
        return True

    def tick(self):
        today = datetime.now(timezone.utc).date()
        if today != self.day:
            self.day, self.trades_today = today, 0
            self.traded.clear()
            self.start_bal = self.refresh_balance() if self.api.key else None
            self.save()
        if self.send and self.start_bal is not None:
            if self.bal is None or time.time() - self.bal_t > BALANCE_REFRESH_SECS:
                self.refresh_balance()
            if self.bal <= self.start_bal - MAX_DAILY_LOSS_USD:
                print(f"[{stamp()}] daily loss limit reached (${self.bal:,.2f}). Stopping.")
                notify("Kalshi bot STOPPED: daily loss limit", f"Balance ${self.bal:,.2f}", block=True)
                return True
        if not self.once and time.time() - self.last_hb >= HEARTBEAT_SECS:
            self.last_hb = time.time()
            n, mean, se, bm, bk = self.stats_line()
            notify("Kalshi bot alive", f"{self.trades_today} trades today | {n} tracked, avg {mean * 100:+.1f}c/contract\n"
                   f"Calls: {streak_text(self.ledger.call_seq)}\nScalps: {streak_text(self.ledger.scalp_seq)}\n"
                   f"Snipes: {self.ledger.snipe_record()}")

        m, m_t = self.watch.snap
        if self.market is not None and (m is None or m["ticker"] != self.market["ticker"]):
            old = self.market["ticker"]
            self.ledger.finish(old, self.scalp_pos.pop(old, None), self.snipe_pos.pop(old, None),
                               self.snipe_shadow.pop(old, None))
            self.snipe_pending = {k: v for k, v in self.snipe_pending.items() if k[0] != old}
            if old not in self.called:
                side_note(f"\u23F8\uFE0F Kalshi {LABEL}: SAT OUT last round",
                       f"No call was sent for {old}. Reason: {self.reason.get(old, 'never reached the trading window')}.\n"
                       + self.surge_note(old))
        self.market = m
        if m is None:
            self._say("nomkt", "no open market found (watching for the next one)")
            return False
        q_age = time.time() - m_t
        if q_age > QUOTE_MAX_AGE:
            self._say("stale", f"Kalshi quote is {q_age:.1f}s old, skipping")
            self.sit_out(m, f"Kalshi quote is stale ({q_age:.0f}s old)")
            return False
        spot, note = combine(self.feeds.quotes())
        if spot is None:
            self._say("spot", f"skipping, {note}")
            self.sit_out(m, note)
            return False
        now_t = time.time()
        if not self.hist or now_t - self.hist[-1][0] >= 0.4:
            self.hist.append((now_t, spot))
        sigma = self.sigma()
        if sigma is None:
            self._say("warm", "warming up: collecting prices for volatility (about 3 minutes)")
            self.sit_out(m, "bot is still warming up (collecting prices)")
            return False

        tk = m["ticker"]
        action, info, snap = decide(m, spot, sigma, list(self.hist), now_t)
        self.reason[tk] = info
        self.open_call(m, spot, sigma, now_t)       # quick opening call (first ~45s of a window)
        self.surge_check(m)                         # detect unexpected surges (explains late calls)
        self.update_regime(m, now_t)                # choppy vs steady one-sided
        self.update_pressure(m, spot, sigma, now_t) # which side is pushing harder
        self.update_verdict(m, spot, sigma, now_t)  # where the BTC model disagrees with Kalshi's price
        self.snipe_check(m, spot, sigma, now_t)     # unexpected snipe: Kalshi jumped more than BTC explains
        self.snipe_manage(m, spot, sigma, now_t)    # exit / reversal / end-of-window alerts for an open snipe
        self.scalp_check(m, spot, sigma, now_t)     # low-% side scalp signals (alert only)
        self.manage_position(m, now_t)              # take-profit / hold / cut / rotate alerts
        if not snap:
            self.sit_out(m, info)
        if snap:
            self.ledger.record_snap(tk, snap)
            _, side_now, conf_now = lean_tag(snap["p_blend"])
            prev = self.lean.get(tk)
            if prev and prev[0] != side_now and conf_now >= 0.60:
                n = prev[1] + 1
                self.lean[tk] = (side_now, n)
                print(f"[{stamp()}] \U0001F504 FLIP {tk}: now {lean_tag(snap['p_blend'])[0]} | flipped {n}x this window")
                side_note(f"\U0001F504 Kalshi {LABEL} FLIP", f"{lean_tag(snap['p_blend'])[0]}\n"
                       f"Flipped {n}x this window. {mins(snap['secs_left'])} left, spot ${spot:,.2f} vs strike ${snap['strike']:,.2f}.")
            elif not prev:
                self.lean[tk] = (side_now, 0)
            if tk in self.coinflip and conf_now >= 0.75:
                self.coinflip.discard(tk)
                side_note(f"\u2705 Kalshi {LABEL}: RISK DROPPED", f"{lean_tag(snap['p_blend'])[0]}\n"
                       f"{mins(snap['secs_left'])} left. This was a coin flip earlier; it is a firmer call now.")
            if tk not in self.called and not self.hold_call(tk, side_now, snap["secs_left"], now_t):
                # one call per window, once it is inside the trading window and the price is not running
                self.called.add(tk)
                self.ledger.add_call(tk, side_now, conf_now)
                flip = conf_now < 0.60
                if flip:
                    self.coinflip.add(tk)
                ya, na = num(m, "yes_ask_dollars"), num(m, "no_ask_dollars")
                if tk not in self.surged and tk not in self.last_scalp and conf_now >= 0.90:
                    self.surged[tk] = (side_now, None, snap["mid"])
                flips_n = max(self.lean.get(tk, (None, 0))[1], self.scalp_lean.get(tk, (None, 0))[1])
                up = side_now == "UP"
                price = ya if up else na
                arrow = "\u25B2" if up else "\u25BC"
                tier = ("COIN FLIP" if conf_now < 0.60 else "RISKY" if conf_now < 0.75
                        else "LEANING" if conf_now < 0.90 else "STRONG")
                n_calls = len(self.ledger.call_seq)
                rec_txt = streak_text(self.ledger.call_seq) if n_calls else "no results yet"
                skip = ("\n\u23F8\uFE0F SKIP: too close to a coin flip. Only the next alert matters if it firms up."
                        if flip else "")
                cmax = math.floor(min(0.95, price + CALL_CHASE_MAX) * 100 + 1e-9) / 100
                self.ledger.set_call_price(tk, price, cmax)
                notify(f"{dot_of(side_now)} {LABEL} MAIN CALL \u00B7 {arrow} {side_now}",
                       f"{tier} \u00B7 {conf_now:.0%} win chance ({1 - conf_now:.0%} risk)\n"
                       f"{side_now} @ {price * 100:.0f}c \u00B7 {mins(snap['secs_left'])} left | wins {100 - price * 100:.0f}c, loses {price * 100:.0f}c\n"
                       f"MAX PRICE {cmax * 100:.0f}c: if the ask is already higher when you open Kalshi, SKIP it.\n"
                       f"Spot ${spot:,.2f} vs strike ${snap['strike']:,.2f} ({spot - snap['strike']:+,.0f})\n"
                       f"Record: {rec_txt} (n={n_calls})" + skip + "\nAlert only, no order placed.")
        tries, next_try = self.attempts.get(tk, (0, 0.0))
        will_act = bool(action) and tk not in self.traded and self.trades_today < MAX_TRADES_PER_DAY \
            and now_t >= next_try
        if will_act or now_t - self.last_log >= 15:
            self.last_log = now_t
            print(f"[{stamp()}] {tk} spot={spot:,.2f} ({note}) strike={m.get('floor_strike')} | {info}")
        if will_act:
            self.act(tk, action, tries)
        return False

    def open_call(self, m, spot, sigma, now_t):
        """One quick call in the first seconds of a window: where will price settle vs the strike?"""
        tk = m["ticker"]
        if tk in self.opened or m.get("floor_strike") is None:
            return
        close_t = parse_time(m["close_time"]).timestamp()
        secs = close_t - now_t
        if not (WINDOW_SECS - OPEN_CALL_WINDOW <= secs <= WINDOW_SECS):
            return
        ya, yb = num(m, "yes_ask_dollars"), num(m, "yes_bid_dollars")
        if not (0 < yb <= ya < 1):
            return
        strike = float(m["floor_strike"])
        pm = prob_up(spot, strike, list(self.hist), now_t, close_t, sigma)
        if pm is None:
            return
        p = (1 - MARKET_WEIGHT) * pm + MARKET_WEIGHT * (ya + yb) / 2
        txt, side, conf = lean_tag(p)
        self.opened.add(tk)
        self.ledger.add_open(tk, side, conf)
        hit, n = self.ledger.open_stats()
        rec_txt = f"Opening-call record: {hit}/{n} ({hit / n:.0%})" if n else "Opening-call record: no results yet"
        side_note(f"\u26A1 {LABEL} OPENING CALL",
               f"{txt}\n{mins(secs)} left | spot ${spot:,.2f} vs strike ${strike:,.2f} ({spot - strike:+,.0f})\n"
               f"Early read with ~15 min to go: far less certain than the late call, "
               f"price can still swing either way. {rec_txt}.")
        print(f"[{stamp()}] OPENING CALL {tk}: {txt}")

    def surge_check(self, m):
        """Flag a sudden one-sided move so the group knows why there were no early calls."""
        tk = m["ticker"]
        ya, yb = num(m, "yes_ask_dollars"), num(m, "yes_bid_dollars")
        if not (0 < yb <= ya < 1):
            return
        mid = (ya + yb) / 2
        secs = parse_time(m["close_time"]).timestamp() - time.time()
        if tk not in self.first_mid:
            # starting price is only trusted if we saw the window early
            self.first_mid[tk] = mid if secs > SURGE_START_SECS else None
        first = self.first_mid[tk]
        if tk in self.surged or secs <= MAX_SECS:
            return
        side = "UP" if mid >= 0.5 else "DOWN"
        if first is not None and abs(mid - first) >= SURGE_MOVE:
            self.surged[tk] = (side, first, mid)
            side_note(f"\U0001F680 {dot_of(side)} {LABEL} SURGE {side}",
                   f"Unexpected sudden move: market went {first:.0%} -> {mid:.0%} on UP with {mins(secs)} left.\n"
                   f"The price jumped too fast to enter safely, so NO early calls this round. "
                   f"The bot will send its normal call in the last 4 minutes.")
        elif first is None and (mid >= 0.85 or mid <= 0.15):
            self.surged[tk] = (side, None, mid)
            side_note(f"\U0001F680 {LABEL} ONE-SIDED MARKET",
                   f"Market is already {mid:.0%} on UP with {mins(secs)} left. No safe entry, so NO early calls. "
                   f"The bot will send its normal call in the last 4 minutes.")
        else:
            return
        print(f"[{stamp()}] SURGE {side} {tk}: {self.surged[tk]}")

    def surge_note(self, tk):
        s = self.surged.get(tk)
        if not s:
            return ""
        side, first, mid = s
        if first is None:
            why = f"the market moved sharply {side} early and stayed one-sided ({mid:.0%} on UP)"
        else:
            why = f"unexpected {side} surge, market went {first:.0%} -> {mid:.0%}"
        return (f"\U0001F680 WHY NO EARLIER CALLS: {why}. "
                f"There was no safe entry, so the bot sat out the round and is calling it now.\n")

    def regime_label(self):
        name, d = self.cur_regime[0], self.cur_regime[1]
        if name == "CHOPPY":
            return "\U0001F500 CHOPPY (swinging up and down)"
        if name == "TRENDING":
            return f"\u27A1\uFE0F STEADY ONE-SIDED {d}"
        if name == "DECIDED":
            return f"\U0001F512 DECIDED {d} (round is basically over, no scalps)"
        return "\u23F3 MIXED / unclear" if name == "MIXED" else "\u23F3 measuring..."

    def model_trust(self):
        n, mean, se, bm, bk = self.ledger.stats()
        nb = self.ledger.nb
        if nb < 30:
            return f"model unproven: only {nb} rounds scored"
        if bm < bk:
            return f"model has beaten Kalshi's price over {nb} rounds"
        return f"model has NOT beaten Kalshi's price over {nb} rounds, treat as weak"

    def update_verdict(self, m, spot, sigma, now_t):
        """Compare the bot's own BTC-based probability with Kalshi's price. Only a gap is real information."""
        self.cur_verdict = None
        tk, strike = m["ticker"], m.get("floor_strike")
        if strike is None or sigma is None:
            return
        close_t = parse_time(m["close_time"]).timestamp()
        secs = close_t - now_t
        pm = prob_up(spot, float(strike), list(self.hist), now_t, close_t, sigma)   # raw model, not blended
        ya, yb, na = num(m, "yes_ask_dollars"), num(m, "yes_bid_dollars"), num(m, "no_ask_dollars")
        if pm is None or not (0 < yb <= ya < 1):
            return
        opts = []
        if VALUE_MIN_PRICE <= ya <= VALUE_MAX_PRICE:
            opts.append(("UP", ya, pm - ya - fee(ya)))
        if VALUE_MIN_PRICE <= na <= VALUE_MAX_PRICE:
            opts.append(("DOWN", na, (1 - pm) - na - fee(na)))
        best = max(opts, key=lambda o: o[2]) if opts else None
        self.cur_verdict = {"pm": pm, "mid": (ya + yb) / 2, "best": best, "spread": ya - yb, "secs": secs}
        if (best and VERDICT_MIN_EDGE <= best[2] <= MAX_EDGE and ya - yb <= MAX_SPREAD and secs >= VALUE_MIN_SECS
                and self.cur_regime[0] != "DECIDED"
                and now_t - self.last_value.get((tk, best[0]), 0) >= VALUE_COOLDOWN):
            self.last_value[(tk, best[0])] = now_t
            side_note(f"\U0001F3AF {dot_of(best[0])} {LABEL} VALUE: {best[0]} is underpriced",
                   f"{self.verdict_line()}\n{mins(secs)} left | spot ${spot:,.2f} vs strike ${float(strike):,.2f}\n"
                   f"A mispricing estimate from the BTC model, NOT a guarantee. Alert only.")
            print(f"[{stamp()}] VALUE {best[0]} {tk} edge={best[2]:+.2f}")

    def verdict_line(self):
        v = self.cur_verdict
        if not v:
            return "Verdict: measuring..."
        pm, mid, best = v["pm"], v["mid"], v["best"]
        trust = self.model_trust()
        if best and best[2] > MAX_EDGE:
            return f"Verdict: model and Kalshi disagree by too much (likely bad data). No pick.\n({trust})"
        if best and best[2] >= VERDICT_MIN_EDGE and v["spread"] <= MAX_SPREAD:
            side, price, edge = best
            p_side, k_side = (pm, mid) if side == "UP" else (1 - pm, 1 - mid)
            return (f"\U0001F3AF VALUE: {side} looks underpriced. BTC model {p_side:.0%} vs Kalshi {k_side:.0%} "
                    f"(buy @ {price * 100:.0f}c, edge {edge:+.2f})\n({trust})")
        return (f"Verdict: NO EDGE. BTC model says UP {pm:.0%}, Kalshi says UP {mid:.0%}. "
                f"They agree, so there is no pick here.\n({trust})")

    def press_line(self):
        sc = self.cur_press
        if sc is None:
            return "measuring..."
        up = (sc + 100) // 2
        filled = round(up / 10)
        bar = "\U0001F7E2" * filled + "\U0001F534" * (10 - filled)
        if abs(sc) < 15:
            tag = "even fight"
        else:
            side = "UP" if sc > 0 else "DOWN"
            tag = f"{side} pushing harder" if abs(sc) >= 40 else f"{side} edging ahead"
        return f"{bar} UP {up}% / DOWN {100 - up}% ({tag})"

    def update_pressure(self, m, spot, sigma, now_t):
        tk, strike = m["ticker"], m.get("floor_strike")
        if strike is None or sigma is None:
            return
        ya, yb = num(m, "yes_ask_dollars"), num(m, "yes_bid_dollars")
        mid_move = 0.0
        if 0 < yb <= ya < 1:
            past = [mid for t, k, mid in self.mids if k == tk and 25 <= now_t - t <= 45]
            if past:
                mid_move = (ya + yb) / 2 - past[-1]
        score = pressure_score(list(self.hist), float(strike), mid_move, sigma, now_t)
        if score is None:
            return
        self.cur_press = score
        if not self.press_hist or now_t - self.press_hist[-1][0] >= 5:
            self.press_hist.append((now_t, tk, score))
        old = [sc for t, k, sc in self.press_hist if k == tk and 20 <= now_t - t <= 90]
        flipped = any((o > 0) != (score > 0) and abs(o) >= 20 for o in old)
        if flipped and abs(score) >= 30 and now_t - self.last_shift.get(tk, 0) >= 60:
            self.last_shift[tk] = now_t
            side = "UP" if score > 0 else "DOWN"
            secs = parse_time(m["close_time"]).timestamp() - now_t
            side_note(f"\u2694\uFE0F {LABEL} MOMENTUM SHIFT: {side} now pushing harder",
                   f"{self.press_line()}\nThe other side was ahead a minute ago. {mins(secs)} left.")
            print(f"[{stamp()}] MOMENTUM SHIFT -> {side} {tk} score={score}")

    def swing_proof(self, tk, side, now_t):
        """Has THIS side's price actually been swinging, and was it recently at the exit level?
        Evidence only: it cannot promise the price will swing back again."""
        pts = [(t, mid if side == "UP" else 1 - mid) for t, k, mid in self.mids
               if k == tk and t >= now_t - SWING_WINDOW]
        if len(pts) < 20:
            return False, "still measuring"
        vals = [v for _, v in pts]
        cur = vals[-1]
        tp, peak = max(pts, key=lambda x: x[1])
        swings, d, ext = 0, 0, vals[0]
        for v in vals[1:]:
            if d == 0:
                if v - ext >= SWING_MIN_MOVE:
                    d, ext = 1, v
                elif ext - v >= SWING_MIN_MOVE:
                    d, ext = -1, v
            elif d == 1:
                if v > ext:
                    ext = v
                elif ext - v >= SWING_MIN_MOVE:
                    swings, d, ext = swings + 1, -1, v
            else:
                if v < ext:
                    ext = v
                elif v - ext >= SWING_MIN_MOVE:
                    swings, d, ext = swings + 1, 1, v
        txt = f"{swings} swings, was {peak * 100:.0f}c {now_t - tp:.0f}s ago, now {cur * 100:.0f}c"
        return swings >= SWING_MIN_REVERSALS and peak - cur >= SCALP_TARGET, txt

    def update_regime(self, m, now_t):
        """Classify the market as CHOPPY or TRENDING from how the Kalshi price has moved."""
        tk = m["ticker"]
        ya, yb = num(m, "yes_ask_dollars"), num(m, "yes_bid_dollars")
        if not (0 < yb <= ya < 1):
            return
        mid = (ya + yb) / 2
        if not self.mids or now_t - self.mids[-1][0] >= REGIME_STEP:
            self.mids.append((now_t, tk, mid))
        if mid >= DECIDED_PRICE or mid <= 1 - DECIDED_PRICE:     # one side priced 88%+: the round is decided
            self.cur_regime = ("DECIDED", "UP" if mid >= 0.5 else "DOWN", 0.0, 0.0)
            return
        pts = [x[2] for x in self.mids if x[1] == tk and x[0] >= now_t - REGIME_WINDOW]
        if len(pts) < 8:
            self.cur_regime = ("WARMING", None, 0.0, 0.0)
            return
        path = sum(abs(b2 - a2) for a2, b2 in zip(pts, pts[1:]))
        net = pts[-1] - pts[0]
        er = abs(net) / path if path > 0 else 0.0
        if abs(net) >= TREND_MIN_NET and er >= TREND_MIN_ER:
            new = ("TRENDING", "UP" if net > 0 else "DOWN", net, er)
        elif path >= CHOP_MIN_PATH and er <= CHOP_MAX_ER:
            new = ("CHOPPY", None, net, er)
        else:
            new = ("MIXED", None, net, er)
        old = self.cur_regime
        self.cur_regime = new
        changed = (old[0], old[1]) != (new[0], new[1])
        secs = parse_time(m["close_time"]).timestamp() - now_t
        if changed and new[0] in ("CHOPPY", "TRENDING") and secs > SCALP_MIN_SECS \
                and now_t - self.last_regime_alert >= 60:
            self.last_regime_alert = now_t
            if new[0] == "CHOPPY":
                txt = ("Price is swinging up and down with no clear direction. This is NOT an entry signal. "
                       "Only buy if you get a \u26A1 ENTER alert, which is sent only when price, time and edge all pass.")
            else:
                txt = (f"Price is moving steadily {new[1]}. Hold with the trend, take profit on target, and do NOT "
                       f"buy the cheap side against it.")
            side_note(f"{self.regime_label()}", f"{txt}\n{mins(secs)} left.")
            print(f"[{stamp()}] REGIME {new[0]} {new[1] or ''} {tk}")

    def scalp_check(self, m, spot, sigma, now_t):
        """Send repeated ENTER alerts for the low-% side, plus a regular pulse. Alert only."""
        tk = m["ticker"]
        s = scalp_signal(m, spot, sigma, list(self.hist), now_t)
        if not s:
            return
        dot = "\U0001F7E2" if s["name"] == "UP" else "\U0001F534"
        lean_txt, lean_side, lean_conf = lean_tag(s["p_up"])
        prev = self.scalp_lean.get(tk)
        flips = prev[1] if prev else 0
        if prev and prev[0] != lean_side and lean_conf >= 0.60:
            flips += 1
            self.scalp_lean[tk] = (lean_side, flips)
            if s["secs"] > MAX_SECS:       # inside the last 4 minutes the main FLIP alert handles it
                side_note(f"\U0001F504 {LABEL} FLIP", f"{lean_txt}\nFlipped {flips}x this window. {mins(s['secs'])} left.")
        elif not prev:
            self.scalp_lean[tk] = (lean_side, 0)
        rname, rdir = self.cur_regime[0], self.cur_regime[1]
        against = rname == "TRENDING" and rdir != s["name"]    # cheap side is against a steady trend
        swing_ok, swing_txt = self.swing_proof(tk, s["name"], now_t)
        fair_ok = s["p_side"] >= s["target"]          # model must value this side at/above the exit price
        scalp_running, scalp_move = self.price_running(tk, s["name"], now_t)
        enter = (s["enter"] and rname == "CHOPPY" and tk not in self.surged and swing_ok and fair_ok
                 and not scalp_running)      # no entry while this side's price is running: followers would arrive late
        lean_dot = "\U0001F7E2" if lean_side == "UP" else "\U0001F534"
        common = (f"Flip risk: {1 - lean_conf:.0%} | flipped {flips}x\nMarket: {self.regime_label()}\n"
                  f"\u2694\uFE0F Pressure: {self.press_line()}\n"
                  f"{mins(s['secs'])} left | spot ${spot:,.2f} vs strike ${float(m['floor_strike']):,.2f}")
        if enter and now_t - self.last_scalp.get(tk, 0) >= SCALP_COOLDOWN:
            self.last_scalp[tk] = now_t
            self.scalp_pos.setdefault(tk, {"name": s["name"], "cost": s["cost"], "target": s["target"]})
            rot = self.rotate_from.pop(tk, None)
            cents = f"{s['cost'] * 100:.0f}c"
            stop_c = max(0.01, s["cost"] - SCALP_STOP) * 100
            title = (f"\U0001F501 {dot} {LABEL} SCALP: BUY {s['name']} @ {cents} (rotate)" if rot and rot != s["name"]
                     else f"\u26A1 {dot} {LABEL} SCALP: BUY {s['name']} @ {cents}")
            rel = (f"This is AGAINST the main lean ({lean_side}). " if lean_side != s["name"]
                   else f"This is WITH the main lean ({lean_side}). ")
            body = (f"{rel}Small size, quick exit, stop at {stop_c:.0f}c.\n"
                    f"Win chance {s['p_side']:.0%} | edge {s['edge']:+.2f} | exit target {s['target'] * 100:.0f}c\n"
                    f"Main lean: {lean_txt}\n{common}")
            print(f"[{stamp()}] SCALP ENTER {body}")
            side_note(title, body + f"\nSwing proof: {swing_txt}\n"
                   f"Evidence of a swing, NOT a guarantee. Alert only.")
        elif now_t - self.last_pulse.get(tk, 0) >= PULSE_SECS:
            self.last_pulse[tk] = now_t
            extra = ""
            if s["enter"] and not enter:
                if against:
                    extra = f"\nSteady {rdir} trend: this cheap side is against it, so no entry."
                elif tk in self.surged:
                    extra = "\nSurge this round: no scalp entries."
                elif not swing_ok:
                    extra = f"\nNo proven swing yet ({swing_txt}), so no entry."
                elif not fair_ok:
                    extra = "\nModel doesn't value this side up at the exit price, so no entry."
                elif scalp_running:
                    extra = (f"\nPrice is running ({scalp_move * 100:+.0f}c in {ALERT_RUN_SECS:.0f}s): no entry, "
                             f"too late to follow. Waiting for it to settle.")
                else:
                    extra = "\nMarket isn't clearly choppy, so no entry."
            elif not s["enter"]:
                extra = "\nNo entry yet."
            # the lean goes first (title + first line) so the phone preview shows the favored side, not the cheap one
            side_note(f"{LABEL} pulse | LEAN {lean_dot} {lean_side} {lean_conf:.0%}",
                   f"Lean: {lean_txt}\n{self.verdict_line()}\n{common}{extra}")

    def price_running(self, tk, name, now_t):
        """(running, move): did this side's ask move ALERT_RUN_MAX or more (either direction) in the last
        ALERT_RUN_SECS seconds? A running price means people reading the alert arrive after the move."""
        asks = [(t, ya if name == "UP" else na) for t, k, sp, ya, yb, na in self.snipe_hist
                if k == tk and now_t - t <= ALERT_RUN_SECS and (ya if name == "UP" else na) > 0]
        if len(asks) < 2:
            return False, 0.0
        move = asks[-1][1] - asks[0][1]
        return abs(move) >= ALERT_RUN_MAX, move

    def hold_call(self, tk, side, secs_left, now_t):
        """True while the main call should wait because the price is running (until CALL_FORCE_SECS are left)."""
        if not CALL_WAIT_STILL or secs_left <= CALL_FORCE_SECS:
            return False
        running, move = self.price_running(tk, side, now_t)
        if running:
            self._say("run" + tk, f"main call waiting: {side} price moved {move * 100:+.0f}c in {ALERT_RUN_SECS:.0f}s", every=10)
        return running

    def snipe_check(self, m, spot, sigma, now_t):
        """Unexpected SNIPE: the Kalshi price jumped by more than BTC's own move can explain, and one side is
        now underpriced vs the BTC model by 10+ points after fees. Must persist a few seconds. Alert only."""
        tk, strike = m["ticker"], m.get("floor_strike")
        ya, yb, na = num(m, "yes_ask_dollars"), num(m, "yes_bid_dollars"), num(m, "no_ask_dollars")
        if strike is None or not (0 < yb <= ya < 1) or na <= 0:
            return
        strike = float(strike)
        if not self.snipe_hist or now_t - self.snipe_hist[-1][0] >= 0.25 or self.snipe_hist[-1][1] != tk:
            self.snipe_hist.append((now_t, tk, spot, ya, yb, na))
        close_t = parse_time(m["close_time"]).timestamp()
        secs = close_t - now_t
        if (not (SNIPE_MIN_SECS <= secs <= SNIPE_MAX_SECS) or self.cur_regime[0] == "DECIDED"
                or tk in self.snipe_pos or self.snipe_n.get(tk, 0) >= SNIPE_MAX_PER_WINDOW
                or now_t - self.snipe_last.get(tk, 0) < SNIPE_COOLDOWN or ya - yb > SNIPE_MAX_SPREAD):
            self.snipe_pending.pop((tk, "UP"), None)
            self.snipe_pending.pop((tk, "DOWN"), None)
            return
        # the sample from ~SNIPE_LOOKBACK seconds ago (same window only)
        then = None
        for t, k, sp, a, b, n_ in self.snipe_hist:
            if k == tk and now_t - t >= SNIPE_LOOKBACK:
                then = (t, sp, a, b)
        if then is None:
            return
        t0, spot0, ya0, yb0 = then
        if now_t - t0 > SNIPE_LOOKBACK + 15 or not (0 < yb0 <= ya0 < 1):
            return
        h_now = list(self.hist)
        pm = prob_up(spot, strike, h_now, now_t, close_t, sigma)
        pm0 = prob_up(spot0, strike, [x for x in h_now if x[0] <= t0], t0, close_t, sigma)
        if pm is None or pm0 is None:
            return
        move = (ya + yb) / 2 - (ya0 + yb0) / 2            # how far Kalshi's UP price moved
        unexplained = move - (pm - pm0)                    # minus what BTC's own move justifies
        if abs(unexplained) < SNIPE_MOVE_MIN:
            self.snipe_pending.pop((tk, "UP"), None)
            self.snipe_pending.pop((tk, "DOWN"), None)
            return
        # Kalshi overshot UP (unexplained > 0) -> DOWN is the cheap side; overshot DOWN -> UP is cheap
        name = "DOWN" if unexplained > 0 else "UP"
        cost = na if name == "DOWN" else ya
        fair = (1 - pm) if name == "DOWN" else pm
        edge = fair - cost - fee(cost)
        other = "UP" if name == "DOWN" else "DOWN"
        self.snipe_pending.pop((tk, other), None)
        if not (SNIPE_MIN_PRICE <= cost <= SNIPE_MAX_PRICE) or not (SNIPE_MIN_EDGE <= edge <= SNIPE_MAX_EDGE):
            self.snipe_pending.pop((tk, name), None)
            return
        first = self.snipe_pending.setdefault((tk, name), now_t)
        if now_t - first < SNIPE_CONFIRM_SECS:
            return
        running, move = self.price_running(tk, name, now_t) if SNIPE_WAIT_STILL else (False, 0.0)
        if running:                      # the price is moving fast right now: wait for it to settle, or drop this snipe
            if now_t - first > SNIPE_CONFIRM_SECS + ALERT_RUN_WAIT:
                self.snipe_pending.pop((tk, name), None)
                print(f"[{stamp()}] SNIPE {name} {tk} dropped: price ran {move * 100:+.0f}c in {ALERT_RUN_SECS:.0f}s, too late to follow")
            return
        self.snipe_pending.pop((tk, name), None)
        score = snipe_strength(edge, unexplained, ya - yb, secs)
        label = strength_label(score)
        exit_bid = (yb if name == "UP" else (num(m, "no_bid_dollars") or (1 - ya)))
        stop = max(0.01, exit_bid - SNIPE_STOP)                  # measured from the price you could SELL at, so the spread isn't a loss
        limit = math.floor(min(0.95, cost + SNIPE_CHASE_MAX, fair - 0.05) * 100 + 1e-9) / 100   # don't chase; whole cents
        qage = time.time() - self.watch.snap[1]                  # how old the Kalshi quote behind this alert is
        cur = self.watch.snap[0]                                 # last-moment re-check against the newest quote
        if cur and cur.get("ticker") == tk:
            cur_ask = num(cur, "yes_ask_dollars") if name == "UP" else num(cur, "no_ask_dollars")
            if cur_ask > limit:
                print(f"[{stamp()}] SNIPE {name} {tk} dropped: ask is already {cur_ask * 100:.0f}c, above the {limit * 100:.0f}c max")
                return
        self.snipe_last[tk] = now_t
        self.snipe_n[tk] = self.snipe_n.get(tk, 0) + 1
        self.snipe_pos[tk] = {"name": name, "cost": cost, "fair": fair, "t": now_t, "strength": score,
                              "peak": exit_bid, "bid0": exit_bid, "limit": limit, "below_since": None, "told_end": False, "told_flip": False,
                              "fake_since": None, "told_fake": False}
        spot_move = spot - spot0
        kmove_txt = f"UP price {(ya0 + yb0) / 2:.0%} -> {(ya + yb) / 2:.0%} in {now_t - t0:.0f}s"
        print(f"[{stamp()}] SNIPE {name} {tk} strength={score} cost={cost:.2f} fair={fair:.2f} edge={edge:+.2f}")
        notify(f"{dot_of(name)} {LABEL} SNIPE: BUY {name} @ {cost * 100:.0f}c, MAX {limit * 100:.0f}c | strength {score}/100 {label}",
               f"Unexpected move: {kmove_txt}, but BTC only moved ${spot_move:+,.0f}, which explains about "
               f"{(pm - pm0) * 100:+.0f} points. {abs(unexplained) * 100:.0f} points are unexplained.\n"
               f"{name} looks underpriced: BTC model {fair:.0%} vs ask {cost * 100:.0f}c (edge {edge:+.2f} after fees).\n"
               f"Strength {strength_bar(score)} {score}/100 ({label}). This is a score of how big the mispricing looks, "
               f"NOT a win chance.\n"
               f"BUY LIMIT: up to {limit * 100:.0f}c. This alert's price was {cost * 100:.0f}c (quote {qage:.1f}s old, "
               f"spotted {now_t - first:.1f}s before sending, sent {stamp()}). If the ask is already above "
               f"{limit * 100:.0f}c when you open Kalshi, SKIP it, the move is mostly over.\n"
               f"Exit plan: stop only if it falls under {stop * 100:.0f}c AND the BTC model turns against it (a small dip alone is not a stop), or sooner if you get a SNIPE REVERSED alert.\n"
               f"{mins(secs)} left | spot ${spot:,.2f} vs strike ${strike:,.2f} ({spot - strike:+,.0f})\n"
               f"Snipe record: {self.ledger.snipe_record()}\n"
               f"Alert only, no order placed. If the move was real news, the market was right and you lose.")
        # The group alert is already queued (sending never blocks), so now place your own order: the group is not
        # held up waiting for Kalshi, and your order still goes out within milliseconds. '' when auto-trading is off.
        auto_text = self.auto_buy(tk, name, cost, limit)
        if auto_text:
            notify_owner(f"{dot_of(name)} {LABEL} AUTO BUY {name}", auto_text)

    # ---------- optional auto-trading of snipes (only with --demo or --live, and AUTO_SNIPE not 0) ----------
    def auto_on(self):
        return AUTO_SNIPE and self.send and bool(self.api.key)

    def auto_buy(self, tk, name, cost, limit):
        """Buy the snipe on your own Kalshi account at or below `limit`. Returns the text for your own alert
        ('' when auto-trading is off). Never raises."""
        pos = self.snipe_pos.get(tk)
        if not self.auto_on() or pos is None:
            return ""
        if (self.bal is not None and self.start_bal is not None
                and self.bal <= self.start_bal - AUTO_SNIPE_MAX_LOSS_USD):
            return (f"AUTO BUY skipped: you are down ${self.start_bal - self.bal:.2f} today and the auto-snipe "
                    f"loss cap is ${AUTO_SNIPE_MAX_LOSS_USD:.2f}.")
        count = int(AUTO_SNIPE_STAKE_USD // limit + 1e-9)
        if count < 1:
            return (f"AUTO BUY skipped: a ${AUTO_SNIPE_STAKE_USD:.2f} stake can't buy one contract at the "
                    f"{limit * 100:.0f}c limit.")
        # UP = buy YES (bid at the limit). DOWN = buy NO, which this API does as selling YES at 1 - limit.
        side, price = ("bid", limit) if name == "UP" else ("ask", round(1 - limit, 2))
        try:
            res = self.api.place(tk, side, price, count)
            filled = float(res.get("fill_count") or 0)
        except Exception as e:
            print(f"[{stamp()}] AUTO BUY error: {e}")
            return f"AUTO BUY FAILED for {name} x{count}: {str(e)[:200]}. Nothing bought."
        try:
            log_line(CALIB_LOG, {"t": datetime.now(timezone.utc).isoformat(), "market": tk, "auto_buy": name,
                                 "count": count, "limit": limit, "response": res})
        except Exception:
            pass
        if filled <= 0:
            return (f"AUTO BUY {name}: no fill. The ask had already moved above {limit * 100:.0f}c. "
                    f"Nothing bought, nothing to sell.")
        pos["auto"] = {"open": filled, "side": name, "entry": cost}
        return (f"AUTO BUY {name} x{filled:g} at up to {limit * 100:.0f}c (alert price {cost * 100:.0f}c). "
                f"I will sell automatically on PAID, STOP, REVERSED or WRONG SIDE. Anything else holds to settlement.")

    def auto_sell(self, tk, pos, m, why):
        """Sell what auto_buy bought. Tries a few times, then tells you to finish by hand. Never raises."""
        ap = pos.get("auto") if pos else None
        if not ap or ap["open"] < 1 or not self.auto_on():
            return
        name = ap["side"]
        for attempt in range(AUTO_EXIT_TRIES):
            n = int(ap["open"] + 1e-9)
            if n < 1:
                break
            q = m if attempt == 0 else (self.watch.snap[0] or m)
            ya, yb = num(q, "yes_ask_dollars"), num(q, "yes_bid_dollars")
            # UP: sell YES a little under the bid. DOWN: buy YES back a little over the ask (closes the NO position).
            side, price = (("ask", max(0.01, round(yb - AUTO_EXIT_SLIP, 2))) if name == "UP"
                           else ("bid", min(0.99, round(ya + AUTO_EXIT_SLIP, 2))))
            try:
                res = self.api.place(tk, side, price, n)
                got = float(res.get("fill_count") or 0)
            except Exception as e:
                print(f"[{stamp()}] AUTO SELL error: {e}")
                notify_owner(f"{dot_of(name)} {LABEL} AUTO SELL ERROR",
                             f"{why}: could not sell {name} x{n}: {str(e)[:200]}. SELL IT BY HAND NOW.")
                return
            try:
                log_line(CALIB_LOG, {"t": datetime.now(timezone.utc).isoformat(), "market": tk, "auto_sell": name,
                                     "why": why, "count": n, "price": price, "response": res})
            except Exception:
                pass
            ap["open"] -= got
            if ap["open"] < 1:
                break
        if ap["open"] < 1:
            notify_owner(f"{dot_of(name)} {LABEL} AUTO SELL {name}", f"{why}: sold. Position closed.")
        else:
            notify_owner(f"{dot_of(name)} {LABEL} AUTO SELL INCOMPLETE",
                         f"{why}: still holding {name} x{ap['open']:g} after {AUTO_EXIT_TRIES} tries. "
                         f"SELL THE REST BY HAND NOW.")

    def snipe_manage(self, m, spot, sigma, now_t):
        """Follow an open snipe: PAID, STOP, REVERSED (the held side turned against you), TIME CHECK near the end."""
        tk = m["ticker"]
        pos = self.snipe_pos.get(tk)
        if not pos:
            sh = self.snipe_shadow.get(tk)       # a stopped-out snipe: did the price still reach its target before the round ended?
            if sh and not sh["hit"]:
                sya, syb = num(m, "yes_ask_dollars"), num(m, "yes_bid_dollars")
                if 0 < syb <= sya < 1:
                    seb = syb if sh["name"] == "UP" else (num(m, "no_bid_dollars") or (1 - sya))
                    if seb >= sh["target"]:
                        sh["hit"], sh["hit_bid"] = True, seb
            return
        ya, yb, na = num(m, "yes_ask_dollars"), num(m, "yes_bid_dollars"), num(m, "no_ask_dollars")
        if not (0 < yb <= ya < 1):
            return
        name, cost, fair0 = pos["name"], pos["cost"], pos["fair"]
        other = "UP" if name == "DOWN" else "DOWN"
        exit_bid = yb if name == "UP" else (num(m, "no_bid_dollars") or (1 - ya))
        close_t = parse_time(m["close_time"]).timestamp()
        secs = close_t - now_t
        pnl = exit_bid - cost
        pos["peak"] = max(pos["peak"], exit_bid)
        pm = prob_up(spot, float(m["floor_strike"]), list(self.hist), now_t, close_t, sigma)
        fair_now = None if pm is None else (pm if name == "UP" else 1 - pm)
        target = min(0.95, cost + SNIPE_CAPTURE * (fair0 - cost)) if fair0 > cost else cost + 0.05
        bid0 = pos.get("bid0", cost)
        drop = bid0 - exit_bid                                   # fall from the entry SELL price (spread doesn't count)
        stop = max(0.01, bid0 - SNIPE_STOP)
        rec = self.ledger
        if exit_bid >= target:
            self.auto_sell(tk, pos, m, "PAID")
            pay_secs = now_t - pos["t"]                 # how long after the BUY alert the target was reached
            txt = (rec.snipe_record() if pos.get("graded") else
                   rec.record_snipe(tk, True, "paid", pos["strength"],
                                    *snipe_pnls(cost, pos.get("limit", cost), exit_bid=exit_bid), secs_to_pay=pay_secs, cost=cost, limit=pos.get("limit", cost)))
            fast = (f" That is too fast for most people to catch by hand (under {FAST_PAY_SECS}s)."
                    if pay_secs < FAST_PAY_SECS else "")
            print(f"[{stamp()}] SNIPE PAID {name} {tk}: target reached {pay_secs:.1f}s after the BUY alert (exit {exit_bid:.2f}, entry {cost:.2f})")
            notify(f"\U0001F4B0 {dot_of(name)} {LABEL} SNIPE PAID: SELL {name} now",
                   f"Exit ~{exit_bid * 100:.0f}c vs alert price {cost * 100:.0f}c ({pnl * 100:+.0f}c per contract). "
                   f"If you bought at the {pos.get('limit', cost) * 100:.0f}c limit instead: "
                   f"{(exit_bid - pos.get('limit', cost)) * 100:+.0f}c.\n"
                   f"Reached the target {pay_secs:.0f}s after the BUY alert (sent {stamp()}).{fast}\n"
                   f"The market moved back toward the BTC model. {mins(secs)} left.\nSnipes: {txt}. Alert only.")
            self.snipe_pos.pop(tk, None)
            return
        # A dip alone is not a stop: it needs the BTC model to stop backing the side too (or a really big fall).
        model_agrees = fair_now is None or fair_now >= SNIPE_STOP_FAIR
        hit = drop >= SNIPE_HARD_STOP or (drop >= SNIPE_STOP and not model_agrees)
        if hit:
            pos["stop_since"] = pos.get("stop_since") or now_t
        else:
            pos["stop_since"] = None
        if hit and (drop >= SNIPE_HARD_STOP or now_t - pos["stop_since"] >= SNIPE_STOP_CONFIRM):
            self.auto_sell(tk, pos, m, "STOP")
            self.snipe_shadow[tk] = {"name": name, "cost": cost, "target": target, "hit": False}   # keep watching: does it still reach the target?
            txt = (rec.snipe_record() if pos.get("graded") else
                   rec.record_snipe(tk, False, "stop", pos["strength"],
                                    *snipe_pnls(cost, pos.get("limit", cost), exit_bid=exit_bid),
                                    cost=cost, limit=pos.get("limit", cost)))
            notify(f"\U0001F6D1 {dot_of(name)} {LABEL} SNIPE STOP: SELL {name}",
                   f"Exit ~{exit_bid * 100:.0f}c vs entry {cost * 100:.0f}c ({pnl * 100:+.0f}c per contract). "
                   f"The price fell {drop * 100:.0f}c and the BTC model no longer backs {name}. Cut it. {mins(secs)} left.\nSnipes: {txt}. Alert only.")
            self.snipe_pos.pop(tk, None)
            return
        # In the last SNIPE_LATE_SECS there is little time to recover, so the buffer shrinks: no HOLD alerts, quicker exit.
        late = secs <= SNIPE_LATE_SECS
        flip_fair = SNIPE_LATE_FLIP_FAIR if late else SNIPE_FLIP_FAIR
        flip_confirm = SNIPE_LATE_FLIP_CONFIRM if late else SNIPE_FLIP_CONFIRM
        # Other side pulls ahead but only a little (your side between SNIPE_FLIP_FAIR and SNIPE_FAKE_FAIR):
        # usually a fake-out early in the window, so tell them to HOLD instead of sell.
        if (not late) and fair_now is not None and SNIPE_FLIP_FAIR <= fair_now < SNIPE_FAKE_FAIR:
            pos["fake_since"] = pos.get("fake_since") or now_t
            if now_t - pos["fake_since"] >= SNIPE_FAKE_CONFIRM and not pos.get("told_fake"):
                pos["told_fake"] = True
                notify(f"✋ {dot_of(name)} {LABEL} FAKE {other}: HOLD {name}",
                       f"The BTC model has {other} slightly ahead ({1 - fair_now:.0%} vs {fair_now:.0%} for {name}), "
                       f"but that gap is within normal noise. This looks like a fake {other}. "
                       f"HOLD {name}, don't sell on this.\n"
                       f"Now ~{exit_bid * 100:.0f}c vs entry {cost * 100:.0f}c ({pnl * 100:+.0f}c). "
                       f"You'll get a SNIPE REVERSED alert only if it's real (your side under {SNIPE_FLIP_FAIR:.0%} for "
                       f"{SNIPE_FLIP_CONFIRM:.0f}s), or the stop hits (under {stop * 100:.0f}c with the model against it). "
                       f"Inside the last {SNIPE_LATE_SECS // 60} min the bot stops saying hold and exits sooner.\n"
                       f"{mins(secs)} left | spot ${spot:,.2f} vs strike ${float(m['floor_strike']):,.2f}. Alert only.")
                print(f"[{stamp()}] SNIPE FAKE {other} (HOLD {name}) {tk} fair_now={fair_now:.2f}")
        else:
            pos["fake_since"] = None
            if fair_now is not None and fair_now >= SNIPE_FAKE_FAIR + SNIPE_FAKE_RESET:
                pos["told_fake"] = False
        # held side turned against you for real: the model gives it under SNIPE_FLIP_FAIR (confirmed for SNIPE_FLIP_CONFIRM s)
        if fair_now is not None and fair_now < flip_fair:
            pos["below_since"] = pos["below_since"] or now_t
            if now_t - pos["below_since"] >= flip_confirm and not pos["told_flip"]:
                pos["told_flip"] = True
                self.auto_sell(tk, pos, m, "REVERSED")
                notify(f"\U0001F501 {dot_of(name)}\u27A1\uFE0F{dot_of(other)} {LABEL} SNIPE REVERSED: EXIT {name}",
                       f"The BTC model now gives {name} only {fair_now:.0%} (it was {fair0:.0%} when the snipe fired). "
                       f"The round is turning {other}. Exit ~{exit_bid * 100:.0f}c vs entry {cost * 100:.0f}c "
                       f"({pnl * 100:+.0f}c).\n{mins(secs)} left | spot ${spot:,.2f} vs strike ${float(m['floor_strike']):,.2f}. "
                       f"Don't hold hoping it comes back. Alert only.")
                print(f"[{stamp()}] SNIPE REVERSED {name} {tk} fair_now={fair_now:.2f}")
        else:
            pos["below_since"] = None
        if secs <= SNIPE_TIME_CHECK and not pos["told_end"]:
            pos["told_end"] = True
            graded_note = ""
            if not pos.get("graded"):
                # A snipe that has neither hit its target nor been stopped is graded HERE, as if closed at the current
                # exit price (by profit). Where the round later ends does not change the snipe record.
                pos["graded"] = True
                g_txt = rec.record_snipe(tk, pnl > 0, "timecheck", pos["strength"],
                                         *snipe_pnls(cost, pos.get("limit", cost), exit_bid=exit_bid),
                                         cost=cost, limit=pos.get("limit", cost))
                graded_note = (f"\nSnipe record: closed at ~{exit_bid * 100:.0f}c ({pnl * 100:+.0f}c vs entry) = "
                               f"{'WIN' if pnl > 0 else 'LOSS'}. Where the round ends doesn't change it.\nSnipes: {g_txt}")
            if fair_now is not None and fair_now < flip_fair:
                self.auto_sell(tk, pos, m, "WRONG SIDE")
                msg = (f"WRONG SIDE: the model gives {name} only {fair_now:.0%} now. Sell at ~{exit_bid * 100:.0f}c "
                       f"unless you accept a likely loss at settlement.")
            elif fair_now is not None and fair_now < SNIPE_FAKE_FAIR:
                msg = (f"Close call: the model gives {name} {fair_now:.0%}, so {other} is only slightly ahead. "
                       f"With this little time left it is hard to recover, so sell at ~{exit_bid * 100:.0f}c to lock it in "
                       f"unless you accept a coin-flip finish.")
            else:
                msg = (f"Still on the right side: the model gives {name} {fair_now:.0%}. " if fair_now is not None else "")
                msg += f"Sell now at ~{exit_bid * 100:.0f}c, or hold to settlement (pays 100c if {name} wins, 0 if not)."
            notify(f"\u23F1\uFE0F {dot_of(name)} {LABEL} SNIPE TIME CHECK: {name}", f"{mins(secs)} left. {msg}{graded_note}")

    def manage_position(self, m, now_t):
        """Track the open scalp (from the first ENTER alert) and say when to take profit, hold, cut or rotate."""
        tk = m["ticker"]
        pos = self.scalp_pos.get(tk)
        if not pos:
            return
        ya, yb = num(m, "yes_ask_dollars"), num(m, "yes_bid_dollars")
        if not (0 < yb <= ya < 1):
            return
        name, cost, target = pos["name"], pos["cost"], pos["target"]
        exit_bid = yb if name == "UP" else (num(m, "no_bid_dollars") or (1 - ya))
        other = "DOWN" if name == "UP" else "UP"
        other_cost = num(m, "no_ask_dollars") if name == "UP" else ya
        pnl = exit_bid - cost
        secs = parse_time(m["close_time"]).timestamp() - now_t
        rname, rdir = self.cur_regime[0], self.cur_regime[1]
        pos["peak"] = peak = max(pos.get("peak", cost), exit_bid, cost)
        drop_peak = peak - exit_bid
        side_mid = (ya + yb) / 2 if name == "UP" else 1 - (ya + yb) / 2
        past = [(mid if name == "UP" else 1 - mid) for t, k, mid in self.mids
                if k == tk and FLIP_FAST_SECS <= now_t - t <= FLIP_FAST_SECS + 15]
        fast_drop = (past[-1] - side_mid) if past else 0.0
        stop_price = max(0.01, cost - SCALP_STOP)
        flipping = drop_peak >= FLIP_WARN_PEAK_DROP or fast_drop >= FLIP_WARN_FAST_DROP
        if flipping or pnl <= -0.05:
            danger = "\U0001F534 HIGH"
        elif pnl < 0 or drop_peak >= 0.03:
            danger = "\U0001F7E1 MEDIUM"
        else:
            danger = "\U0001F7E2 LOW"
        if exit_bid >= target:
            if rname == "CHOPPY":
                adv = (f"Choppy market: the {other} side is now {other_cost * 100:.0f}c. Watch for a ROTATE alert "
                       f"to scalp it back the other way.")
                self.rotate_from[tk] = name
            elif rname == "TRENDING" and rdir == name:
                adv = f"Steady {name} trend, so it could run further, but profit is in hand. Take it, or hold with care."
            else:
                adv = "Take it. Don't chase more."
            rec_txt = self.ledger.record_scalp(tk, True, "take_profit")
            side_note(f"\U0001F4B0 {dot_of(name)} {LABEL} TAKE PROFIT: SELL {name} now",
                   f"Exit ~{exit_bid * 100:.0f}c vs entry {cost * 100:.0f}c ({pnl * 100:+.0f}c per contract).\n{adv}\n"
                   f"{mins(secs)} left. Scalps: {rec_txt}. Alert only.")
            print(f"[{stamp()}] TAKE PROFIT {name} {tk} exit={exit_bid:.2f} entry={cost:.2f}")
            self.scalp_pos.pop(tk, None)
            return
        if pnl <= -SCALP_STOP:
            rec_txt = self.ledger.record_scalp(tk, False, "cut")
            side_note(f"\U0001F6D1 {dot_of(name)} {LABEL} CUT: SELL {name} (going against you)",
                   f"Exit ~{exit_bid * 100:.0f}c vs entry {cost * 100:.0f}c ({pnl * 100:+.0f}c per contract).\n"
                   f"Market: {self.regime_label()}. Consider cutting the loss. Scalps: {rec_txt}. Alert only.")
            print(f"[{stamp()}] CUT {name} {tk} exit={exit_bid:.2f} entry={cost:.2f}")
            self.scalp_pos.pop(tk, None)
            return
        if flipping and tk not in self.warn_sent:
            self.warn_sent.add(tk)
            how = (f"fell {fast_drop * 100:.0f}c in the last {FLIP_FAST_SECS}s" if fast_drop >= FLIP_WARN_FAST_DROP
                   else f"fell {drop_peak * 100:.0f}c from its high of {peak * 100:.0f}c")
            keep = " You are still in profit, so consider locking it in." if pnl > 0 else ""
            side_note(f"\u26A0\uFE0F {dot_of(name)} {LABEL} FLIP WARNING: {name} is falling",
                   f"{name} {how}, now ~{exit_bid * 100:.0f}c (entry {cost * 100:.0f}c, {pnl * 100:+.0f}c). "
                   f"The market may be flipping to {other} ({other_cost * 100:.0f}c).{keep}\n"
                   f"\u2694\uFE0F Pressure: {self.press_line()}\n"
                   f"Consider exiting now to protect your money. Stop level: {stop_price * 100:.0f}c. "
                   f"{mins(secs)} left. Alert only.")
            print(f"[{stamp()}] FLIP WARNING {name} {tk} exit={exit_bid:.2f} peak={peak:.2f}")
        elif not flipping and tk in self.warn_sent and drop_peak < 0.02:
            self.warn_sent.discard(tk)            # it recovered: allow a fresh warning later
        if secs <= END_WARN_SECS and tk not in self.end_sent:
            self.end_sent.add(tk)
            side_note(f"\u23F1\uFE0F {dot_of(name)} {LABEL} ENDING SOON: {name} still open",
                   f"{mins(secs)} left. Sell now at ~{exit_bid * 100:.0f}c, or hold to settlement "
                   f"(pays 100c if {name} wins, 0 if not).")
            return
        if now_t - self.last_hold.get(tk, 0) >= HOLD_SECS:
            self.last_hold[tk] = now_t
            cp = self.cur_press or 0
            against_txt = "\nPressure is AGAINST your side." if (name == "DOWN" and cp >= 40) or (name == "UP" and cp <= -40) else ""
            if rname == "TRENDING" and rdir == name:
                why = f"Steady {name} trend is with you. Hold toward the target."
            elif rname == "TRENDING":
                why = f"Steady {rdir} trend is AGAINST you. Don't add; consider cutting if it keeps falling."
            elif rname == "CHOPPY":
                why = (f"Choppy market: a dip can bounce back or keep falling. Don't hold past the stop "
                       f"({stop_price * 100:.0f}c). You'll get a FLIP WARNING if it turns fast.")
            else:
                why = "No clear trend yet. Hold for the target."
            side_note(f"\u270B {dot_of(name)} {LABEL} HOLD {name}",
                   f"Now ~{exit_bid * 100:.0f}c vs entry {cost * 100:.0f}c ({pnl * 100:+.0f}c). "
                   f"Target {target * 100:.0f}c | Stop {stop_price * 100:.0f}c.\n"
                   f"Danger: {danger}\n\u2694\uFE0F Pressure: {self.press_line()}{against_txt}\n{why}\n{mins(secs)} left.")

    def sit_out(self, m, reason):
        """Tell the group once per window that no call is coming yet, and why."""
        tk = m["ticker"]
        self.reason[tk] = reason
        secs = parse_time(m["close_time"]).timestamp() - time.time()
        if tk in self.called or tk in self.sat_out or not (MIN_SECS < secs <= MAX_SECS):
            return
        self.sat_out.add(tk)
        side_note(f"\u23F8\uFE0F Kalshi {LABEL}: SITTING OUT (for now)",
               f"No call yet, {mins(secs)} left. Reason: {reason}.\n"
               f"Wait: a call will be sent if the data clears before the window ends.")

    def stats_line(self):
        return self.ledger.stats()

    def act(self, tk, a, tries):
        dot = "\U0001F7E2" if a["name"] == "UP" else "\U0001F534"
        tag = lean_tag(a["p_win"] if a["name"] == "UP" else 1 - a["p_win"])[0]
        desc = f"{dot} {a['name']} x{a['count']} @ ~{a['cost']:.2f} (edge {a['edge']:+.2f}) on {tk} | {tag}"
        live_ok, why = (True, "") if not (self.send and self.gated) else self.ledger.gate()
        if not self.send or not live_ok:
            mode_tag = "PAPER" if self.send else "DRY RUN"
            self._say("gate" + tk, f"{mode_tag}: {desc}" + ("" if live_ok else f" | gate closed: {why}"), every=60)
            self.ledger.add_trade(tk, a)
            self.traded.add(tk)
            self.save()
            side_note(f"Kalshi {mode_tag} signal", desc)
            return
        res = self.api.place(tk, a["side"], a["price"], a["count"])
        try:
            filled = float(res.get("fill_count") or 0)
        except (TypeError, ValueError):
            filled = 0.0
        print(f"[{stamp()}] ORDER {desc} -> filled {res.get('fill_count')} of {a['count']}")
        log_line(CALIB_LOG, {"t": datetime.now(timezone.utc).isoformat(), "market": tk, "order": a, "response": res})
        if filled > 0:
            self.ledger.add_trade(tk, a)
            self.traded.add(tk)
            self.trades_today += 1
            try:
                self.refresh_balance()
            except Exception:
                pass
            notify("Kalshi order", f"{desc}\nFilled {res.get('fill_count')} of {a['count']}. Gate: {why or 'open'}")
        else:
            tries += 1
            self.attempts[tk] = (tries, time.time() + RETRY_SECS)
            if tries >= MAX_ATTEMPTS:
                self.traded.add(tk)
        self.save()

    def run(self):
        if not self.startup():
            return
        tg_warm()                      # open the Telegram connections now, not on the first alert
        self.feeds.start()
        self.watch.start()
        while True:
            t0 = time.time()
            try:
                if self.tick():
                    return
            except Exception as e:
                print(f"[{stamp()}] error: {e}")
                if time.time() - self._err_alert > 900:
                    self._err_alert = time.time()
                    notify("Kalshi bot error", str(e)[:300])
            if self.once:
                return
            time.sleep(max(0.0, POLL_SECS - (time.time() - t0)))


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--demo", action="store_true")
    g.add_argument("--live", action="store_true")
    ap.add_argument("--once", action="store_true")
    ap.add_argument("--stats", action="store_true")
    a = ap.parse_args()
    if a.stats:
        n, mean, se, bm, bk = Ledger(None).stats()
        ok, why = Ledger(None).gate()
        print(f"tracked trades: {n} | avg {mean * 100:+.2f}c/contract after fees (+/-{se * 100:.2f}c)")
        print(f"Brier: model {bm if bm is None else round(bm, 4)} vs market {bk if bk is None else round(bk, 4)}")
        oh, on = Ledger(None).open_stats()
        print(f"opening calls: {oh}/{on} correct")
        lg = Ledger(None)
        print(f"calls: {streak_text(lg.call_seq)}")
        print(f"scalps: {streak_text(lg.scalp_seq)}")
        print(f"snipes: {lg.snipe_record()}")
        print(f"live gate: {'OPEN' if ok else 'CLOSED'} ({why})")
        return
    key_id, key_path = os.environ.get("KALSHI_KEY_ID"), os.environ.get("KALSHI_KEY_PATH")
    key_text = os.environ.get("KALSHI_PRIVATE_KEY")
    if key_id and key_text and not key_path:
        key_path = "kalshi_key.pem"
        with open(key_path, "w") as f:
            f.write(key_text.replace("\\n", "\n").strip() + "\n")
        os.chmod(key_path, 0o600)
    if (a.demo or a.live) and not (key_id and key_path):
        raise SystemExit("Set KALSHI_KEY_ID and KALSHI_KEY_PATH first.")
    if a.live and input("LIVE mode places REAL orders (only while the proof gate is open). Type YES: ") != "YES":
        return
    api = Kalshi(PROD if not a.demo else DEMO, key_id, key_path)
    mode = "LIVE (gated)" if a.live else "DEMO" if a.demo else "DRY RUN (paper only)"
    print(f"Kalshi bot v3 ({SERIES}) | mode: {mode} | stake ${STAKE_USD:.2f}")
    if not a.once:
        notify("Kalshi bot v3 started", f"Mode: {mode}")
    try:
        Bot(api, send_orders=a.demo or a.live, gated=a.live, once=a.once).run()
    except KeyboardInterrupt:
        notify("Kalshi bot stopped", "Stopped manually.", block=True)
    except Exception as e:
        notify("Kalshi bot CRASHED", f"{type(e).__name__}: {str(e)[:300]}", block=True)
        raise
    finally:
        flush_alerts()


if __name__ == "__main__":
    main()
