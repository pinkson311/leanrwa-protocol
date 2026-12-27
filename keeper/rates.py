"""Shared snapshot, price and accrual checks for the 520-byte observer feed."""

from collections.abc import Mapping
from fractions import Fraction
from struct import Struct

from solders.account import Account
from solders.pubkey import Pubkey

from .protocol import pda, require

READING = Struct("<5Q")
FEED_TAG = b"ATHREF02"


def _u64(value):
    return type(value) is int and 0 <= value < 2**64


def _key(keys, name):
    require(isinstance(keys, Mapping), "invalid role map")
    key = keys.get(name)
    require(isinstance(key, Pubkey), f"missing or invalid {name}")
    return key


def _read(accounts, key, owner, role):
    require(isinstance(accounts, Mapping), "invalid snapshot")
    acc = accounts.get(key)
    require(isinstance(acc, Account) and acc.owner == owner and not acc.executable
            and acc.lamports > 0, f"missing or invalid {role} account")
    return acc.data


def _reset(price, high):
    return price * 20 <= high * 17


def _region(price, high, reference):
    if price * 10 <= high * 9:
        return "burn"
    return "pause" if price * 100 < reference * 95 else "mint"


def sample_rate(price, high, reference, *, confirmed_ath=False):
    """Exact signed fraction of supply per second for one sample, before router rounding."""
    require(all(_u64(n) for n in (price, high, reference)) and 0 < price
            and (confirmed_ath or price <= high)
            and 0 < reference <= high and (not _reset(price, high) or reference == high),
            "invalid reference sample")
    region = _region(price, high, reference)
    if region == "burn":
        return Fraction(price - high, high * 10 * 6 * 3600)
    if region == "pause":
        return Fraction(0)
    if price <= reference:
        return Fraction(1, 1000 * 6 * 3600)
    return Fraction(price - reference, reference * 10 * 3 * 3600)


def read_feed(keys, accounts, now, *, tag=FEED_TAG, min_dt=30, max_dt=90, confirmed_ath=False):
    """Newest-first (time, price, high, prior, reference) records, empty before publication."""
    observer, key = _key(keys, "observer"), _key(keys, "price")
    require(key == pda(observer, b"price"), "wrong price PDA")
    raw = _read(accounts, key, observer, "price")
    return decode_feed(raw, now, tag=tag, min_dt=min_dt, max_dt=max_dt, confirmed_ath=confirmed_ath)


def decode_feed(raw, now, *, allow_stale=False, tag=FEED_TAG, min_dt=30, max_dt=90,
                confirmed_ath=False):
    """Only observation readiness may inspect an expired publication."""
    require(isinstance(raw, bytes) and len(raw) == 520 and _u64(now), "invalid live feed size or clock")
    if not any(raw):
        return ()
    require(raw[512:] == tag and raw[:32] == raw[32:64], "invalid live feed header or tag")
    rows = []
    for i, row in enumerate(READING.iter_unpack(raw[32:512])):
        if not any(row):
            continue
        at, price, high, prior, reference = row
        valid_high = (prior <= high <= max(price, prior)) if confirmed_ath else (high == max(price, prior))
        require(i == len(rows) and at and price and prior and valid_high,
                "invalid live publication")
        require(0 < reference <= prior and (not _reset(price, high) or reference == high),
                "invalid live reference")
        if rows:
            newer_at, p, h, newer_prior, newer_ref = rows[-1]
            require(min_dt <= newer_at - at <= max_dt and high == newer_prior,
                    "discontinuous live publications")
            # The oldest visible row can follow a gap or a history rollover.
            # Only a reset on the newer publication can change its reference.
            require(newer_ref == (h if _reset(p, h) else reference), "invalid reference transition")
        rows.append(row)
    require(rows and rows[0][0] <= now and (allow_stale or now - rows[0][0] <= max_dt),
            "empty, stale or future live feed")
    return tuple(rows)


def accrual_intervals(keys, accounts, now, tick, *, tag=FEED_TAG, min_dt=30, max_dt=90,
                      confirmed_ath=False):
    """After the version-specific time check, clip the latest rate region to 300 seconds."""
    rows = read_feed(keys, accounts, now, tag=tag, min_dt=min_dt, max_dt=max_dt,
                     confirmed_ath=confirmed_ath)
    require(rows, "unpublished live feed")
    require(rows[0][2] >= tick.high, "regressed high")
    start, end = max(tick.last, now - 300), now
    intervals = []
    current = _region(rows[0][1], rows[0][2], rows[0][4])
    for at, price, high, prior, reference in rows:
        if end <= start or _region(price, high, reference) != current:
            break
        intervals.append((max(start, at), end, price, high, prior, reference))
        end = at
    return tuple(reversed(intervals))
