"""Read-only mainnet preflight check for LeanRWA Hybrid Permanent Community LP."""
import argparse
from base64 import b64decode
from hashlib import sha256
from json import dumps, loads
from pathlib import Path
from struct import unpack_from
from urllib.request import Request, urlopen

from client import CFG, CP, X, Y, derive_pool_pdas, pda
from solders.pubkey import Pubkey

LOADER = Pubkey.from_string("BPFLoaderUpgradeab1e11111111111111111111111")
DEFAULT_REF_POOL = Pubkey.from_string("3tsdKCV9ZW3SkjXy1ZPdNL3JenMEgDr6ZnF6khT23MVu")
CONFIG_DISCRIMINATOR = bytes([155, 12, 170, 224, 30, 250, 204, 130])
FEE_NUMERATOR = 20_000_000
DAMM_HASH = "d4fc8fcaab6d71d1515be7350324d5b767ccc3a68d16fd272809503b79e3c72f"
DEFAULT_RPCS = ("https://solana-rpc.publicnode.com", "https://api.mainnet-beta.solana.com")


def spot_from_root(root: int) -> int:
    scaled = root * 1000
    return (scaled * scaled) >> 128


def check_opening_root(opening_root: int, ref_pool_data: bytes, ref_pool_owner: str, max_spot_diff_bps: int) -> tuple[int, int]:
    require(ref_pool_owner == str(CP) and len(ref_pool_data) >= 1112, "Invalid reference pool account")
    ref_root = int.from_bytes(ref_pool_data[456:472], "little", signed=False)
    spot_open = spot_from_root(opening_root)
    spot_ref = spot_from_root(ref_root)
    require(spot_open > 0 and spot_ref > 0, "Opening or reference pool spot is zero")
    diff = abs(spot_open - spot_ref)
    require(
        diff * 10_000 <= spot_ref * max_spot_diff_bps,
        f"Opening root spot {spot_open} diverges from ref pool spot {spot_ref} by > {max_spot_diff_bps} bps",
    )
    return spot_open, spot_ref


def rpc_call(method, params, rpc_url=None):
    body = dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    urls = (rpc_url,) if rpc_url else DEFAULT_RPCS
    last = None
    for url in urls:
        try:
            req = Request(url, body, {"Content-Type": "application/json", "User-Agent": "Mozilla/5.0"})
            with urlopen(req, timeout=30) as resp:
                payload = loads(resp.read())
            if "error" not in payload:
                return payload["result"]
            last = RuntimeError(payload["error"])
        except Exception as exc:
            last = exc
    raise last


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def raw(account):
    return b64decode(account["data"][0], validate=True)


def check(
    rpc_url=None,
    binary=None,
    expected_sha256=None,
    expected_len=None,
    config_str=None,
    opening_root=None,
    ref_pool_str=None,
    max_spot_diff_bps=500,
):
    if rpc_url is not None:
        require(rpc_url.startswith("https://"), "--rpc must start with https://")
    require(0 <= max_spot_diff_bps <= 5000, "--max-spot-diff-bps must be between 0 and 5000")
    if binary is not None:
        data = Path(binary).read_bytes()
        if expected_len is not None:
            require(len(data) == expected_len, f"Binary length mismatch: {len(data)} != {expected_len}")
        if expected_sha256 is not None:
            actual = sha256(data).hexdigest()
            require(actual == expected_sha256, f"Binary SHA-256 mismatch: {actual} != {expected_sha256}")
    cfg_key = Pubkey.from_string(config_str) if config_str else CFG
    ref_pool_key = Pubkey.from_string(ref_pool_str) if ref_pool_str else DEFAULT_REF_POOL
    require(
        rpc_call("getGenesisHash", [], rpc_url) == "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d",
        "Wrong cluster",
    )
    venue, vx, vy = derive_pool_pdas(cfg_key)
    program_data = pda(LOADER, CP)
    keys = [CP, program_data, cfg_key, venue, vx, vy]
    if opening_root is not None:
        keys.append(ref_pool_key)
    result = rpc_call(
        "getMultipleAccounts",
        [list(map(str, keys)), {"encoding": "base64", "commitment": "finalized"}],
        rpc_url,
    )
    values = result["value"]
    cp, binary_acc, cfg, pool, rx_acc, ry_acc = values[:6]
    require(
        cp["executable"]
        and cp["owner"] == str(LOADER)
        and raw(cp) == bytes([2, 0, 0, 0]) + bytes(program_data),
        "Unexpected DAMM program",
    )
    require(
        binary_acc["owner"] == str(LOADER)
        and raw(binary_acc)[:4] == bytes([3, 0, 0, 0])
        and sha256(raw(binary_acc)[45:]).hexdigest() == DAMM_HASH,
        "DAMM binary changed — retest before deploying",
    )
    require(cfg is not None and cfg["owner"] == str(CP), "Missing or invalid Meteora config")
    cfg_bytes = raw(cfg)
    require(
        len(cfg_bytes) == 328
        and cfg_bytes[:8] == CONFIG_DISCRIMINATOR
        and unpack_from("<Q", cfg_bytes, 72)[0] == FEE_NUMERATOR
        and cfg_bytes[80:105] == bytes(25)
        and cfg_bytes[201] == 1,
        "Config is not a 2% static OnlyB Meteora DAMM v2 config",
    )
    require(
        all(
            v is None or (v["owner"] == str(Pubkey.default()) and not raw(v))
            for v in (pool, rx_acc, ry_acc)
        ),
        "Pool or vault already initialized",
    )
    spot_note = ""
    if opening_root is not None:
        ref_acc = values[6]
        require(ref_acc is not None, f"Reference pool {ref_pool_key} missing on chain")
        spot_open, spot_ref = check_opening_root(opening_root, raw(ref_acc), ref_acc["owner"], max_spot_diff_bps)
        spot_note = f" Opening spot {spot_open} matches ref pool {ref_pool_key} spot {spot_ref} (<= {max_spot_diff_bps} bps)."
    print(
        f"Finalized slot {result['context']['slot']}: DAMM & 2% static OnlyB config {cfg_key} match; "
        f"derived pool {venue} and vaults uninitialized.{spot_note}"
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rpc", default=None, help="Exact HTTPS mainnet RPC URL (no fallback when set)")
    p.add_argument("--config", default=str(CFG), help="Meteora 2% static OnlyB config pubkey")
    p.add_argument("--binary", default=None, help="Optional path to community_lp.so to verify")
    p.add_argument("--expected-sha256", default=None, help="Expected SHA-256 hex digest of --binary")
    p.add_argument("--expected-len", type=int, default=None, help="Expected byte length of --binary")
    p.add_argument("--root", type=int, default=None, help="Optional proposed Tag 0 opening Q64.64 sqrt_price to check against --ref-pool")
    p.add_argument("--ref-pool", default=str(DEFAULT_REF_POOL), help="Reference Meteora DAMM v2 pool for --root spot check (default: Pool #1)")
    p.add_argument("--max-spot-diff-bps", type=int, default=500, help="Max allowed opening spot divergence in bps (default: 500 = 5%%)")
    args = p.parse_args()
    check(
        args.rpc,
        args.binary,
        args.expected_sha256,
        args.expected_len,
        args.config,
        args.root,
        args.ref_pool,
        args.max_spot_diff_bps,
    )


if __name__ == "__main__":
    main()
