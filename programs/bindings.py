"""Emit only compile-time public addresses for a matched pair of v5 binaries.

No RPC, signing or deployment. --rehearse uses disposable off-curve program
addresses. They cannot be installed by a live-cluster payer.
"""
import argparse
from pathlib import Path
from hashlib import sha256
import json
import sys
from solders.pubkey import Pubkey

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from keeper.protocol import FEE_WALLET, TOKEN_2022, SYSTEM, LOADER, pda, damm_addresses, unique_fields


def dummy_keys():
    def pub(label):
        for i in range(512):
            key = Pubkey.from_bytes(sha256(f"leanrwa-test-{label}-{i}".encode()).digest())
            if key.is_on_curve():
                return key
        raise RuntimeError("missing fixture identity")
    return dict(market=pda(SYSTEM,b"leanrwa-damm-rehearsal-router"),
                observer=pda(SYSTEM,b"leanrwa-damm-rehearsal-price"),
                x=pub('mint'),fee_wallet=pub('fee'))


def keys_for_build(raw=None):
    if raw is None:
        roles=dict(dummy_keys(), fee_wallet=FEE_WALLET)
    else:
        source=json.loads(raw,object_pairs_hook=unique_fields)
        if not isinstance(source,dict) or set(source)!={'cluster','market','observer','x','fee_wallet'} or source.pop('cluster') not in ('mainnet-beta','devnet'):
            raise ValueError('expected four public addresses and cluster (mainnet-beta or devnet)')
        roles={k:Pubkey.from_string(v) for k,v in source.items()}
        if roles["fee_wallet"] != FEE_WALLET:
            raise ValueError("fee_wallet differs from config/fee-wallet.txt")
        if any(not v.is_on_curve() or len(set(bytes(v)))<2 for v in roles.values()):
            raise ValueError("placeholder or invalid public identity")
        if any(v in dummy_keys().values() for v in roles.values()):
            raise ValueError("test binding")
    k=damm_addresses(roles['market'],roles['observer'],roles['x'],roles['fee_wallet'])
    if any(a in (TOKEN_2022, LOADER) for a in k.values()):
        raise ValueError("reserved address")
    return dict(ROUTER=k['market'],OBSERVER=k['observer'],X=k['x'],FEE_WALLET=roles['fee_wallet'],
                POOL=k['pool'],VAULT_X=k['rx'],VAULT_Y=k['ry'])


def devnet_bindings(raw, stocks):
    """Validate every binding before emitting a single line to the build scripts."""
    if json.loads(raw, object_pairs_hook=unique_fields).get("cluster") != "devnet":
        raise ValueError("expected devnet program bindings")
    config = json.loads(stocks, object_pairs_hook=unique_fields)
    pools = config.get("pools", [])
    if (config.get("cluster") != "devnet" or len(pools) != 8
            or [p.get("pool_id") for p in pools] != list(range(8))):
        raise ValueError("expected eight ordered devnet xStock mints")
    keys = keys_for_build(raw)
    mints = [Pubkey.from_string(p["mint"]) for p in pools]
    if len(set(mints)) != 8 or set(mints).intersection(keys.values()):
        raise ValueError("duplicate devnet binding")
    return dict(keys, **{f"XSTOCK_{i}": mint for i, mint in enumerate(mints)})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--rehearse", action="store_true")
    group.add_argument("--addresses", type=Path)
    group.add_argument("--devnet", action="store_true", help="Include all eight local test mints")
    args = parser.parse_args()
    if args.devnet:
        config = Path(__file__).resolve().parents[1] / "config"
        keys = devnet_bindings((config / "devnet.json").read_bytes(),
                               (config / "devnet-xstocks.json").read_bytes())
    else:
        keys = keys_for_build(None if args.rehearse else args.addresses.read_bytes())
    for name, value in keys.items():
        print(f"LEANRWA_{name}={value}")
