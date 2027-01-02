"""End-to-end LiteSVM verification of LeanRWA Hybrid Permanent Community LP against real mainnet Meteora DAMM v2."""
from base64 import b64decode
from hashlib import sha256
import json
import math
from pathlib import Path
from struct import pack, unpack_from
import sys

from solders.account import Account
from solders.compute_budget import set_compute_unit_limit
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.rent import Rent
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from client import (
    AUTH,
    CFG,
    COMPOUND_CAP_DIVISOR,
    CP,
    EVENT,
    FEE_WALLET,
    HIGH,
    LOADER,
    LOW,
    MIN_POSITION,
    POOL,
    RESCUE_DELAY,
    RX,
    RY,
    TOKEN,
    X,
    Y,
    ata,
    claimable_b,
    derive_pool_pdas,
    ix_add_member,
    ix_add_permanent,
    ix_claim_member,
    ix_claim_member_reward,
    ix_claim_vault,
    ix_close_member,
    ix_compound,
    ix_init,
    ix_lock_member,
    ix_remove_member,
    ix_rescue_compound,
    member_keys,
    pda,
    vault_keys,
    word,
)

DEFAULT_LOCAL = HERE.parents[2] / ".local"
DAMM_HASH = "d4fc8fcaab6d71d1515be7350324d5b767ccc3a68d16fd272809503b79e3c72f"
IX_SWAP2 = bytes([65, 75, 63, 76, 235, 91, 91, 136])
OBSERVER = Pubkey.from_string("48uY62U55Xztip8ATK1Nr2iJsYGerHYGQuh5J3fxcHCe")
Q64 = 1 << 64

wrapper = Path(sys.argv[1] if len(sys.argv) > 1 else DEFAULT_LOCAL / "community_lp.so").read_bytes()
damm = Path(sys.argv[2] if len(sys.argv) > 2 else DEFAULT_LOCAL / "damm-current-readonly.so").read_bytes()
assert sha256(damm).hexdigest() == DAMM_HASH, "DAMM SHA-256 mismatch"
assert wrapper[16:20] == bytes([3, 0, 247, 0]) and wrapper[48:52] == bytes([3, 0, 0, 0]), "Not sBPF v3"

pid = Keypair().pubkey()
fixtures = json.loads((HERE / "public.json").read_text())
price_key = pda(OBSERVER, b"price")
price_raw = b64decode(fixtures[str(price_key)]["data"][0])
BASE_TS = unpack_from("<Q", price_raw, 0)[0]
MEDIAN = unpack_from("<Q", price_raw, 8)[0]
# sqrt_price Q64.64 corresponding to exact MEDIAN lamports/LRWA (X=6 dec, Y=9 dec -> factor 1000)
INIT_ROOT = math.isqrt((MEDIAN * (1 << 128)) // 1_000_000)

vm = LiteSVM()
vm.set_rent(Rent(3480))
vm.add_program(CP, damm)
vm.add_program(pid, wrapper)
vm.warp_to_slot(489_000_000)
# Intentionally skip Observer price account so every test proves 100% Pool #1 independence!
for k, item in fixtures.items():
    if item["owner"] == str(OBSERVER) or k == str(price_key):
        continue
    vm.set_account(
        Pubkey.from_string(k),
        Account(item["lamports"], b64decode(item["data"][0]), Pubkey.from_string(item["owner"])),
    )
assert vm.get_account(price_key) is None, "Observer must NOT be loaded"

def set_clock(offset: int):
    c = vm.get_clock()
    c.unix_timestamp = BASE_TS + offset
    vm.set_clock(c)

def set_token_ata(owner: Pubkey, mint: Pubkey, amount: int) -> Pubkey:
    key = ata(owner, mint)
    rent = vm.minimum_balance_for_rent_exemption(165)
    is_native = 1 if mint == Y else 0
    buf = bytearray(165)
    buf[0:32] = bytes(mint)
    buf[32:64] = bytes(owner)
    buf[64:72] = pack("<Q", amount)
    buf[108] = 1
    buf[109:113] = pack("<I", is_native)
    buf[113:121] = pack("<Q", rent if is_native else 0)
    lamports = rent + (amount if is_native else 0)
    vm.set_account(key, Account(lamports, bytes(buf), TOKEN))
    return key

def token_bal(key: Pubkey) -> int:
    acc = vm.get_account(key)
    assert acc is not None, f"Missing token account {key}"
    return unpack_from("<Q", bytes(acc.data), 64)[0]

def fund(kp: Keypair, sol_lamports: int = 50_000_000_000):
    vm.airdrop(kp.pubkey(), sol_lamports)

def send_ok(ixs: list[Instruction], signers: list[Keypair], label: str, cu_limit: int = 800_000):
    vm.expire_blockhash()
    tx = Transaction.new_signed_with_payer(
        [set_compute_unit_limit(cu_limit), *ixs],
        signers[0].pubkey(),
        signers,
        vm.latest_blockhash(),
    )
    res = vm.send_transaction(tx)
    if isinstance(res, FailedTransactionMetadata):
        raise AssertionError(f"{label} FAILED: {res.err()} | logs={res.meta().logs()}")
    cu = res.compute_units_consumed()
    print(f"  [OK] {label:38s} | CU={cu:7d}")
    return res

def send_err(ixs: list[Instruction], signers: list[Keypair], label: str, want_substr: str, cu_limit: int = 800_000):
    vm.expire_blockhash()
    tx = Transaction.new_signed_with_payer(
        [set_compute_unit_limit(cu_limit), *ixs],
        signers[0].pubkey(),
        signers,
        vm.latest_blockhash(),
    )
    res = vm.send_transaction(tx)
    if not isinstance(res, FailedTransactionMetadata):
        raise AssertionError(f"{label} unexpectedly SUCCEEDED!")
    err_s = str(res.err())
    assert want_substr in err_s, f"{label}: got {err_s}, expected substring {want_substr}"
    print(f"  [REJECT OK] {label:31s} | {err_s}")

def swap_b_to_a(trader: Keypair, wsol_in: int, label: str):
    in_ata = ata(trader.pubkey(), Y)
    out_ata = ata(trader.pubkey(), X)
    data = IX_SWAP2 + pack("<QQB", wsol_in, 1, 0)
    ix = Instruction(
        CP,
        data,
        [
            AccountMeta(AUTH, False, False),
            AccountMeta(POOL, False, True),
            AccountMeta(in_ata, False, True),
            AccountMeta(out_ata, False, True),
            AccountMeta(RX, False, True),
            AccountMeta(RY, False, True),
            AccountMeta(X, False, False),
            AccountMeta(Y, False, False),
            AccountMeta(trader.pubkey(), True, False),
            AccountMeta(TOKEN, False, False),
            AccountMeta(TOKEN, False, False),
            AccountMeta(CP, False, False),
            AccountMeta(EVENT, False, False),
            AccountMeta(CP, False, False),
        ],
    )
    return send_ok([ix], [trader], label)

def swap_a_to_b(trader: Keypair, lrwa_in: int, label: str):
    in_ata = ata(trader.pubkey(), X)
    out_ata = ata(trader.pubkey(), Y)
    data = IX_SWAP2 + pack("<QQB", lrwa_in, 1, 0)
    ix = Instruction(
        CP,
        data,
        [
            AccountMeta(AUTH, False, False),
            AccountMeta(POOL, False, True),
            AccountMeta(in_ata, False, True),
            AccountMeta(out_ata, False, True),
            AccountMeta(RX, False, True),
            AccountMeta(RY, False, True),
            AccountMeta(X, False, False),
            AccountMeta(Y, False, False),
            AccountMeta(trader.pubkey(), True, False),
            AccountMeta(TOKEN, False, False),
            AccountMeta(TOKEN, False, False),
            AccountMeta(CP, False, False),
            AccountMeta(EVENT, False, False),
            AccountMeta(CP, False, False),
        ],
    )
    return send_ok([ix], [trader], label)

def vault_pos_state():
    vk = vault_keys(pid)
    d = bytes(vm.get_account(vk["vault_pos"]).data)
    return word(d, 152), word(d, 168), word(d, 184)

def member_pos_state(user: Pubkey):
    mk = member_keys(pid, user)
    d = bytes(vm.get_account(mk["pos"]).data)
    return word(d, 152), word(d, 168), word(d, 184), unpack_from("<Q", d, 144)[0]

def vault_acct_state():
    vk = vault_keys(pid)
    d = bytes(vm.get_account(vk["vault"]).data)
    assert len(d) == 240 and d[:8] == b"LRWLPV03", f"Unexpected vault layout: {len(d)} {d[:8]}"
    return {
        "last_vault_claim": unpack_from("<Q", d, 40)[0],
        "last_compound": unpack_from("<Q", d, 48)[0],
        "total_to_fee_wallet": unpack_from("<Q", d, 56)[0],
        "total_to_compound": unpack_from("<Q", d, 64)[0],
        "total_compounded_wsol": unpack_from("<Q", d, 72)[0],
        "total_locked_added": word(d, 80),
        "total_direct_compound_y": unpack_from("<Q", d, 96)[0],
        "pool": Pubkey.from_bytes(d[104:136]),
        "rx": Pubkey.from_bytes(d[136:168]),
        "ry": Pubkey.from_bytes(d[168:200]),
        "cfg": Pubkey.from_bytes(d[200:232]),
        "total_rescued_wsol": unpack_from("<Q", d, 232)[0],
    }

def set_program_data(target_vm: LiteSVM, target_pid: Pubkey, authority: Pubkey):
    pd_key = pda(LOADER, target_pid)
    buf = bytearray(45)
    buf[0:4] = pack("<I", 3)
    buf[12] = 1
    buf[13:45] = bytes(authority)
    target_vm.set_account(pd_key, Account(target_vm.minimum_balance_for_rent_exemption(45), bytes(buf), LOADER))

def pool_active_y() -> int:
    pd = bytes(vm.get_account(POOL).data)
    return (word(pd, 360) * (word(pd, 456) - LOW)) >> 128

def assert_fee_accounting(label: str):
    vs_now = vault_acct_state()
    bal_y = token_bal(vault_keys(pid)["compound_y"])
    lhs = bal_y + vs_now["total_compounded_wsol"] + vs_now["total_rescued_wsol"]
    rhs = vs_now["total_to_compound"] + vs_now["total_direct_compound_y"]
    assert lhs == rhs, f"{label}: fee accounting mismatch {lhs} != {rhs} (bal={bal_y}, vs={vs_now})"

def read_pool_root() -> int:
    return word(bytes(vm.get_account(POOL).data), 456)

def inv_xy(l: int, s: int) -> tuple[int, int]:
    LOW = 4_295_048_016
    HIGH = 79_226_673_521_066_979_257_578_248_091
    x = ((l * (HIGH - s)) // HIGH) // s + 1
    y = ((l * (s - LOW)) >> 128) + 1
    return x, y

print(f"=== LiteSVM Verification: pid={pid}, MEDIAN={MEDIAN}, INIT_ROOT={INIT_ROOT} ===")
set_clock(0)

creator = Keypair()
alice = Keypair()
bob = Keypair()
trader = Keypair()
keeper = Keypair()
donor = Keypair()
for kp in (creator, alice, bob, trader, keeper, donor):
    fund(kp)

set_token_ata(creator.pubkey(), X, 200_000_000_000) # 200K LRWA
set_token_ata(creator.pubkey(), Y, 20_000_000_000)  # 20 wSOL
set_token_ata(alice.pubkey(), X, 100_000_000_000)
set_token_ata(alice.pubkey(), Y, 20_000_000_000)
set_token_ata(bob.pubkey(), X, 100_000_000_000)
set_token_ata(bob.pubkey(), Y, 20_000_000_000)
set_token_ata(donor.pubkey(), X, 100_000_000_000)
set_token_ata(donor.pubkey(), Y, 10_000_000_000)
set_token_ata(trader.pubkey(), X, 100_000_000_000)
set_token_ata(trader.pubkey(), Y, 20_000_000_000)
fw_x_ata = set_token_ata(FEE_WALLET, X, 0)
fw_y_ata = set_token_ata(FEE_WALLET, Y, 0)
set_program_data(vm, pid, creator.pubkey())

# Pick seed L giving ~5 SOL + ~13.3K LRWA at MEDIAN
seed_l = (5_000_000_000 << 128) // (INIT_ROOT - 4_295_048_016)
seed_x, seed_y = inv_xy(seed_l, INIT_ROOT)
print(f"Seed L={seed_l} (~{seed_x/1e6:.1f} LRWA + {seed_y/1e9:.3f} wSOL)")

# 0. M3 negative test: unauthorized caller (non-upgrade-authority) cannot init
send_err(
    [ix_init(pid, alice.pubkey(), seed_l, seed_x * 2, seed_y * 2, BASE_TS + 60, INIT_ROOT)],
    [alice],
    "init unauthorized caller (M3)",
    "MissingRequiredSignature",
)

# 1. Negative test: bad Meteora config (wrong fee numerator) rejected in dynamic init
bad_cfg_kp = Keypair()
bad_cfg_buf = bytearray(b64decode(fixtures[str(CFG)]["data"][0]))
bad_cfg_buf[72:80] = pack("<Q", 10_000_000) # 1% instead of 2%
vm.set_account(bad_cfg_kp.pubkey(), Account(fixtures[str(CFG)]["lamports"], bytes(bad_cfg_buf), CP))
send_err(
    [ix_init(pid, creator.pubkey(), seed_l, seed_x * 2, seed_y * 2, BASE_TS + 60, INIT_ROOT, cfg=bad_cfg_kp.pubkey())],
    [creator],
    "init non-2% config rejected (M-1)",
    "InvalidAccountData",
)

# 2. Tag 0: Init Pool (dynamic 2% config, NO Observer) + Vault + permanent lock forever
send_ok(
    [ix_init(pid, creator.pubkey(), seed_l, seed_x + 100, seed_y + 100, BASE_TS + 60, INIT_ROOT)],
    [creator],
    "Tag 0: init + perm lock (no Observer)",
)
u, v, lk = vault_pos_state()
assert (u, v, lk) == (0, 0, seed_l), (u, v, lk)
vs0 = vault_acct_state()
assert (vs0["pool"], vs0["rx"], vs0["ry"], vs0["cfg"], vs0["total_rescued_wsol"]) == (POOL, RX, RY, CFG, 0)
print(f"  Vault after init: unlocked={u}, vested={v}, permanent_locked={lk}, pool={vs0['pool']}")

# 3. Negative test: dust member add rejected
send_err(
    [ix_add_member(pid, alice.pubkey(), MIN_POSITION - 1, 1000, 1000, BASE_TS + 60)],
    [alice],
    "add_member dust L",
    "Custom(6)",
)

# 4. Tag 1: Alice adds LP (~2 SOL eq), Bob adds LP (~1 SOL eq)
cur_root = read_pool_root()
alice_l = (2_000_000_000 << 128) // (cur_root - 4_295_048_016)
ax_req, ay_req = inv_xy(alice_l, cur_root)
send_ok(
    [ix_add_member(pid, alice.pubkey(), alice_l, ax_req + 10, ay_req + 10, BASE_TS + 60)],
    [alice],
    "Tag 1: Alice add_member (fresh)",
)
bob_l = (1_000_000_000 << 128) // (cur_root - 4_295_048_016)
bx_req, by_req = inv_xy(bob_l, cur_root)
send_ok(
    [ix_add_member(pid, bob.pubkey(), bob_l, bx_req + 10, by_req + 10, BASE_TS + 60)],
    [bob],
    "Tag 1: Bob add_member (fresh)",
)

# 5. Swap to generate 2% OnlyB wSOL fees (keep spot near median with balanced buy + sell)
swap_b_to_a(trader, 1_000_000_000, "swap2: buy 1.0 SOL -> LRWA")
lrwa_bought = token_bal(ata(trader.pubkey(), X)) - 100_000_000_000
swap_a_to_b(trader, lrwa_bought, "swap2: sell back LRWA -> SOL")

# 6. Negative test: early claim rejected before 300s cooldown
set_clock(100)
send_err([ix_claim_vault(pid)], [keeper], "claim_vault before 300s", "Custom(1)")
send_err([ix_claim_member(pid, alice.pubkey())], [keeper], "claim_member before 300s", "Custom(1)")

# 7. Advance 301s -> test permissionless Tag 5 (claim_vault) & Tag 3 (claim_member) 50/50 split!
set_clock(301)
vk = vault_keys(pid)
pool_d = bytes(vm.get_account(POOL).data)
vpos_d = bytes(vm.get_account(vk["vault_pos"]).data)
v_due = claimable_b(pool_d, vpos_d, locked=True)
assert v_due > 0, f"Expected vault fees > 0, got {v_due}"
fw_before = token_bal(fw_y_ata)
cy_before = token_bal(vk["compound_y"])
send_ok([ix_claim_vault(pid)], [keeper], "Tag 5: claim_vault (permissionless)")
fw_got = token_bal(fw_y_ata) - fw_before
cy_got = token_bal(vk["compound_y"]) - cy_before
assert fw_got + cy_got == v_due and cy_got == v_due // 2 and fw_got == v_due - v_due // 2
print(f"  Vault fee split OK: due={v_due} -> fee_wallet={fw_got}, compound_y={cy_got}")

# Alice claim (permissionless via keeper!)
alice_mk = member_keys(pid, alice.pubkey())
apos_d = bytes(vm.get_account(alice_mk["pos"]).data)
a_due = claimable_b(bytes(vm.get_account(POOL).data), apos_d, locked=False)
assert a_due > 0
a_y_before = token_bal(ata(alice.pubkey(), Y))
cy_before = token_bal(vk["compound_y"])
send_ok([ix_claim_member(pid, alice.pubkey())], [keeper], "Tag 3: claim_member Alice (50/50)")
a_got = token_bal(ata(alice.pubkey(), Y)) - a_y_before
cy_got_a = token_bal(vk["compound_y"]) - cy_before
assert a_got + cy_got_a == a_due and cy_got_a == a_due // 2 and a_got == a_due - a_due // 2
print(f"  Alice fee split OK: due={a_due} -> alice={a_got}, compound_y={cy_got_a}")

# Empty claim immediately rejected (or early)
send_err([ix_claim_vault(pid)], [keeper], "claim_vault immediate repeat", "Custom(1)")
set_clock(650)
send_err([ix_claim_vault(pid)], [keeper], "claim_vault empty", "Custom(2)")

# 8. Tag 6: Permissionless Compound (100% Pool #1 independent, 1% active wSOL cap)
swap_b_to_a(trader, 500_000_000, "swap2: buy 0.5 SOL (round 2)")
lrwa_b2 = token_bal(ata(trader.pubkey(), X)) - 100_000_000_000
swap_a_to_b(trader, lrwa_b2, "swap2: sell back 0.5 SOL (round 2)")
set_clock(1000)
send_ok([ix_claim_vault(pid)], [keeper], "Tag 5: claim_vault (round 2)")
send_ok([ix_claim_member(pid, bob.pubkey())], [keeper], "Tag 3: claim_member Bob (50/50)")

cy_pre = token_bal(vk["compound_y"])
_, _, lk_pre = vault_pos_state()
send_ok([ix_compound(pid)], [keeper], "Tag 6: compound #1 (buy+add+lock)")
u1, v1, lk1 = vault_pos_state()
cy_post1 = token_bal(vk["compound_y"])
assert u1 == 0 and v1 == 0 and lk1 > lk_pre and cy_post1 < cy_pre
print(f"  Compound #1 OK: locked {lk_pre} -> {lk1} (+{lk1-lk_pre}), compound_y {cy_pre} -> {cy_post1}")

# Test repeated Tag 6 compound #2 explicitly after more swaps & fee claim!
swap_b_to_a(trader, 600_000_000, "swap2: buy 0.6 SOL (round 3)")
lrwa_b3 = token_bal(ata(trader.pubkey(), X)) - 100_000_000_000
swap_a_to_b(trader, lrwa_b3, "swap2: sell back 0.6 SOL (round 3)")
set_clock(1400)
send_ok([ix_claim_vault(pid)], [keeper], "Tag 5: claim_vault (round 3)")
cy_pre2 = token_bal(vk["compound_y"])
assert cy_pre2 > 1_000_000
send_ok([ix_compound(pid)], [keeper], "Tag 6: compound #2 (repeat lock)")
u2, v2, lk2 = vault_pos_state()
assert u2 == 0 and v2 == 0 and lk2 > lk1
print(f"  Compound #2 OK: locked {lk1} -> {lk2} (+{lk2-lk1}), compound_y {cy_pre2} -> {token_bal(vk['compound_y'])}")

# 10. Tag 7: Permissionless add_permanent donation!
cur_root = read_pool_root()
don_l = (500_000_000 << 128) // (cur_root - 4_295_048_016)
dx_req, dy_req = inv_xy(don_l, cur_root)
_, _, lk_before_don = vault_pos_state()
send_ok(
    [ix_add_permanent(pid, donor.pubkey(), don_l, dx_req + 10, dy_req + 10, BASE_TS + 1500)],
    [donor],
    "Tag 7: add_permanent donation",
)
ud, vd, lkd = vault_pos_state()
assert ud == 0 and vd == 0 and lkd == lk_before_don + don_l
print(f"  add_permanent OK: locked {lk_before_don} -> {lkd} (+{don_l})")

# 11. Negative security checks: wrong fee_wallet ATA, expired deadline, spoofed oracle, dust remove, wrong signer
bad_fw_ix = ix_claim_vault(pid)
bad_metas = list(bad_fw_ix.accounts)
bad_metas[9] = AccountMeta(ata(bob.pubkey(), Y), False, True)
send_err(
    [Instruction(pid, bad_fw_ix.data, bad_metas)],
    [keeper],
    "claim_vault wrong fee_wallet",
    "InvalidSeeds",
)
send_err(
    [ix_add_permanent(pid, donor.pubkey(), don_l, dx_req + 10, dy_req + 10, BASE_TS + 100)],
    [donor],
    "add_permanent expired deadline",
    "Custom(5)",
)
# Reject Alice leaving dust < MIN_POSITION (with non-zero min_x/min_y)
send_err(
    [ix_remove_member(pid, alice.pubkey(), alice_l - 1, 1, 1, BASE_TS + 1500)],
    [alice],
    "remove_member leaving dust",
    "Custom(6)",
)
# Unauthorized remove by Bob using Alice's user pubkey (not signed on-chain) rejected
unauth_rm = ix_remove_member(pid, alice.pubkey(), alice_l, 1, 1, BASE_TS + 1500)
unauth_metas = list(unauth_rm.accounts)
unauth_metas[0] = AccountMeta(alice.pubkey(), False, False)
send_err(
    [Instruction(pid, unauth_rm.data, unauth_metas)],
    [bob],
    "remove_member wrong signer",
    "MissingRequiredSignature",
)
# Reject claim_member with alternate user_y when user did not sign
bad_cm = ix_claim_member(pid, bob.pubkey(), user_signed=False, user_y=ata(alice.pubkey(), Y))
send_err([bad_cm], [keeper], "claim_member unsigned alt dst", "InvalidSeeds")

# Alice removes 100%, then claims remaining booked fees (after cooldown), then closes position!
send_ok(
    [ix_remove_member(pid, alice.pubkey(), alice_l, 1, 1, BASE_TS + 1500)],
    [alice],
    "Tag 2: Alice remove 100% LP",
)
au, av, alk, apend = member_pos_state(alice.pubkey())
assert au == 0 and av == 0 and alk == 0
if apend > 0:
    # Cannot close with unpaid fees
    send_err([ix_close_member(pid, alice.pubkey())], [alice], "close_member with unpaid fee", "Custom(3)")
    set_clock(1800)
    send_ok([ix_claim_member(pid, alice.pubkey())], [keeper], "Tag 3: Alice final fee claim")
send_ok([ix_close_member(pid, alice.pubkey())], [alice], "Tag 4: Alice close_member + rent")
assert vm.get_account(alice_mk["member"]) is None or len(bytes(vm.get_account(alice_mk["member"]).data)) == 0

# Also test Bob partial remove (50%) + claim remaining + compound cap when compound_y > 2% pool_y!
bob_half = bob_l // 2
send_ok(
    [ix_remove_member(pid, bob.pubkey(), bob_half, 1, 1, BASE_TS + 1900)],
    [bob],
    "Tag 2: Bob partial remove 50%",
)
bu, bv, blk, bpend = member_pos_state(bob.pubkey())
assert bu == bob_l - bob_half and bv == 0 and blk == 0
# Test compound rejects when compound_y < MIN_COMPOUND_WSOL (100_000 lamports)
cy_acc_small = vm.get_account(vk["compound_y"])
cy_small_buf = bytearray(bytes(cy_acc_small.data))
cy_small_buf[64:72] = pack("<Q", 50_000)
vm.set_account(
    vk["compound_y"],
    Account(cy_acc_small.lamports - (token_bal(vk["compound_y"]) - 50_000), bytes(cy_small_buf), TOKEN),
)
set_clock(1900)
send_err([ix_compound(pid)], [keeper], "compound below min wSOL", "Custom(2)")

# Test compound succeeds even with direct LRWA donation into compound_x (no DoS)
cx_acc = vm.get_account(vk["compound_x"])
cx_buf = bytearray(bytes(cx_acc.data))
cx_pre_don = unpack_from("<Q", cx_buf, 64)[0]
cx_buf[64:72] = pack("<Q", cx_pre_don + 500_000_000) # +500 LRWA donated
vm.set_account(vk["compound_x"], Account(cx_acc.lamports, bytes(cx_buf), TOKEN))

# Also test compound cap (>1% pool active wSOL): deposit 1 wSOL into compound_y, verify spent <= pool_y // 100!
cy_acc = vm.get_account(vk["compound_y"])
cy_buf = bytearray(bytes(cy_acc.data))
cy_bal = unpack_from("<Q", cy_buf, 64)[0]
cy_buf[64:72] = pack("<Q", cy_bal + 1_000_000_000)
vm.set_account(vk["compound_y"], Account(cy_acc.lamports + 1_000_000_000, bytes(cy_buf), TOKEN))

# Test fee accrual preservation across BOTH add_permanent AND compound:
swap_b_to_a(trader, 300_000_000, "swap2: buy 0.3 SOL (fee accrual)")
lrwa_b4 = token_bal(ata(trader.pubkey(), X)) - 100_000_000_000
swap_a_to_b(trader, lrwa_b4, "swap2: sell back 0.3 SOL (accrual)")
due_before_ops = claimable_b(
    bytes(vm.get_account(POOL).data),
    bytes(vm.get_account(vk["vault_pos"]).data),
    locked=True,
)
assert due_before_ops > 0
cur_root = read_pool_root()
don2_l = (200_000_000 << 128) // (cur_root - 4_295_048_016)
d2x, d2y = inv_xy(don2_l, cur_root)
send_ok(
    [ix_add_permanent(pid, donor.pubkey(), don2_l, d2x + 10, d2y + 10, BASE_TS + 2000)],
    [donor],
    "Tag 7: add_permanent keeps fees",
)
due_after_don = claimable_b(
    bytes(vm.get_account(POOL).data),
    bytes(vm.get_account(vk["vault_pos"]).data),
    locked=True,
)
assert due_after_don == due_before_ops, f"Fee changed across add_permanent: {due_before_ops} -> {due_after_don}"

pre_cap_cy = token_bal(vk["compound_y"])
pre_cap_cx = token_bal(vk["compound_x"])
exact_cap_1 = pool_active_y() // COMPOUND_CAP_DIVISOR
send_ok([ix_compound(pid)], [keeper], "Tag 6: compound capped + donated X")
post_cap_cy = token_bal(vk["compound_y"])
post_cap_cx = token_bal(vk["compound_x"])
spent_cap = pre_cap_cy - post_cap_cy
assert 0 < spent_cap <= exact_cap_1, f"Expected cap <= {exact_cap_1}, got {spent_cap}"
assert post_cap_cx < pre_cap_cx, "Expected donated LRWA in compound_x to be consumed"
due_after_comp = claimable_b(
    bytes(vm.get_account(POOL).data),
    bytes(vm.get_account(vk["vault_pos"]).data),
    locked=True,
)
assert due_after_comp >= due_after_don, f"Vault pending fee dropped across compound: {due_after_don} -> {due_after_comp}"
assert_fee_accounting("after direct wSOL + donated X compound (M1)")
print(f"  Hardening OK: spent={spent_cap}/{pre_cap_cy} (1% cap={exact_cap_1}), compound_x {pre_cap_cx}->{post_cap_cx}, vault fees {due_before_ops}->{due_after_comp}")

# L5 clean swap-at-cap branch (compound_x == 0, compound_y > 1% pool active wSOL):
set_clock(2050)
cx_zero = vm.get_account(vk["compound_x"])
cx_zero_buf = bytearray(bytes(cx_zero.data))
cx_zero_buf[64:72] = pack("<Q", 0)
vm.set_account(vk["compound_x"], Account(cx_zero.lamports, bytes(cx_zero_buf), TOKEN))
exact_cap_clean = pool_active_y() // COMPOUND_CAP_DIVISOR
assert token_bal(vk["compound_y"]) > exact_cap_clean
pre_clean_cy = token_bal(vk["compound_y"])
send_ok([ix_compound(pid)], [keeper], "Tag 6: compound clean swap-at-1%-cap (L5)")
spent_clean = pre_clean_cy - token_bal(vk["compound_y"])
assert 0 < spent_clean <= exact_cap_clean and spent_clean >= exact_cap_clean - 5, (
    f"Clean cap mismatch: spent={spent_clean}, cap={exact_cap_clean}"
)
assert_fee_accounting("after clean cap compound (M1+L5)")

# Final claim_vault claims the exact combined accrued fees (from prior swaps + both compound swap2s)!
set_clock(2300)
due_before_final_claim = claimable_b(
    bytes(vm.get_account(POOL).data),
    bytes(vm.get_account(vk["vault_pos"]).data),
    locked=True,
)
assert due_before_final_claim >= due_after_comp
fw_pre_final = token_bal(fw_y_ata)
send_ok([ix_claim_vault(pid)], [keeper], "Tag 5: final combined claim_vault")
assert token_bal(fw_y_ata) - fw_pre_final == due_before_final_claim - due_before_final_claim // 2

# Verify Vault accounting invariants
vs = vault_acct_state()
_, _, lk_final = vault_pos_state()
assert vs["total_locked_added"] == lk_final, f"total_locked_added mismatch: {vs['total_locked_added']} != {lk_final}"

# === Tag 8: lock_member full positive & negative verification ===
charlie = Keypair()
fund(charlie)
set_token_ata(charlie.pubkey(), X, 100_000_000_000)
set_token_ata(charlie.pubkey(), Y, 20_000_000_000)
set_clock(2400)
cur_root = read_pool_root()
charlie_l = (2_000_000_000 << 128) // (cur_root - 4_295_048_016)
cx_req, cy_req = inv_xy(charlie_l, cur_root)
send_ok(
    [ix_add_member(pid, charlie.pubkey(), charlie_l, cx_req + 100, cy_req + 100, BASE_TS + 2500)],
    [charlie],
    "Tag 1: Charlie add_member (~2 SOL)",
)

# Generate fees before partial lock to prove zero fee loss across lock_member
swap_b_to_a(trader, 500_000_000, "swap2: buy 0.5 SOL (Charlie pre-lock fees)")
lrwa_c = token_bal(ata(trader.pubkey(), X)) - 100_000_000_000
swap_a_to_b(trader, lrwa_c, "swap2: sell back (Charlie pre-lock fees)")
charlie_mk = member_keys(pid, charlie.pubkey())
charlie_due_pre_lock = claimable_b(
    bytes(vm.get_account(POOL).data),
    bytes(vm.get_account(charlie_mk["pos"]).data),
)
assert charlie_due_pre_lock > 0

half_l = charlie_l // 2
# Negative: unauthorized signer trying to lock Charlie's LP
bad_lock_ix = ix_lock_member(pid, charlie.pubkey(), half_l, charlie_l)
bad_metas = [
    AccountMeta(m.pubkey, False if m.pubkey == charlie.pubkey() else m.is_signer, m.is_writable)
    for m in bad_lock_ix.accounts
]
send_err(
    [Instruction(pid, bad_lock_ix.data, bad_metas)],
    [keeper],
    "lock_member unauthorized",
    "MissingRequiredSignature",
)
# Negative: dust lock rejected
send_err(
    [ix_lock_member(pid, charlie.pubkey(), MIN_POSITION - 1, charlie_l)],
    [charlie],
    "lock_member dust",
    "Custom(6)",
)
# Negative: stale expected_unlocked snapshot rejected (Codex H3)
send_err(
    [ix_lock_member(pid, charlie.pubkey(), half_l, charlie_l - 1)],
    [charlie],
    "lock_member stale expected_unlocked (H3)",
    "Custom(4)",
)
# Negative: over-lock rejected
send_err(
    [ix_lock_member(pid, charlie.pubkey(), charlie_l + 1, charlie_l)],
    [charlie],
    "lock_member > unlocked",
    "Custom(3)",
)

# Positive: lock 50% of Charlie's LP forever while unclaimed fees exist
vault_locked_before_c = vault_acct_state()["total_locked_added"]
send_ok(
    [ix_lock_member(pid, charlie.pubkey(), half_l, charlie_l)],
    [charlie],
    "Tag 8: Charlie lock_member 50%",
)
cu, cv, clk, _ = member_pos_state(charlie.pubkey())
assert (cu, cv, clk) == (charlie_l - half_l, 0, half_l), (cu, cv, clk)
charlie_due_post_lock = claimable_b(
    bytes(vm.get_account(POOL).data),
    bytes(vm.get_account(charlie_mk["pos"]).data),
)
assert charlie_due_post_lock == charlie_due_pre_lock, (
    f"Fee changed across lock_member: {charlie_due_pre_lock} -> {charlie_due_post_lock}"
)
assert vault_acct_state()["total_locked_added"] == vault_locked_before_c

# Negative: removing more than unlocked (trying to touch locked LP) fails
send_err(
    [ix_remove_member(pid, charlie.pubkey(), cu + 1, 1, 1, BASE_TS + 2600)],
    [charlie],
    "remove_member > unlocked on mixed pos",
    "Custom(3)",
)

# Positive: adding MORE unlocked LP on top of a partially locked position preserves locked LP
cur_root = read_pool_root()
extra_l = (200_000_000 << 128) // (cur_root - 4_295_048_016)
ex_req, ey_req = inv_xy(extra_l, cur_root)
send_ok(
    [ix_add_member(pid, charlie.pubkey(), extra_l, ex_req + 100, ey_req + 100, BASE_TS + 2600)],
    [charlie],
    "Tag 1: Charlie add_member on mixed pos",
)
cu2, cv2, clk2, _ = member_pos_state(charlie.pubkey())
assert (cu2, cv2, clk2) == (cu + extra_l, 0, half_l), (cu2, cv2, clk2)

# Positive: removing 100% of unlocked LP leaves locked LP untouched
send_ok(
    [ix_remove_member(pid, charlie.pubkey(), cu2, 1, 1, BASE_TS + 2600)],
    [charlie],
    "Tag 2: Charlie remove 100% unlocked LP",
)
cu3, cv3, clk3, _ = member_pos_state(charlie.pubkey())
assert (cu3, cv3, clk3) == (0, 0, half_l), (cu3, cv3, clk3)

# Negative: cannot close member position while locked LP > 0
send_err(
    [ix_close_member(pid, charlie.pubkey())],
    [charlie],
    "close_member while locked > 0",
    "Custom(3)",
)

# Positive: generate NEW fees on Charlie's 100%-locked position -> advance 301s -> permissionless claim_member!
swap_b_to_a(trader, 500_000_000, "swap2: buy 0.5 SOL (Charlie locked-only fees)")
lrwa_c2 = token_bal(ata(trader.pubkey(), X)) - 100_000_000_000
swap_a_to_b(trader, lrwa_c2, "swap2: sell back (Charlie locked-only fees)")
set_clock(2705)
charlie_due_final = claimable_b(
    bytes(vm.get_account(POOL).data),
    bytes(vm.get_account(charlie_mk["pos"]).data),
)
assert charlie_due_final > charlie_due_post_lock, (
    f"Locked member did not earn new fees: {charlie_due_post_lock} -> {charlie_due_final}"
)
charlie_y_pre = token_bal(ata(charlie.pubkey(), Y))
cy_pre = token_bal(vk["compound_y"])
send_ok(
    [ix_claim_member(pid, charlie.pubkey())],
    [keeper],
    "Tag 3: permissionless claim_member (100% locked)",
)
exp_comp = charlie_due_final // 2
exp_pay = charlie_due_final - exp_comp
assert token_bal(ata(charlie.pubkey(), Y)) - charlie_y_pre == exp_pay
assert token_bal(vk["compound_y"]) - cy_pre == exp_comp
cu4, cv4, clk4, cp4 = member_pos_state(charlie.pubkey())
assert (cu4, cv4, clk4, cp4) == (0, 0, half_l, 0), (cu4, cv4, clk4, cp4)
print(
    f"  Tag 8 lock_member OK: locked={half_l}, earned={charlie_due_final} wSOL "
    f"(charlie={exp_pay}, compound={exp_comp})"
)

# === M2: Position reward_pending blocks close_member, Tag 9 claim_member_reward clears it ===
dave = Keypair()
fund(dave)
set_token_ata(dave.pubkey(), X, 100_000_000_000)
set_token_ata(dave.pubkey(), Y, 20_000_000_000)
cur_root = read_pool_root()
dave_l = (1_000_000_000 << 128) // (cur_root - LOW)
dx_req, dy_req = inv_xy(dave_l, cur_root)
send_ok(
    [ix_add_member(pid, dave.pubkey(), dave_l, dx_req + 100, dy_req + 100, BASE_TS + 2800)],
    [dave],
    "Tag 1: Dave add_member (M2)",
)
send_ok(
    [ix_remove_member(pid, dave.pubkey(), dave_l, 1, 1, BASE_TS + 2800)],
    [dave],
    "Tag 2: Dave remove 100% LP (M2)",
)
dave_mk = member_keys(pid, dave.pubkey())
dpos_acc = vm.get_account(dave_mk["pos"])
dpos_buf = bytearray(bytes(dpos_acc.data))
dpos_buf[248:256] = pack("<Q", 1) # synthetic pending reward slot 0
vm.set_account(dave_mk["pos"], Account(dpos_acc.lamports, bytes(dpos_buf), CP))
send_err(
    [ix_close_member(pid, dave.pubkey())],
    [dave],
    "close_member blocked by reward_pending[0] (M2)",
    "Custom(3)",
)
# Also verify Tag 9 rejects passing RX/RY as reward_vault
send_err(
    [ix_claim_member_reward(pid, dave.pubkey(), 0, 1, RX, X, ata(dave.pubkey(), X))],
    [dave],
    "claim_member_reward rejects RX vault (M2)",
    "InvalidAccountData",
)
# Synthesize initialized reward_infos[0] in Pool (using dummy vault/mint owned by AUTH/TOKEN)
# Test BOTH reward slot 0 (offset 728, pos 248) AND slot 1 (offset 920, pos 296)!
reward_mint_kp = Keypair()
rm_buf = bytearray(82)
rm_buf[44] = 6
rm_buf[45] = 1
vm.set_account(reward_mint_kp.pubkey(), Account(vm.minimum_balance_for_rent_exemption(82), bytes(rm_buf), TOKEN))
reward_vault_kp = Keypair()
rv_buf = bytearray(165)
rv_buf[0:32] = bytes(reward_mint_kp.pubkey())
rv_buf[32:64] = bytes(AUTH)
rv_buf[64:72] = pack("<Q", 100)
rv_buf[108] = 1
vm.set_account(reward_vault_kp.pubkey(), Account(vm.minimum_balance_for_rent_exemption(165), bytes(rv_buf), TOKEN))
dave_r_ata = set_token_ata(dave.pubkey(), reward_mint_kp.pubkey(), 0)
pool_acc_m2 = vm.get_account(POOL)
pool_buf_m2 = bytearray(bytes(pool_acc_m2.data))
saved_pool_m2 = bytes(pool_buf_m2)
# RewardInfo[0] @ 728, RewardInfo[1] @ 920 (stride 192B)
for r_off in (728, 920):
    pool_buf_m2[r_off] = 1
    pool_buf_m2[r_off + 1] = 0
    pool_buf_m2[r_off + 16 : r_off + 48] = bytes(reward_mint_kp.pubkey())
    pool_buf_m2[r_off + 48 : r_off + 80] = bytes(reward_vault_kp.pubkey())
    pool_buf_m2[r_off + 120 : r_off + 128] = pack("<Q", BASE_TS + 5000)
vm.set_account(POOL, Account(pool_acc_m2.lamports, bytes(pool_buf_m2), CP))
send_ok(
    [ix_claim_member_reward(pid, dave.pubkey(), 0, 1, reward_vault_kp.pubkey(), reward_mint_kp.pubkey(), dave_r_ata)],
    [dave],
    "Tag 9: Dave claim_member_reward clears slot 0 (M2)",
)
assert unpack_from("<Q", bytes(vm.get_account(dave_mk["pos"]).data), 248)[0] == 0
dpos_acc2 = vm.get_account(dave_mk["pos"])
dpos_buf2 = bytearray(bytes(dpos_acc2.data))
dpos_buf2[296:304] = pack("<Q", 1) # synthetic pending reward slot 1
vm.set_account(dave_mk["pos"], Account(dpos_acc2.lamports, bytes(dpos_buf2), CP))
send_err(
    [ix_close_member(pid, dave.pubkey())],
    [dave],
    "close_member blocked by reward_pending[1] (M2)",
    "Custom(3)",
)
send_ok(
    [ix_claim_member_reward(pid, dave.pubkey(), 1, 1, reward_vault_kp.pubkey(), reward_mint_kp.pubkey(), dave_r_ata)],
    [dave],
    "Tag 9: Dave claim_member_reward clears slot 1 (M2)",
)
assert unpack_from("<Q", bytes(vm.get_account(dave_mk["pos"]).data), 296)[0] == 0
vm.set_account(POOL, Account(pool_acc_m2.lamports, saved_pool_m2, CP))
send_ok([ix_close_member(pid, dave.pubkey())], [dave], "Tag 4: Dave close_member after rewards cleared (M2)")

# === Opus M-3: extended exit ABI probe on remove_member (+16B Pool/Position) ===
# Note: pinned Meteora binary d4fc8fca... uses fixed size accounts; we verify our wrapper checks `>=`
# by confirming whether DAMM itself accepts +16B or returns a DAMM-side error (not our wrapper rejecting first).
eve = Keypair()
fund(eve)
set_token_ata(eve.pubkey(), X, 100_000_000_000)
set_token_ata(eve.pubkey(), Y, 20_000_000_000)
cur_root = read_pool_root()
eve_l = (500_000_000 << 128) // (cur_root - LOW)
ex_req, ey_req = inv_xy(eve_l, cur_root)
send_ok(
    [ix_add_member(pid, eve.pubkey(), eve_l, ex_req + 100, ey_req + 100, BASE_TS + 2800)],
    [eve],
    "Tag 1: Eve add_member (M-3)",
)
eve_mk = member_keys(pid, eve.pubkey())
saved_pool_m3 = bytes(vm.get_account(POOL).data)
saved_pool_acc_m3 = vm.get_account(POOL)
saved_pos_m3 = bytes(vm.get_account(eve_mk["pos"]).data)
saved_pos_acc_m3 = vm.get_account(eve_mk["pos"])
vm.set_account(POOL, Account(saved_pool_acc_m3.lamports + 1_000_000, saved_pool_m3 + bytes(16), CP))
vm.set_account(eve_mk["pos"], Account(saved_pos_acc_m3.lamports + 1_000_000, saved_pos_m3 + bytes(16), CP))
vm.expire_blockhash()
r_m3 = vm.send_transaction(Transaction.new_signed_with_payer(
    [set_compute_unit_limit(800_000), ix_remove_member(pid, eve.pubkey(), eve_l, 1, 1, BASE_TS + 2800)],
    eve.pubkey(), [eve], vm.latest_blockhash(),
))
if isinstance(r_m3, FailedTransactionMetadata):
    m3_logs = "\n".join(r_m3.meta().logs())
    assert CP.__str__() in m3_logs, f"Wrapper rejected +16B before DAMM CPI: {r_m3.err()} | {m3_logs}"
    print(f"  [OK] M-3 wrapper accepted +16B Pool/Pos and reached DAMM CPI ({r_m3.err()})")
else:
    print(f"  [OK] M-3 remove_member succeeded even with +16B Pool/Pos (CU={r_m3.compute_units_consumed()})")
vm.set_account(POOL, saved_pool_acc_m3)
vm.set_account(eve_mk["pos"], saved_pos_acc_m3)
if word(bytes(vm.get_account(eve_mk["pos"]).data), 152) > 0:
    send_ok([ix_remove_member(pid, eve.pubkey(), eve_l, 1, 1, BASE_TS + 2800)], [eve], "Tag 2: Eve remove 100% LP")
send_ok([ix_close_member(pid, eve.pubkey())], [eve], "Tag 4: Eve close_member")

# === Tag 10: rescue_compound (30-day disabled-pool escape hatch to FEE_WALLET) ===
# Fund compound_x and compound_y directly to exercise rescue reconciliation
cx_res = vm.get_account(vk["compound_x"])
cx_res_buf = bytearray(bytes(cx_res.data)); cx_res_buf[64:72] = pack("<Q", 123_456)
vm.set_account(vk["compound_x"], Account(cx_res.lamports, bytes(cx_res_buf), TOKEN))
cy_res = vm.get_account(vk["compound_y"])
cy_res_bal0 = unpack_from("<Q", bytes(cy_res.data), 64)[0]
cy_res_buf = bytearray(bytes(cy_res.data)); cy_res_buf[64:72] = pack("<Q", cy_res_bal0 + 777_777)
vm.set_account(vk["compound_y"], Account(cy_res.lamports + 777_777, bytes(cy_res_buf), TOKEN))

# Negative: wrong fw_y ATA rejected
bad_res = ix_rescue_compound(pid)
bad_res_metas = list(bad_res.accounts)
bad_res_metas[5] = AccountMeta(ata(bob.pubkey(), Y), False, True)
send_err([Instruction(pid, bad_res.data, bad_res_metas)], [keeper], "rescue wrong fee_wallet ATA", "InvalidSeeds")

# Negative: disabled pool BEFORE 30 days rejected with EARLY (Custom(1))
saved_pool_r = vm.get_account(POOL)
disabled_pool_buf = bytearray(bytes(saved_pool_r.data))
disabled_pool_buf[481] = 1 # pool_status = 1 (disabled)
vm.set_account(POOL, Account(saved_pool_r.lamports, bytes(disabled_pool_buf), CP))
last_comp_ts = vault_acct_state()["last_compound"]
c_r = vm.get_clock(); c_r.unix_timestamp = last_comp_ts + RESCUE_DELAY - 1; vm.set_clock(c_r)
send_err([ix_rescue_compound(pid)], [keeper], "rescue disabled < 30d rejected", "Custom(1)")

# Negative: healthy pool AFTER 30 days rejected with LIMIT (Custom(3))
vm.set_account(POOL, saved_pool_r)
c_r = vm.get_clock(); c_r.unix_timestamp = last_comp_ts + RESCUE_DELAY; vm.set_clock(c_r)
send_err([ix_rescue_compound(pid)], [keeper], "rescue healthy >= 30d rejected", "Custom(3)")

# Positive: disabled pool AFTER 30 days rescues compound_x & compound_y to FEE_WALLET!
vm.set_account(POOL, Account(saved_pool_r.lamports, bytes(disabled_pool_buf), CP))
fw_x_pre = token_bal(fw_x_ata)
fw_y_pre = token_bal(fw_y_ata)
res_y_amt = token_bal(vk["compound_y"])
res_x_amt = token_bal(vk["compound_x"])
send_ok([ix_rescue_compound(pid)], [keeper], "Tag 10: rescue_compound (30d disabled)")
assert token_bal(vk["compound_x"]) == 0 and token_bal(vk["compound_y"]) == 0
assert token_bal(fw_x_ata) - fw_x_pre == res_x_amt
assert token_bal(fw_y_ata) - fw_y_pre == res_y_amt
assert vault_acct_state()["total_rescued_wsol"] == res_y_amt
assert_fee_accounting("after Tag 10 rescue_compound")
vm.set_account(POOL, saved_pool_r)

# === M8: 1,000 SOL pool compound CU benchmark (1% cap = 10 SOL, NO Observer) ===
vm_big = LiteSVM()
vm_big.set_rent(Rent(3480))
big_pid = Keypair().pubkey()
vm_big.add_program(CP, damm)
vm_big.add_program(big_pid, wrapper)
vm_big.warp_to_slot(489_000_000)
for k, item in fixtures.items():
    if item["owner"] == str(OBSERVER) or k == str(price_key):
        continue
    vm_big.set_account(
        Pubkey.from_string(k),
        Account(item["lamports"], b64decode(item["data"][0]), Pubkey.from_string(item["owner"])),
    )
big_med = 3_000_000
big_root = math.isqrt((big_med * (1 << 128)) // 1_000_000)
bc = vm_big.get_clock(); bc.unix_timestamp = BASE_TS; vm_big.set_clock(bc)
big_creator = Keypair()
vm_big.airdrop(big_creator.pubkey(), 2_000_000_000_000)
rent_ata = vm_big.minimum_balance_for_rent_exemption(165)
for mint, amt in [(X, 1_000_000_000_000), (Y, 1_200_000_000_000)]:
    abuf = bytearray(165)
    abuf[0:32] = bytes(mint); abuf[32:64] = bytes(big_creator.pubkey()); abuf[64:72] = pack("<Q", amt); abuf[108] = 1
    if mint == Y: abuf[109:113] = pack("<I", 1); abuf[113:121] = pack("<Q", rent_ata)
    vm_big.set_account(ata(big_creator.pubkey(), mint), Account(rent_ata + (amt if mint == Y else 0), bytes(abuf), TOKEN))
set_program_data(vm_big, big_pid, big_creator.pubkey())
big_l = (1_000_000_000_000 << 128) // (big_root - LOW)
bsx, bsy = inv_xy(big_l, big_root)
r_big_init = vm_big.send_transaction(Transaction.new_signed_with_payer(
    [set_compute_unit_limit(800_000), ix_init(big_pid, big_creator.pubkey(), big_l, bsx + 1000, bsy + 1000, BASE_TS + 60, big_root)],
    big_creator.pubkey(), [big_creator], vm_big.latest_blockhash(),
))
assert not isinstance(r_big_init, FailedTransactionMetadata), r_big_init.err()
# Fund compound_y with 25 SOL (above 1% cap = 10 SOL)
big_vk = vault_keys(big_pid)
bcy = vm_big.get_account(big_vk["compound_y"])
bcy_buf = bytearray(bytes(bcy.data)); bcy_buf[64:72] = pack("<Q", 25_000_000_000)
vm_big.set_account(big_vk["compound_y"], Account(bcy.lamports + 25_000_000_000, bytes(bcy_buf), TOKEN))
bc = vm_big.get_clock(); bc.unix_timestamp = BASE_TS + 125; vm_big.set_clock(bc)
vm_big.expire_blockhash()
r_big_comp = vm_big.send_transaction(Transaction.new_signed_with_payer(
    [set_compute_unit_limit(900_000), ix_compound(big_pid)],
    big_creator.pubkey(), [big_creator], vm_big.latest_blockhash(),
))
assert not isinstance(r_big_comp, FailedTransactionMetadata), f"1000 SOL compound failed: {r_big_comp.err()} {r_big_comp.meta().logs()}"
big_cy_left = unpack_from("<Q", bytes(vm_big.get_account(big_vk["compound_y"]).data), 64)[0]
assert 14_999_000_000 <= big_cy_left <= 15_001_000_000, f"Expected ~10 SOL spent (1% cap), left={big_cy_left}"
print(f"  [OK] M8 1,000 SOL pool compound (1% cap, no Observer) CU={r_big_comp.compute_units_consumed()} (budget 900,000)")

assert_fee_accounting("final check (M1)")
print(f"\n=== ALL TESTS PASSED! Vault stats: {vault_acct_state()} ===")
