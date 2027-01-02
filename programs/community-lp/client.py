"""Unsigned instruction builders & exact math helpers for LeanRWA Community LP."""
from struct import pack, unpack_from

from solders.instruction import AccountMeta, Instruction
from solders.pubkey import Pubkey

CP = Pubkey.from_string("cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG")
CFG = Pubkey.from_string("HQ6vW45Kug23h2A4LkyUqB4UFfGx4LqY1uZLLfQemEjU")
X = Pubkey.from_string("ZyiVERkaDkcs9x2puDE3pB4qhFd4tKHHLJaiz2ALRWA")
Y = Pubkey.from_string("So11111111111111111111111111111111111111112")
POOL = Pubkey.from_string("4STB1iey5u2fbjKQ43zpt6yLoxKXQnsbxd6Q3PZvHpQT")
RX = Pubkey.from_string("Gae5ENuXybQEDitJbDkWdAqYzZX7ogTKpU7TLerrgQDc")
RY = Pubkey.from_string("56AknCT1nquxHMYDUNVkCNRBnYzjDwLgPJjTEZG7uCSa")
FEE_WALLET = Pubkey.from_string("5PijEukeCgW5pbg6rp3K9T8V8tJkebgwnAcfUud77Cdm")
AUTH = Pubkey.from_string("HLnpSz9h2S4hiLQ43rnSD9XkcUThA7B8hQMKmDaiTLcC")
EVENT = Pubkey.from_string("3rmHSu74h1ZcmAisVcWerTCiRDQbUrBKmcwptYGjHfet")
TOKEN = Pubkey.from_string("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA")
T22 = Pubkey.from_string("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb")
ATA = Pubkey.from_string("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL")
SYSTEM = Pubkey.default()
LOADER = Pubkey.from_string("BPFLoaderUpgradeab1e11111111111111111111111")

TAG_INIT = 0
TAG_ADD_MEMBER = 1
TAG_REMOVE_MEMBER = 2
TAG_CLAIM_MEMBER = 3
TAG_CLOSE_MEMBER = 4
TAG_CLAIM_VAULT = 5
TAG_COMPOUND = 6
TAG_ADD_PERMANENT = 7
TAG_LOCK_MEMBER = 8
TAG_CLAIM_REWARD = 9
TAG_RESCUE_COMPOUND = 10

LOW = 4_295_048_016
HIGH = 79_226_673_521_066_979_257_578_248_091
MIN_POSITION = 2 << 64
COMPOUND_CAP_DIVISOR = 100
RESCUE_DELAY = 30 * 86_400
U128 = 1 << 128
Q64 = 1 << 64


def pda(program_id: Pubkey, *seeds) -> Pubkey:
    raw = [s if isinstance(s, (bytes, bytearray)) else bytes(s) for s in seeds]
    return Pubkey.find_program_address(raw, program_id)[0]


def derive_pool_pdas(cfg: Pubkey = CFG) -> tuple[Pubkey, Pubkey, Pubkey]:
    pool = pda(CP, b"pool", cfg, *sorted([bytes(X), bytes(Y)], reverse=True))
    rx = pda(CP, b"token_vault", X, pool)
    ry = pda(CP, b"token_vault", Y, pool)
    return pool, rx, ry


def ata(owner: Pubkey, mint: Pubkey, token_prog: Pubkey = TOKEN) -> Pubkey:
    return pda(ATA, owner, token_prog, mint)


def vault_keys(pid: Pubkey) -> dict[str, Pubkey]:
    vault = pda(pid, b"vault")
    vr = pda(pid, b"vault_receipt")
    return {
        "vault": vault,
        "vault_receipt": vr,
        "vault_nft": pda(CP, b"position_nft_account", vr),
        "vault_pos": pda(CP, b"position", vr),
        "compound_x": pda(pid, b"compound_x"),
        "compound_y": pda(pid, b"compound_y"),
    }


def member_keys(pid: Pubkey, user: Pubkey) -> dict[str, Pubkey]:
    member = pda(pid, b"member", user)
    receipt = pda(pid, b"receipt", user)
    return {
        "member": member,
        "receipt": receipt,
        "nft": pda(CP, b"position_nft_account", receipt),
        "pos": pda(CP, b"position", receipt),
    }


def u128_le(v: int) -> bytes:
    return int(v).to_bytes(16, "little", signed=False)


def word(d: bytes, off: int) -> int:
    return int.from_bytes(d[off : off + 16], "little", signed=False)


def claimable_b(pool_data: bytes, pos_data: bytes, *, locked: bool = False) -> int:
    _ = locked
    liq = word(pos_data, 152) + word(pos_data, 184)
    booked = unpack_from("<Q", pos_data, 144)[0]
    g = int.from_bytes(pool_data[520:552], "little", signed=False)
    c = int.from_bytes(pos_data[104:136], "little", signed=False)
    delta = (g - c) & ((1 << 256) - 1)
    if delta == 0 or liq == 0:
        return booked
    return min((1 << 64) - 1, booked + ((delta * liq) >> 128))


def ensure_ata_ix(payer: Pubkey, owner: Pubkey, mint: Pubkey) -> Instruction:
    dst = ata(owner, mint)
    return Instruction(
        ATA,
        b"\x01",
        [
            AccountMeta(payer, True, True),
            AccountMeta(dst, False, True),
            AccountMeta(owner, False, False),
            AccountMeta(mint, False, False),
            AccountMeta(SYSTEM, False, False),
            AccountMeta(TOKEN, False, False),
        ],
    )


def _resolve_pool(
    pool: Pubkey | None = None, rx: Pubkey | None = None, ry: Pubkey | None = None, cfg: Pubkey = CFG
) -> tuple[Pubkey, Pubkey, Pubkey]:
    if pool is not None and rx is not None and ry is not None:
        return pool, rx, ry
    dp, drx, dry = derive_pool_pdas(cfg)
    return pool or dp, rx or drx, ry or dry


def ix_init(
    pid: Pubkey,
    payer: Pubkey,
    liq: int,
    max_x: int,
    max_y: int,
    deadline: int,
    root: int,
    *,
    cfg: Pubkey = CFG,
    pool: Pubkey | None = None,
    rx: Pubkey | None = None,
    ry: Pubkey | None = None,
) -> Instruction:
    vk = vault_keys(pid)
    p_key, rx_key, ry_key = _resolve_pool(pool, rx, ry, cfg)
    data = bytes([TAG_INIT]) + u128_le(liq) + pack("<QQQ", max_x, max_y, deadline) + u128_le(root)
    metas = [
        AccountMeta(payer, True, True),
        AccountMeta(vk["vault"], False, True),
        AccountMeta(vk["vault_receipt"], False, True),
        AccountMeta(vk["vault_nft"], False, True),
        AccountMeta(vk["vault_pos"], False, True),
        AccountMeta(vk["compound_x"], False, True),
        AccountMeta(vk["compound_y"], False, True),
        AccountMeta(p_key, False, True),
        AccountMeta(rx_key, False, True),
        AccountMeta(ry_key, False, True),
        AccountMeta(ata(payer, X), False, True),
        AccountMeta(ata(payer, Y), False, True),
        AccountMeta(X, False, False),
        AccountMeta(Y, False, False),
        AccountMeta(AUTH, False, False),
        AccountMeta(EVENT, False, False),
        AccountMeta(CP, False, False),
        AccountMeta(TOKEN, False, False),
        AccountMeta(T22, False, False),
        AccountMeta(SYSTEM, False, False),
        AccountMeta(cfg, False, False),
        AccountMeta(pda(LOADER, pid), False, False),
    ]
    return Instruction(pid, data, metas)


def ix_add_member(
    pid: Pubkey,
    user: Pubkey,
    liq: int,
    max_x: int,
    max_y: int,
    deadline: int,
    *,
    pool: Pubkey | None = None,
    rx: Pubkey | None = None,
    ry: Pubkey | None = None,
    cfg: Pubkey = CFG,
) -> Instruction:
    vk = vault_keys(pid)
    mk = member_keys(pid, user)
    p_key, rx_key, ry_key = _resolve_pool(pool, rx, ry, cfg)
    data = bytes([TAG_ADD_MEMBER]) + u128_le(liq) + pack("<QQQ", max_x, max_y, deadline)
    metas = [
        AccountMeta(user, True, True),
        AccountMeta(vk["vault"], False, False),
        AccountMeta(mk["member"], False, True),
        AccountMeta(mk["receipt"], False, True),
        AccountMeta(mk["nft"], False, True),
        AccountMeta(mk["pos"], False, True),
        AccountMeta(p_key, False, True),
        AccountMeta(rx_key, False, True),
        AccountMeta(ry_key, False, True),
        AccountMeta(ata(user, X), False, True),
        AccountMeta(ata(user, Y), False, True),
        AccountMeta(X, False, False),
        AccountMeta(Y, False, False),
        AccountMeta(AUTH, False, False),
        AccountMeta(EVENT, False, False),
        AccountMeta(CP, False, False),
        AccountMeta(TOKEN, False, False),
        AccountMeta(T22, False, False),
        AccountMeta(SYSTEM, False, False),
    ]
    return Instruction(pid, data, metas)


def ix_remove_member(
    pid: Pubkey,
    user: Pubkey,
    liq: int,
    min_x: int,
    min_y: int,
    deadline: int,
    *,
    user_x: Pubkey | None = None,
    user_y: Pubkey | None = None,
    pool: Pubkey | None = None,
    rx: Pubkey | None = None,
    ry: Pubkey | None = None,
    cfg: Pubkey = CFG,
) -> Instruction:
    vk = vault_keys(pid)
    mk = member_keys(pid, user)
    p_key, rx_key, ry_key = _resolve_pool(pool, rx, ry, cfg)
    data = bytes([TAG_REMOVE_MEMBER]) + u128_le(liq) + pack("<QQQ", min_x, min_y, deadline)
    metas = [
        AccountMeta(user, True, False),
        AccountMeta(vk["vault"], False, False),
        AccountMeta(mk["member"], False, True),
        AccountMeta(mk["receipt"], False, False),
        AccountMeta(mk["nft"], False, False),
        AccountMeta(mk["pos"], False, True),
        AccountMeta(p_key, False, True),
        AccountMeta(rx_key, False, True),
        AccountMeta(ry_key, False, True),
        AccountMeta(user_x or ata(user, X), False, True),
        AccountMeta(user_y or ata(user, Y), False, True),
        AccountMeta(X, False, False),
        AccountMeta(Y, False, False),
        AccountMeta(AUTH, False, False),
        AccountMeta(EVENT, False, False),
        AccountMeta(CP, False, False),
        AccountMeta(TOKEN, False, False),
        AccountMeta(T22, False, False),
        AccountMeta(SYSTEM, False, False),
    ]
    return Instruction(pid, data, metas)


def ix_claim_member(
    pid: Pubkey,
    user: Pubkey,
    *,
    user_signed: bool = False,
    user_x: Pubkey | None = None,
    user_y: Pubkey | None = None,
    pool: Pubkey | None = None,
    rx: Pubkey | None = None,
    ry: Pubkey | None = None,
    cfg: Pubkey = CFG,
) -> Instruction:
    vk = vault_keys(pid)
    mk = member_keys(pid, user)
    p_key, rx_key, ry_key = _resolve_pool(pool, rx, ry, cfg)
    metas = [
        AccountMeta(user, user_signed, False),
        AccountMeta(vk["vault"], False, True),
        AccountMeta(mk["member"], False, True),
        AccountMeta(mk["receipt"], False, False),
        AccountMeta(mk["nft"], False, False),
        AccountMeta(mk["pos"], False, True),
        AccountMeta(p_key, False, False),
        AccountMeta(rx_key, False, True),
        AccountMeta(ry_key, False, True),
        AccountMeta(user_x or ata(user, X), False, True),
        AccountMeta(user_y or ata(user, Y), False, True),
        AccountMeta(X, False, False),
        AccountMeta(Y, False, False),
        AccountMeta(AUTH, False, False),
        AccountMeta(EVENT, False, False),
        AccountMeta(CP, False, False),
        AccountMeta(TOKEN, False, False),
        AccountMeta(T22, False, False),
        AccountMeta(SYSTEM, False, False),
        AccountMeta(vk["compound_x"], False, True),
        AccountMeta(vk["compound_y"], False, True),
    ]
    return Instruction(pid, bytes([TAG_CLAIM_MEMBER]), metas)


def ix_close_member(
    pid: Pubkey,
    user: Pubkey,
    *,
    pool: Pubkey | None = None,
    rx: Pubkey | None = None,
    ry: Pubkey | None = None,
    cfg: Pubkey = CFG,
) -> Instruction:
    vk = vault_keys(pid)
    mk = member_keys(pid, user)
    p_key, rx_key, ry_key = _resolve_pool(pool, rx, ry, cfg)
    metas = [
        AccountMeta(user, True, True),
        AccountMeta(vk["vault"], False, False),
        AccountMeta(mk["member"], False, True),
        AccountMeta(mk["receipt"], False, True),
        AccountMeta(mk["nft"], False, True),
        AccountMeta(mk["pos"], False, True),
        AccountMeta(p_key, False, True),
        AccountMeta(rx_key, False, True),
        AccountMeta(ry_key, False, True),
        AccountMeta(ata(user, X), False, False),
        AccountMeta(ata(user, Y), False, False),
        AccountMeta(X, False, False),
        AccountMeta(Y, False, False),
        AccountMeta(AUTH, False, False),
        AccountMeta(EVENT, False, False),
        AccountMeta(CP, False, False),
        AccountMeta(TOKEN, False, False),
        AccountMeta(T22, False, False),
        AccountMeta(SYSTEM, False, False),
    ]
    return Instruction(pid, bytes([TAG_CLOSE_MEMBER]), metas)


def ix_claim_vault(
    pid: Pubkey,
    *,
    pool: Pubkey | None = None,
    rx: Pubkey | None = None,
    ry: Pubkey | None = None,
    cfg: Pubkey = CFG,
) -> Instruction:
    vk = vault_keys(pid)
    p_key, rx_key, ry_key = _resolve_pool(pool, rx, ry, cfg)
    metas = [
        AccountMeta(vk["vault"], False, True),
        AccountMeta(vk["vault_receipt"], False, False),
        AccountMeta(vk["vault_nft"], False, False),
        AccountMeta(vk["vault_pos"], False, True),
        AccountMeta(p_key, False, False),
        AccountMeta(rx_key, False, True),
        AccountMeta(ry_key, False, True),
        AccountMeta(vk["compound_x"], False, True),
        AccountMeta(vk["compound_y"], False, True),
        AccountMeta(ata(FEE_WALLET, Y), False, True),
        AccountMeta(X, False, False),
        AccountMeta(Y, False, False),
        AccountMeta(AUTH, False, False),
        AccountMeta(EVENT, False, False),
        AccountMeta(CP, False, False),
        AccountMeta(TOKEN, False, False),
    ]
    return Instruction(pid, bytes([TAG_CLAIM_VAULT]), metas)


def ix_compound(
    pid: Pubkey,
    *,
    pool: Pubkey | None = None,
    rx: Pubkey | None = None,
    ry: Pubkey | None = None,
    cfg: Pubkey = CFG,
) -> Instruction:
    vk = vault_keys(pid)
    p_key, rx_key, ry_key = _resolve_pool(pool, rx, ry, cfg)
    metas = [
        AccountMeta(vk["vault"], False, True),
        AccountMeta(vk["vault_receipt"], False, False),
        AccountMeta(vk["vault_nft"], False, False),
        AccountMeta(vk["vault_pos"], False, True),
        AccountMeta(p_key, False, True),
        AccountMeta(rx_key, False, True),
        AccountMeta(ry_key, False, True),
        AccountMeta(vk["compound_x"], False, True),
        AccountMeta(vk["compound_y"], False, True),
        AccountMeta(X, False, False),
        AccountMeta(Y, False, False),
        AccountMeta(AUTH, False, False),
        AccountMeta(EVENT, False, False),
        AccountMeta(CP, False, False),
        AccountMeta(TOKEN, False, False),
    ]
    return Instruction(pid, bytes([TAG_COMPOUND]), metas)


def ix_add_permanent(
    pid: Pubkey,
    donor: Pubkey,
    liq: int,
    max_x: int,
    max_y: int,
    deadline: int,
    *,
    pool: Pubkey | None = None,
    rx: Pubkey | None = None,
    ry: Pubkey | None = None,
    cfg: Pubkey = CFG,
) -> Instruction:
    vk = vault_keys(pid)
    p_key, rx_key, ry_key = _resolve_pool(pool, rx, ry, cfg)
    data = bytes([TAG_ADD_PERMANENT]) + u128_le(liq) + pack("<QQQ", max_x, max_y, deadline)
    metas = [
        AccountMeta(donor, True, True),
        AccountMeta(vk["vault"], False, True),
        AccountMeta(vk["vault_receipt"], False, False),
        AccountMeta(vk["vault_nft"], False, False),
        AccountMeta(vk["vault_pos"], False, True),
        AccountMeta(p_key, False, True),
        AccountMeta(rx_key, False, True),
        AccountMeta(ry_key, False, True),
        AccountMeta(ata(donor, X), False, True),
        AccountMeta(ata(donor, Y), False, True),
        AccountMeta(X, False, False),
        AccountMeta(Y, False, False),
        AccountMeta(AUTH, False, False),
        AccountMeta(EVENT, False, False),
        AccountMeta(CP, False, False),
        AccountMeta(TOKEN, False, False),
    ]
    return Instruction(pid, data, metas)


def ix_lock_member(
    pid: Pubkey,
    user: Pubkey,
    liq: int,
    expected_unlocked: int,
    *,
    pool: Pubkey | None = None,
    cfg: Pubkey = CFG,
) -> Instruction:
    vk = vault_keys(pid)
    mk = member_keys(pid, user)
    p_key, _, _ = _resolve_pool(pool, None, None, cfg)
    data = bytes([TAG_LOCK_MEMBER]) + u128_le(liq) + u128_le(expected_unlocked)
    metas = [
        AccountMeta(user, True, False),
        AccountMeta(vk["vault"], False, False),
        AccountMeta(mk["member"], False, False),
        AccountMeta(mk["receipt"], False, False),
        AccountMeta(mk["nft"], False, False),
        AccountMeta(mk["pos"], False, True),
        AccountMeta(p_key, False, True),
        AccountMeta(EVENT, False, False),
        AccountMeta(CP, False, False),
    ]
    return Instruction(pid, data, metas)


def ix_claim_member_reward(
    pid: Pubkey,
    user: Pubkey,
    reward_index: int,
    skip_reward: int,
    reward_vault: Pubkey,
    reward_mint: Pubkey,
    user_reward_ata: Pubkey,
    token_prog: Pubkey = TOKEN,
    *,
    pool: Pubkey | None = None,
    cfg: Pubkey = CFG,
) -> Instruction:
    vk = vault_keys(pid)
    mk = member_keys(pid, user)
    p_key, _, _ = _resolve_pool(pool, None, None, cfg)
    data = bytes([TAG_CLAIM_REWARD, reward_index, skip_reward])
    metas = [
        AccountMeta(user, True, False),
        AccountMeta(vk["vault"], False, False),
        AccountMeta(mk["member"], False, False),
        AccountMeta(mk["receipt"], False, False),
        AccountMeta(mk["nft"], False, False),
        AccountMeta(mk["pos"], False, True),
        AccountMeta(p_key, False, True),
        AccountMeta(reward_vault, False, True),
        AccountMeta(reward_mint, False, False),
        AccountMeta(user_reward_ata, False, True),
        AccountMeta(AUTH, False, False),
        AccountMeta(token_prog, False, False),
        AccountMeta(EVENT, False, False),
        AccountMeta(CP, False, False),
    ]
    return Instruction(pid, data, metas)


def ix_rescue_compound(
    pid: Pubkey,
    *,
    pool: Pubkey | None = None,
    cfg: Pubkey = CFG,
) -> Instruction:
    vk = vault_keys(pid)
    p_key, _, _ = _resolve_pool(pool, None, None, cfg)
    metas = [
        AccountMeta(vk["vault"], False, True),
        AccountMeta(p_key, False, False),
        AccountMeta(vk["compound_x"], False, True),
        AccountMeta(vk["compound_y"], False, True),
        AccountMeta(ata(FEE_WALLET, X), False, True),
        AccountMeta(ata(FEE_WALLET, Y), False, True),
        AccountMeta(X, False, False),
        AccountMeta(Y, False, False),
        AccountMeta(CP, False, False),
        AccountMeta(TOKEN, False, False),
    ]
    return Instruction(pid, bytes([TAG_RESCUE_COMPOUND]), metas)
