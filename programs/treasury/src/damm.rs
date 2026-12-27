//! DAMM v2 market. All monetary decisions come from the observer, farm,
//! position and pool. The caller supplies only a one-byte instruction tag.
use super::*;
use curve::{inventory, Pool, HIGH, LOW};
use venue_fees::{Fees, SCALE};
#[path = "lp_fees.rs"]
mod lp_fees;
#[path = "price_guard.rs"]
mod price_guard;
pub use lp_fees::claim_fees;
pub(crate) use price_guard::spot_diverges;
const CP: Key = Key::from_str_const("cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG");
const AUTH: Key = Key::from_str_const("HLnpSz9h2S4hiLQ43rnSD9XkcUThA7B8hQMKmDaiTLcC");
#[cfg(feature = "mainnet")]
const LEAN_INSTANT: Key = Key::from_str_const("5QF8ShqABQuYEyA1WESXtKYKVmvAVTD1cBgQtJAUbyDq");
const MAX_TICK_EXPAND: u64 = 1_500_000_000; // 1,500 LRWA (1% of 150K Liquidity Reserve) per tick
const MAX_TICK_BURN: u64 = 1_500_000_000; // 1,500 LRWA max LP burn per tick
#[cfg(not(any(feature = "mainnet", feature = "devnet")))]
const PAIR: Key = Key::from_str_const("EMDSPx3WALfgErBSBHTM3jvX6kGRgcvHx2whrC79zWUp");
#[cfg(any(feature = "mainnet", feature = "devnet"))]
const PAIR: Key = Key::from_str_const(env!("LEANRWA_POOL"));
#[cfg(not(any(feature = "mainnet", feature = "devnet")))]
const VX: Key = Key::from_str_const("AuuJH9ffVVd33DnTVq57vnfSVPtErsw1gwaQwCoaLQGq");
#[cfg(any(feature = "mainnet", feature = "devnet"))]
const VX: Key = Key::from_str_const(env!("LEANRWA_VAULT_X"));
#[cfg(not(any(feature = "mainnet", feature = "devnet")))]
const VY: Key = Key::from_str_const("BJwHb4pb5N1RbNv29cbZB9bxaGANmW7cKym7Es8942Nu");
#[cfg(any(feature = "mainnet", feature = "devnet"))]
const VY: Key = Key::from_str_const(env!("LEANRWA_VAULT_Y"));
const EVENT: Key = Key::from_str_const("3rmHSu74h1ZcmAisVcWerTCiRDQbUrBKmcwptYGjHfet");
const T22: Key = Key::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const INVALID: E = E::InvalidAccountData;
const BALANCE: E = E::Custom(5);
const START: u64 = farm_lab::stream::START;
fn rw(a: &AccountInfo) -> Meta {
    Meta::new(*a.key, false)
}
fn ro(a: &AccountInfo) -> Meta {
    Meta::new_readonly(*a.key, false)
}
fn sign(a: &AccountInfo) -> Meta {
    Meta::new_readonly(*a.key, true)
}
fn payer(a: &AccountInfo) -> Meta {
    Meta::new(*a.key, true)
}
fn word(d: &[u8], i: usize) -> Result<u128, E> {
    Ok(u128::from_le_bytes(
        d.get(i..i + 16)
            .ok_or(INVALID)?
            .try_into()
            .map_err(|_| INVALID)?,
    ))
}
// The DAMM address sorts mints, but Finalize chooses the token order. Keep
// sqrt price in native A/B units. Only transpose legs at the X/wSOL boundary.
fn order<T>(reverse: bool, x: T, y: T) -> (T, T) {
    if reverse {
        (y, x)
    } else {
        (x, y)
    }
}
pub struct Venue {
    l: u128,
    pub(crate) s: u128,
    pub(crate) reverse: bool,
    fees: Fees,
}

pub struct SwapParams {
    pub amount: u64,
    pub minimum: u64,
    pub partial: bool,
    pub reverse: bool,
}
impl Venue {
    /// One percent execution tolerance relative to the *net* oracle value.
    /// Round the complete ratio once, upward, even for a sub-unit fee.
    fn ratio(&self, sale: bool, price: u64) -> Result<(u128, u128), E> {
        require(price > 0, E::InvalidArgument)?;
        let (n, d) = if sale {
            (u128::from(price), UNIT)
        } else {
            (UNIT, u128::from(price))
        };
        Ok((
            n * 99 * u128::from(SCALE - self.fees.numerator),
            d * 100 * u128::from(SCALE),
        ))
    }
    fn at_least((n, d): (u128, u128), amount: u64) -> Result<u64, E> {
        let (floor, remainder) = curve::divide(curve::wide(n, u128::from(amount)), d)?;
        let result = floor.checked_add(u128::from(remainder != 0)).ok_or(MATH)?;
        require(result > 0, E::InvalidArgument)?;
        u64::try_from(result).map_err(|_| MATH)
    }
    pub fn minimum(&self, sale: bool, amount: u64, price: u64) -> Result<u64, E> {
        Self::at_least(self.ratio(sale, price)?, amount)
    }
    pub fn sale_amount(&self, limit: u64, price: u64, cap: u64) -> Result<u64, E> {
        self.trade_amount(true, limit, price, cap)
    }
    pub fn buy_amount(&self, limit: u64, price: u64, cap: u64) -> Result<u64, E> {
        self.trade_amount(false, limit, price, cap)
    }
    // Try the capped input first, then bisect for a passing quote. Rounding
    // can leave isolated valid amounts between probes. Recheck after CPI.
    #[inline(never)]
    fn trade_amount(&self, sale: bool, mut hi: u64, price: u64, cap: u64) -> Result<u64, E> {
        let pool = Pool {
            l: self.l,
            s: self.s,
            fees: self.fees,
        };
        let ratio = self.ratio(sale, price)?;
        let admissible = |n| {
            if n == 0 {
                return false;
            }
            let Ok((_, out)) = pool.swap_output(sale != self.reverse, n) else {
                return false;
            };
            out > 0 && out <= cap && Self::at_least(ratio, n).is_ok_and(|min| out >= min)
        };
        if admissible(hi) {
            return Ok(hi);
        }
        let mut lo = 0;
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            if admissible(mid) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        require(lo > 0, E::Custom(4))?;
        Ok(lo)
    }
    pub fn depth(&self, sale: bool) -> Result<(u64, u64), E> {
        Pool {
            l: self.l,
            s: self.s,
            fees: self.fees,
        }
        .depth(sale != self.reverse)
    }
    fn amounts(&self, l: u128, s: u128) -> Result<(u64, u64), E> {
        let (a, b) = inventory(l, s)?;
        Ok(order(self.reverse, a, b))
    }
}
fn pool(a: &AccountInfo) -> Result<Venue, E> {
    let d = a.try_borrow_data()?;
    let reverse = d.get(168..200) == Some(Y.as_ref());
    let (first, second) = order(reverse, X, Y);
    let (va, vb) = order(reverse, VX, VY);
    require(
        a.key == &PAIR
            && a.owner == &CP
            && a.is_writable
            && d.len() == 1112
            && d[..8] == [241, 154, 109, 4, 17, 177, 109, 188]
            && (LOW + 1..HIGH).contains(&word(&d, 152)?)
            && d[696] == 1
            && &d[168..200] == first.as_ref()
            && &d[200..232] == second.as_ref()
            && &d[232..264] == va.as_ref()
            && &d[264..296] == vb.as_ref()
            && word(&d, 424)? == LOW
            && word(&d, 440)? == HIGH
            && d[480..484] == [1, 0, 0, 0]
            && (!reverse || d[484] == 0)
            && d[485] == 1
            && d[486] == 1,
        INVALID,
    )?;
    let p = Venue {
        reverse,
        l: word(&d, 360)?,
        s: word(&d, 456)?,
        fees: venue_fees::current(
            &d,
            u64::try_from(Clock::get()?.unix_timestamp).map_err(|_| MATH)?,
        )
        .ok_or(INVALID)?,
    };
    require(p.l > 0 && (LOW..=HIGH).contains(&p.s), INVALID)?;
    Ok(p)
}
fn ids(accounts: &[AccountInfo]) -> ProgramResult {
    let [pair, rx, ry, authority, event, _, _, token, cp] = accounts else {
        return Err(E::NotEnoughAccountKeys);
    };
    require(
        *pair.key == PAIR
            && *rx.key == VX
            && *ry.key == VY
            && *authority.key == AUTH
            && *event.key == EVENT
            && *token.key == TOKEN
            && token.executable
            && *cp.key == CP
            && cp.executable,
        E::IncorrectProgramId,
    )
}
pub fn validate_venue(accounts: &[AccountInfo], issuer: &Key) -> Result<Venue, E> {
    let [pair, rx, ry, _, _, x, y, _, _] = accounts else {
        return Err(E::NotEnoughAccountKeys);
    };
    ids(accounts)?;
    validate_mints(x, y, issuer)?;
    asset(rx, &X, &AUTH)?;
    asset(ry, &Y, &AUTH)?;
    pool(pair)
}
fn position_keys(pos: &AccountInfo, nft: &AccountInfo, k: &Key) -> ProgramResult {
    require(
        *pos.key == Key::find_program_address(&[b"position", k.as_ref()], &CP).0
            && *nft.key == Key::find_program_address(&[b"position_nft_account", k.as_ref()], &CP).0,
        E::InvalidSeeds,
    )
}
fn verify_position(pos: &AccountInfo, nft: &AccountInfo, k: &Key, holder: &Key) -> Result<u128, E> {
    let d = pos.try_borrow_data()?;
    let b = nft.try_borrow_data()?;
    require(
        pos.owner == &CP
            && pos.is_writable
            && d.len() == 408
            && d[..8] == [170, 188, 143, 228, 122, 64, 247, 208]
            && &d[8..40] == PAIR.as_ref()
            && &d[40..72] == k.as_ref()
            && d[168..200] == [0; 32]
            && nft.owner == &T22
            // Lean delivers to a Token-2022 ATA with ImmutableOwner (type 7).
            && (b.len() == 165 || (b.len()==170 && b[165..]==[2,7,0,0,0]))
            && &b[..32] == k.as_ref()
            && &b[32..64] == holder.as_ref()
            && b[64..72] == 1u64.to_le_bytes()
            && b[72..76] == [0; 4]
            && b[108] == 1
            && b[129..133] == [0; 4],
        INVALID,
    )?;
    word(&d, 152)
}
fn cp(a: &[AccountInfo], accounts: Vec<Meta>, data: Vec<u8>, seeds: &[&[&[u8]]]) -> ProgramResult {
    invoke_signed(
        &Instruction {
            program_id: CP,
            accounts,
            data,
        },
        a,
        seeds,
    )
}
pub fn swap(
    a: &[AccountInfo],
    auth: &AccountInfo,
    src: &AccountInfo,
    dst: &AccountInfo,
    params: SwapParams,
    seed: &[&[u8]],
) -> ProgramResult {
    let [_, _, _, _, _, pair, rx, ry, authority, event, x, y, token, program, ..] = a else {
        return Err(E::NotEnoughAccountKeys);
    };
    let SwapParams {
        amount,
        minimum,
        partial,
        reverse,
    } = params;
    require(amount > 0 && minimum > 0, E::InvalidArgument)?;
    let (rx, ry) = order(reverse, rx, ry);
    let (x, y) = order(reverse, x, y);
    let mut data = Vec::with_capacity(25);
    data.extend_from_slice(&[65, 75, 63, 76, 235, 91, 91, 136]);
    data.extend_from_slice(&amount.to_le_bytes());
    data.extend_from_slice(&minimum.to_le_bytes());
    data.push(u8::from(partial));
    cp(
        a,
        vec![
            ro(authority),
            rw(pair),
            rw(src),
            rw(dst),
            rw(rx),
            rw(ry),
            ro(x),
            ro(y),
            sign(auth),
            ro(token),
            ro(token),
            ro(program),
            ro(event),
            ro(program),
        ],
        data,
        &[seed],
    )
}

fn liquidity(
    a: &[AccountInfo],
    seed: &[&[u8]],
    reverse: bool,
    add: Option<u128>,
    ax: u64,
    ay: u64,
) -> ProgramResult {
    let [_, _, lp, bx, by, pair, rx, ry, authority, event, x, y, token, program, pos, nft, ..] = a
    else {
        return Err(E::NotEnoughAccountKeys);
    };
    let (bx, by) = order(reverse, bx, by);
    let (rx, ry) = order(reverse, rx, ry);
    let (x, y) = order(reverse, x, y);
    let (ax, ay) = order(reverse, ax, ay);
    let mut accounts = Vec::with_capacity(15);
    let mut data = if let Some(l) = add {
        let mut b = Vec::with_capacity(40);
        b.extend_from_slice(&[181, 157, 89, 67, 143, 182, 52, 72]);
        b.extend_from_slice(&l.to_le_bytes());
        b
    } else {
        accounts.push(ro(authority));
        let mut b = Vec::with_capacity(24);
        b.extend_from_slice(&[10, 51, 61, 35, 112, 105, 24, 85]);
        b
    };
    accounts.extend([
        rw(pair),
        rw(pos),
        rw(bx),
        rw(by),
        rw(rx),
        rw(ry),
        ro(x),
        ro(y),
        ro(nft),
        sign(lp),
        ro(token),
        ro(token),
        ro(event),
        ro(program),
    ]);
    data.extend_from_slice(&ax.to_le_bytes());
    data.extend_from_slice(&ay.to_le_bytes());
    cp(a, accounts, data, &[seed])
}

pub(super) fn transfer_from_reserve(
    a: &[AccountInfo],
    signer: &AccountInfo,
    src: &AccountInfo,
    dst: &AccountInfo,
    amount: u64,
    seed: &[&[u8]],
) -> ProgramResult {
    if amount == 0 {
        return Ok(());
    }
    let mut data = Vec::with_capacity(9);
    data.push(3u8); // SPL Token Transfer
    data.extend_from_slice(&amount.to_le_bytes());
    invoke_signed(
        &Instruction {
            program_id: TOKEN,
            accounts: vec![rw(src), rw(dst), sign(signer)],
            data,
        },
        a,
        &[seed],
    )
}

fn burn_from_lp(
    a: &[AccountInfo],
    signer: &AccountInfo,
    src: &AccountInfo,
    mint: &AccountInfo,
    amount: u64,
    seed: &[&[u8]],
) -> ProgramResult {
    if amount == 0 {
        return Ok(());
    }
    let mut data = Vec::with_capacity(9);
    data.push(8u8); // SPL Token Burn
    data.extend_from_slice(&amount.to_le_bytes());
    invoke_signed(
        &Instruction {
            program_id: TOKEN,
            accounts: vec![rw(src), rw(mint), sign(signer)],
            data,
        },
        a,
        &[seed],
    )
}

const ATA: Key = Key::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");

// A wallet can send an unrelated position to the issuer. Identify the original
// NFT by authenticating its receipt against the validated DAMM pool creator.
// Both Instant and Split create the pool with their [auth, sale] PDA. The
// creator binds the receipt address and owner without pinning a launch ID.
#[inline(never)]
fn original_nft(sale: &AccountInfo, pair: &AccountInfo) -> Result<Key, E> {
    require(!sale.executable && sale.data_len() == 744, INVALID)?;
    let d = sale.try_borrow_data()?;
    let (creator, _) = Key::find_program_address(&[b"auth", sale.key.as_ref()], sale.owner);
    let pool = pair.try_borrow_data()?;
    require(
        pool.get(648..680) == Some(creator.as_ref())
            && &d[..8] == b"LLAUNCH1"
            && d[11] == 2 // finalized
            && &d[16..48] == X.as_ref()
            && &d[320..352] == PAIR.as_ref(),
        INVALID,
    )?;
    #[cfg(feature = "mainnet")]
    require(
        *sale.owner == LEAN_INSTANT
            && d[9..16] == [0, 3, 2, 6, 9, 0, 0]
            && read_u64(&d, 192)?.checked_sub(read_u64(&d, 184)?) == Some(86_400)
            && read_u64(&d, 208)? == 25_000_000_000
            && read_u64(&d, 216)? == 45_000_000_000
            && read_u64(&d, 224)? == 350_000_000_000 // 350K LRWA presale contributors (35%)
            && read_u64(&d, 232)? == 250_000_000_000 // 250K LRWA initial DAMM v2 LP (25%)
            && read_u64(&d, 240)? == 0 // 0% team token allocation
            && read_u64(&d, 448)? == 9_500 // 95% SOL into LP
            && read_u64(&d, 456)? == 400_000_000_000 // 250K Farm + 150K Reserve
            // Pin fill=0 (pro-rata), unlocked_lp=1, collect=1 (quote wSOL), dynamic=1, periods=10
            && d[600..606] == [0, 1, 1, 1, 10, 0]
            && read_u64(&d, 606)? == 500_000_000 // 50% opening fee cliff
            && read_u64(&d, 614)? == 60 // 60s reduction step
            && read_u64(&d, 622)? == 48_000_000 // 4.8% step -> 2.0% base fee after 10 min
            && {
                let filter = u16::from_le_bytes([d[630], d[631]]);
                let decay = u16::from_le_bytes([d[632], d[633]]);
                let dyn_reduction = u16::from_le_bytes([d[634], d[635]]);
                let max_vol = u32::from_le_bytes([d[636], d[637], d[638], d[639]]);
                let control = u32::from_le_bytes([d[640], d[641], d[642], d[643]]);
                filter < decay
                    && dyn_reduction < 10_000
                    && max_vol <= 0x00ff_ffff
                    && control <= 0x00ff_ffff
            }
            && d[676..708] == [0; 32], // empty AMM config for DAMM v2
        INVALID,
    )?;
    Ok(Key::new_from_array(
        d[712..744].try_into().map_err(|_| INVALID)?,
    ))
}

#[inline(never)]
fn adopt(
    pid: &Key,
    a: &[AccountInfo],
    lpseed: &[&[u8]],
    mseed: &[&[u8]],
    (w, bw): (Key, u8),
    now: u64,
) -> ProgramResult {
    let [state, feed, lp, bx, by, pair, rx, ry, authority, event, x, y, token, program, pos, nft, issuer, _, book, work, sale, passive, receipt, t22, sys, farm] =
        a
    else {
        return Err(E::NotEnoughAccountKeys);
    };
    let physical = read(x, 36)?;
    require(
        now > 0
            && live::RateState::load(state)? == Default::default()
            && state.try_borrow_data()?[18..] == [0; 16]
            && *feed.key == derived(&FEED, b"price")
            && (1..=START).contains(&physical)
            && book.try_borrow_data()?[1..] == [0; 64]
            && lp.owner == sys.key
            && lp.data_is_empty()
            && lp.is_writable
            && *t22.key == T22
            && t22.executable
            && *sys.key == Key::default()
            && sys.executable
            && *work.key == w
            && work.is_writable
            && nft.is_writable
            && *farm.key == derived(pid, b"farm")
            && farm.owner == pid
            && farm.is_writable
            && farm.try_borrow_data()?[..] == [0; farm_lab::FARM_LEN],
        INVALID,
    )?;
    let before = validate_venue(&a[5..14], issuer.key)?;
    let original = original_nft(sale, pair)?;
    require(
        *passive.key == Key::find_program_address(&[b"position", original.as_ref()], &CP).0
            && *receipt.key
                == Key::find_program_address(
                    &[issuer.key.as_ref(), T22.as_ref(), original.as_ref()],
                    &ATA,
                )
                .0
            && read(pair, 472)? <= now,
        E::InvalidSeeds,
    )?;
    let inherited = verify_position(passive, receipt, &original, issuer.key)?;
    let keep = inherited / 100;
    require(keep > 0 && inherited <= before.l, INVALID)?;
    let withdraw = inherited - keep;
    let (aa, ab) = inventory(withdraw, before.s)?;
    let add = curve::supported(aa, ab, before.s)?;
    let (ax, ay) = order(before.reverse, aa, ab);
    require(add <= withdraw, BALANCE)?;
    let (x0, y0, vx, vy, lamports) = (
        read(bx, 64)?,
        read(by, 64)?,
        read(rx, 64)?,
        read(ry, 64)?,
        ry.lamports(),
    );
    // Create a fresh work position using only the rent funded at lp.
    let rent = solana_sysvar::rent::Rent::get()?;
    // Mint including metadata, NFT account, DAMM position and residual PDA.
    let budget = [465usize, 165, 408, 0].iter().try_fold(0u64, |n, &size| {
        n.checked_add(rent.minimum_balance(size)).ok_or(MATH)
    })?;
    require(lp.lamports() >= budget, E::InsufficientFunds)?;
    cp(
        a,
        vec![
            ro(lp),
            payer(work),
            rw(nft),
            rw(pair),
            rw(pos),
            ro(authority),
            payer(lp),
            ro(t22),
            ro(sys),
            ro(event),
            ro(program),
        ],
        vec![48, 215, 197, 153, 96, 203, 180, 133],
        &[lpseed, &[b"position", &[bw]]],
    )?;
    require(
        lp.lamports() >= rent.minimum_balance(0),
        E::InsufficientFunds,
    )?;
    let mut data = Vec::with_capacity(40);
    data.extend_from_slice(&[80, 85, 209, 72, 24, 206, 177, 108]);
    data.extend_from_slice(&withdraw.to_le_bytes());
    data.extend_from_slice(&aa.to_le_bytes());
    data.extend_from_slice(&ab.to_le_bytes());
    let (ba, bb) = order(before.reverse, bx, by);
    let (ra, rb) = order(before.reverse, rx, ry);
    let (ma, mb) = order(before.reverse, x, y);
    cp(
        a,
        vec![
            ro(authority),
            rw(pair),
            rw(passive),
            rw(ba),
            rw(bb),
            rw(ra),
            rw(rb),
            ro(ma),
            ro(mb),
            ro(receipt),
            sign(issuer),
            ro(token),
            ro(token),
            ro(event),
            ro(program),
        ],
        data,
        &[mseed],
    )?;
    require(
        read(bx, 64)?.checked_sub(x0) == Some(ax)
            && read(by, 64)?.checked_sub(y0) == Some(ay)
            && verify_position(passive, receipt, &original, issuer.key)? == keep,
        BALANCE,
    )?;
    liquidity(a, lpseed, before.reverse, Some(add), ax, ay)?;
    let after = pool(pair)?;
    let dx = read(bx, 64)?.checked_sub(x0).ok_or(BALANCE)?;
    let dy = read(by, 64)?.checked_sub(y0).ok_or(BALANCE)?;
    require(
        after.s == before.s
            && after.l.checked_sub(add) == Some(before.l - withdraw)
            && verify_position(pos, nft, &w, lp.key)? == add
            && read(x, 36)? == physical
            && read(rx, 64)?.checked_add(dx) == Some(vx)
            && read(ry, 64)?.checked_add(dy) == Some(vy)
            && ry.lamports().checked_add(dy) == Some(lamports),
        BALANCE,
    )?;
    let pool_activation = read(pair, 472)?;
    let warmup_end = pool_activation.checked_add(86_400).ok_or(MATH)?;
    let farm_start = now
        .checked_add(farm_lab::stream::FARM_WARMUP_SECS)
        .ok_or(MATH)?;
    farm_lab::activate(pid, farm, farm_start)?;
    farm_lab::reconcile(pid, farm, now, physical)?;
    {
        let mut s = state.try_borrow_mut_data()?;
        s[18..26].copy_from_slice(&dx.to_le_bytes());
        s[26..34].copy_from_slice(&dy.to_le_bytes());
    }
    live::RateState::default().commit(state, now.max(warmup_end))
}

// Clamp the whole expansion before splitting. Carry follows the actual
// transfer, including on the last partial release or an empty reserve.
fn release(requested: u64, available: u64, carry: u8) -> (u64, u64, u8) {
    let amount = requested.min(available);
    let split = amount % 10 + u64::from(carry);
    let sale = amount / 10 + split / 10;
    (amount - sale, sale, (split % 10) as u8)
}

fn permissible(working: u64, burn: u64, supply: u64) -> bool {
    burn == 0
        || working
            .checked_sub(burn)
            .is_some_and(|x| x >= supply.div_ceil(1000))
}
pub fn tick(
    pid: &Key,
    a: &[AccountInfo],
    init: bool,
    extend: bool,
    ledger: Ledger,
) -> ProgramResult {
    let [state, feed, lp, bx, by, pair, rx, ry, _authority, _event, x, y, _token, _program, pos, nft, mint, treasury, book, rest @ ..] =
        a
    else {
        return Err(E::NotEnoughAccountKeys);
    };
    require(
        !extend && rest.len() == if init { 7 } else { 2 },
        E::InvalidInstructionData,
    )?;
    for (i, acc) in a.iter().enumerate() {
        require(!a[..i].iter().any(|k| k.key == acc.key), E::InvalidArgument)?;
    }
    let (holder, bl) = Key::find_program_address(&[b"lp"], pid);
    let (issuer, bi) = Key::find_program_address(&[b"mint"], pid);
    let lpseed: &[&[u8]] = &[b"lp", &[bl]];
    let mseed: &[&[u8]] = &[b"mint", &[bi]];
    let (work, bw) = Key::find_program_address(&[b"position"], pid);
    require(
        *lp.key == holder
            && *mint.key == issuer
            && *state.key == derived(pid, b"tick")
            && *book.key == derived(pid, b"book")
            && *bx.key == derived(pid, b"working-x")
            && *by.key == derived(pid, b"working-y")
            && *treasury.key == derived(pid, b"asset"),
        E::InvalidSeeds,
    )?;
    record(pid, state, TICK_LEN)?;
    record(pid, book, BOOK_LEN)?;
    position_keys(pos, nft, &work)?;
    asset(bx, &X, &holder)?;
    asset(by, &Y, &holder)?;
    asset(treasury, &X, &derived(pid, b"treasury"))?;
    let now = u64::try_from(Clock::get()?.unix_timestamp).map_err(|_| MATH)?;
    if init {
        ids(&a[5..14])?;
        validate_mints(x, y, &issuer)?;
        return adopt(pid, a, lpseed, mseed, (work, bw), now);
    }
    let before = validate_venue(&a[5..14], &issuer)?;
    let mobile = verify_position(pos, nft, &work, &holder)?;
    require(
        mobile > 0 && mobile < before.l && read(state, 1)? > 0,
        INVALID,
    )?;
    let market = Pool {
        l: before.l - mobile,
        s: before.s,
        fees: before.fees,
    };
    let mut rate = live::RateState::load(state)?;
    let observed = observation(feed, now)?;
    let conflict = price_guard::check_samples(
        &rest[0],
        read(feed, 0)?,
        observed.high,
        before.s,
        before.reverse,
    )?;
    let liquidity_vault = &rest[1];
    require(
        *liquidity_vault.key == derived(pid, b"liquidity_vault"),
        E::InvalidSeeds,
    )?;
    asset(liquidity_vault, &X, &issuer)?;
    let physical = read(x, 36)?;
    let supply = ledger.reconcile(pid, now, physical)?;
    let carry = rate.sale_remainder;
    let (raw_deposit, raw_sale, burn) = rate.settle(supply, &observed, feed, now)?;
    // Fixed-cap liquidity adjustment bounded per tick and by the 150,000 LRWA reserve vault.
    let reserve_avail = read(liquidity_vault, 64)?;
    let requested_expand = raw_deposit
        .checked_add(raw_sale)
        .ok_or(MATH)?
        .min(MAX_TICK_EXPAND);
    let (deposit, sale, next_carry) = release(requested_expand, reserve_avail, carry);
    let burn = burn.min(MAX_TICK_BURN);
    rate.sale_remainder = next_carry;
    if (deposit, sale, burn) == (0, 0, 0) {
        return rate.commit(state, now);
    }
    // Hard revert (never commit) when live spot diverges >±5% from 15m median,
    // so attackers cannot consume tick windows by sandwiching Tag 2.
    require(
        !price_guard::spot_diverges(observed.price, before.s, before.reverse),
        E::Custom(2),
    )?;
    if burn == 0 && conflict {
        rate.sale_remainder = carry;
        solana_msg::msg!("Price guard: raw samples and spot contradict mint");
        return rate.commit(state, now);
    }
    let (ax, ay) = before.amounts(mobile, before.s)?;
    if !permissible(ax, burn, supply) {
        solana_msg::msg!("Skipping LP burn at 0.1% inventory floor");
        return rate.commit(state, now);
    }
    let (dx, dy) = (read(state, 18)?, read(state, 26)?);
    let (untracked_x, untracked_y) = (
        read(bx, 64)?.checked_sub(dx).ok_or(BALANCE)?,
        read(by, 64)?.checked_sub(dy).ok_or(BALANCE)?,
    );
    let (vx, vy, lamports) = (read(rx, 64)?, read(ry, 64)?, ry.lamports());
    let pending = read(book, 1)?;
    let owed = read(treasury, 64)?;
    require(owed >= pending, BALANCE)?;
    let free_y = ay.checked_add(dy).ok_or(MATH)?;
    let token_only = before.s == if before.reverse { HIGH } else { LOW };
    if !token_only && free_y == 0 {
        // Interior deposits need SOL. Advance without withdrawing or
        // accounting for any mint, including its fractional treasury share.
        rate.sale_remainder = carry;
        solana_msg::msg!("Skipping LP adjustment without withdrawable SOL");
        return rate.commit(state, now);
    }
    // Only the corrective swap is solved for. The target amount from the
    // rate calculation is executed in full, even in a thin pool.
    let free_x = ax
        .checked_sub(burn)
        .and_then(|n| n.checked_add(deposit))
        .and_then(|n| n.checked_add(dx))
        .ok_or(MATH)?;
    let sell = burn == 0;
    let (a0, b0) = order(before.reverse, free_x, free_y);
    let quote = market.solve(a0, b0, sell != before.reverse)?;
    // Commit the interval without any LP movement, issuance or fractional
    // carry if this exact swap would take the observer out of range.
    if !price_guard::readable(quote.price, before.reverse) {
        rate.sale_remainder = carry;
        solana_msg::msg!("Price guard: projected spot outside observer range");
        return rate.commit(state, now);
    }
    let (qx, qy) = order(before.reverse, quote.x, quote.y);
    let floor = supply.div_ceil(1000);
    if burn > 0 && before.amounts(quote.add, quote.price)?.0 < floor {
        solana_msg::msg!("Skipping LP burn at post-deposit floor");
        return rate.commit(state, now);
    }
    liquidity(a, lpseed, before.reverse, None, ax, ay)?;
    let remaining = pool(pair)?;
    require(
        remaining.s == before.s
            && remaining.l == market.l
            && verify_position(pos, nft, &work, &holder)? == 0,
        BALANCE,
    )?;
    transfer_from_reserve(a, mint, liquidity_vault, bx, deposit, mseed)?;
    transfer_from_reserve(a, mint, liquidity_vault, treasury, sale, mseed)?;
    burn_from_lp(a, lp, bx, x, burn, lpseed)?;
    require(
        read(bx, 64)?.checked_sub(untracked_x) == Some(free_x)
            && read(by, 64)?.checked_sub(untracked_y) == Some(free_y),
        BALANCE,
    )?;
    if quote.amount != 0 {
        let (src, dst) = if sell { (bx, by) } else { (by, bx) };
        swap(
            a,
            lp,
            src,
            dst,
            SwapParams {
                amount: quote.amount,
                minimum: quote.output,
                partial: true,
                reverse: before.reverse,
            },
            lpseed,
        )?;
    }
    require(
        read(bx, 64)?.checked_sub(untracked_x) == Some(qx)
            && read(by, 64)?.checked_sub(untracked_y) == Some(qy)
            && pool(pair)?.s == quote.price,
        BALANCE,
    )?;
    liquidity(a, lpseed, before.reverse, Some(quote.add), qx, qy)?;
    let after = pool(pair)?;
    let dust_x = read(bx, 64)?.checked_sub(untracked_x).ok_or(BALANCE)?;
    let dust_y = read(by, 64)?.checked_sub(untracked_y).ok_or(BALANCE)?;
    require(
        verify_position(pos, nft, &work, &holder)? == quote.add
            && after.s == quote.price
            && after.l.checked_sub(quote.add) == Some(market.l)
            && read(treasury, 64)?.checked_sub(owed) == Some(sale)
            && read(liquidity_vault, 64)? == reserve_avail - deposit - sale
            && physical.checked_sub(burn) == Some(read(x, 36)?)
            && (read(rx, 64)? as u128) + (dust_x as u128) + (burn as u128)
                == (vx as u128) + (dx as u128) + (deposit as u128)
            && (read(ry, 64)? as u128) + (dust_y as u128) == (vy as u128) + (dy as u128)
            && (ry.lamports() as u128) + (dust_y as u128) == (lamports as u128) + (dy as u128),
        BALANCE,
    )?;
    book.try_borrow_mut_data()?[1..9]
        .copy_from_slice(&pending.checked_add(sale).ok_or(MATH)?.to_le_bytes());
    {
        let mut s = state.try_borrow_mut_data()?;
        s[18..26].copy_from_slice(&dust_x.to_le_bytes());
        s[26..34].copy_from_slice(&dust_y.to_le_bytes());
    }
    ledger.reconcile(pid, now, physical.checked_sub(burn).ok_or(MATH)?)?;
    rate.commit(state, now)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn capped_release_matches_total_and_preserves_carry() {
        for requested in [0,1,10,77,1_000,u64::MAX] {
            for available in [0,1,9,10,11,20,65,100,u64::MAX] {
                for carry in 0..10 {
                    let (lp,sale,next) = release(requested,available,carry);
                    let released = requested.min(available);
                    assert_eq!(lp+sale,released);
                    assert_eq!(10*u128::from(sale)+u128::from(next),u128::from(released)+u128::from(carry));
                    assert!(next < 10);
                }
            }
        }
    }

    #[test]
    fn sale_uses_pending_and_only_reduces_for_liquidity_or_price() {
        let q = 1u128 << 64;
        for reverse in [false, true] {
            let v = Venue {
                l: 50_000_000_000 * q,
                s: q,
                reverse,
                fees: Fees {
                    numerator: 3_000_000,
                    only_b: false,
                },
            };
            let (depth, cap) = v.depth(true).unwrap();
            assert_eq!(v.sale_amount(80_000_000, 1_000_000, cap), Ok(80_000_000));
            assert_eq!(v.sale_amount(depth, 1_000_000, cap), Ok(depth));
            let fill = v.sale_amount(depth, 1_003_000, cap).unwrap();
            assert!(fill > 300_000_000 && fill < depth);
            let pool = Pool {
                l: v.l,
                s: v.s,
                fees: v.fees,
            };
            let (_, out) = pool.swap_output(!reverse, fill).unwrap();
            assert!(out >= v.minimum(true, fill, 1_003_000).unwrap() && out <= cap);
            assert!(
                pool.swap_output(!reverse, fill + 1).unwrap().1
                    < v.minimum(true, fill + 1, 1_003_000).unwrap()
            );
            assert_eq!(v.sale_amount(depth, 1_100_000, cap), Err(E::Custom(4)));
            assert_eq!(v.sale_amount(1, 1_000_000, cap), Err(E::Custom(4)));
            assert_eq!(v.sale_amount(0, 1_000_000, cap), Err(E::Custom(4)));
        }
    }
    #[test]
    fn buy_reduces_the_slice_at_the_three_sol_opening_in_both_orders() {
        // Arithmetic fixture with 2.85 SOL against 48,720 X in native A/B order.
        for (reverse, l, s) in [
            (
                false,
                217_368_091_632_263_793_693_383_990_781,
                4_461_578_235_222_145_050,
            ),
            (
                true,
                217_368_091_632_263_793_721_853_990_781,
                76_269_505_762_459_317_323,
            ),
        ] {
            let fees = Fees {
                numerator: 3_000_000,
                only_b: false,
            };
            let venue = Venue {
                l,
                s,
                reverse,
                fees,
            };
            let (depth, cap) = venue.depth(false).unwrap();
            assert_eq!((depth, cap), (28_499_999, 487_199_999));
            // A reference slightly below spot exercises the partial input path
            // even though the fee is now accounted for before slippage.
            let price = 58_322;
            let pool = Pool { l, s, fees };
            let output = |n| pool.swap_output(reverse, n).unwrap().1;
            let minimum = |n| venue.minimum(false, n, price).unwrap();
            let slice = 600_000_000 / PERIODS;
            assert!(output(slice) < minimum(slice));
            assert_eq!(venue.buy_amount(20_000_000, price, cap), Ok(20_000_000));
            let fill = venue.buy_amount(slice, price, cap).unwrap();
            assert!(fill >= 20_000_000 && fill < slice);
            assert_eq!(output(fill), minimum(fill));
            assert!(output(fill + 1) < minimum(fill + 1));
            assert_eq!(venue.buy_amount(slice, 57_000, cap), Err(E::Custom(4)));
            assert_eq!(venue.buy_amount(0, price, cap), Err(E::Custom(4)));
        }
    }
    #[test]
    fn floor_is_absolute_and_has_no_rate_cap() {
        assert!(permissible(900, 800, 100000));
        assert!(!permissible(900, 801, 100000));
        assert!(!permissible(900, 800, 100001));
        assert!(!permissible(0, 1, 100000));
        assert!(permissible(0, 0, 100000));
    }
    #[test]
    fn addresses() {
        assert_eq!(
            PAIR,
            Key::find_program_address(&[b"cpool", X.max(Y).as_ref(), X.min(Y).as_ref()], &CP).0
        );
        for (k, m) in [(VX, X), (VY, Y)] {
            assert_eq!(
                k,
                Key::find_program_address(&[b"token_vault", m.as_ref(), PAIR.as_ref()], &CP).0
            );
        }
        assert_eq!(EVENT, derived(&CP, b"__event_authority"));
    }
}
