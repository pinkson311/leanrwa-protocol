use crate::filter::*;
use solana_program_error::ProgramError;

const BASE: u64 = 1_000_000;
const Q: u128 = 1 << 64;
const ONE_LAMPORT: u128 = Q.div_ceil(1_000);

#[cfg(any(feature = "local-fixture", feature = "mainnet", feature = "devnet"))]
#[test]
fn customizable_pool_and_vault_addresses() {
    use crate::instruction::{WSOL, X};
    use solana_pubkey::Pubkey;
    // DAMM sorts the PDA seeds independently of token A/B order.
    let (a, b) = (X.max(WSOL), X.min(WSOL));
    assert_eq!(
        Pubkey::find_program_address(&[b"cpool", a.as_ref(), b.as_ref()], &CP).0,
        POOL
    );
    for (mint, vault) in [(X, VAULT_X), (WSOL, VAULT_Y)] {
        assert_eq!(
            Pubkey::find_program_address(&[b"token_vault", mint.as_ref(), POOL.as_ref()], &CP).0,
            vault
        );
    }
}

#[test]
fn reciprocal_lamport_floors_and_range() {
    // Big-integer oracle: (10**6 << 128) // root**2. Rounding a reciprocal
    // root first gets both the one-lamport and the overflow boundary wrong.
    const OVERFLOW: u128 = 1_000 << 32;
    for (root, expected) in [
        (OVERFLOW + 1, 18_446_744_073_700_961_681),
        (Q / 2, 4_000_000),
        (Q - 1, BASE),
        (Q, BASE),
        (Q + 1, BASE - 1),
        (2 * Q, 250_000),
        (41_774_528_774_800_613_120, 194_991),
        (1_000 * Q, 1),
    ] {
        assert_eq!(reciprocal_spot(root), Ok(expected));
    }
    for root in [LOW, OVERFLOW, 1_000 * Q + 1, HIGH] {
        assert_eq!(reciprocal_spot(root), Err(ProgramError::Custom(6)));
    }
    for root in [0, LOW - 1, HIGH + 1, u128::MAX] {
        assert_eq!(reciprocal_spot(root), Err(MARKET));
    }
}

#[test]
fn exact_lamport_floors_and_range() {
    assert_eq!((FEED, SIZE), (520, 168));
    assert_eq!(
        (LOW, HIGH),
        (4_295_048_016, 79_226_673_521_066_979_257_578_248_091)
    );
    // Independent big-integer vectors for (root**2 * 10**6) >> 128.
    for (root, expected) in [
        (ONE_LAMPORT, 1),
        (Q / 2, 250_000),
        (Q - 1, BASE - 1),
        (Q, BASE),
        (Q + 1, BASE),
        (22_136_092_887_629_345_824, 1_439_999),
        (22_773_741_490_847_380_009, 1_524_155),
        (2 * Q - 1, 3_999_999),
        (2 * Q, 4_000_000),
        ((1 << 84) + Q - 1, 1_099_513_724_928_999_999),
        ((1 << 96) / 1000, u64::MAX),
    ] {
        assert_eq!(spot(root), Ok(expected));
    }
    for root in [0, LOW - 1, HIGH + 1, u128::MAX] {
        assert_eq!(spot(root), Err(MARKET));
    }
    for root in [LOW, ONE_LAMPORT - 1, (1 << 96) / 1000 + 1, HIGH] {
        assert_eq!(spot(root), Err(ProgramError::Custom(6)));
    }
}

#[cfg(any(feature = "local-fixture", feature = "mainnet", feature = "devnet"))]
#[test]
fn fair_launch_pool_checks() {
    use crate::instruction::{WSOL, X};
    use solana_account_info::AccountInfo;
    use solana_sysvar::clock::Clock;

    const NOW: u64 = 1_800_000_000;
    fn sample(data: &mut [u8]) -> Result<Head> {
        let mut lamports = 1;
        let pool = AccountInfo::new(&POOL, false, false, &mut lamports, data, &CP, false);
        let clock = Clock {
            slot: 500_000_000,
            unix_timestamp: NOW as i64,
            ..Clock::default()
        };
        market(&[pool], &clock, NOW)
    }

    let mut d = [0u8; 1112];
    d[..8].copy_from_slice(&[241, 154, 109, 4, 17, 177, 109, 188]);
    d[8..16].copy_from_slice(&3_000_000u64.to_le_bytes());
    d[48..54].copy_from_slice(&[20, 0, 20, 0, 0, 0]);
    d[168..200].copy_from_slice(X.as_ref());
    d[200..232].copy_from_slice(WSOL.as_ref());
    d[232..264].copy_from_slice(VAULT_X.as_ref());
    d[264..296].copy_from_slice(VAULT_Y.as_ref());
    d[360] = 1;
    d[424..440].copy_from_slice(&LOW.to_le_bytes());
    d[440..456].copy_from_slice(&HIGH.to_le_bytes());
    d[472..480].copy_from_slice(&NOW.to_le_bytes());
    d[480..487].copy_from_slice(&[1, 0, 0, 0, 0, 1, 1]);
    d[696] = 1;

    // Full-range dammLiquidity vectors for 48,720 X and 9.5 or 95 SOL.
    for (root, price) in [
        (8_145_690_136_388_171_515u128, 194_991),
        (25_758_933_937_447_397_395, 1_949_917),
    ] {
        d[152..168].copy_from_slice(&root.to_le_bytes());
        d[456..472].copy_from_slice(&root.to_le_bytes());
        assert_eq!(
            sample(&mut d),
            Ok(Head {
                at: NOW,
                price,
                warmup_end: NOW + LAUNCH_WARMUP
            })
        );
    }
    // Only the current root prices the observation, even after a large trade.
    d[456..472].copy_from_slice(&ONE_LAMPORT.to_le_bytes());
    for initial in [LOW + 1, Q, HIGH - 1] {
        d[152..168].copy_from_slice(&initial.to_le_bytes());
        assert_eq!(
            sample(&mut d),
            Ok(Head {
                at: NOW,
                price: 1,
                warmup_end: NOW + LAUNCH_WARMUP
            })
        );
    }
    for initial in [0, LOW - 1, LOW, HIGH, HIGH + 1] {
        let mut bad = d;
        bad[152..168].copy_from_slice(&initial.to_le_bytes());
        assert_eq!(sample(&mut bad), Err(MARKET));
    }
    // Fees affect execution, never the sampled marginal price.
    for fee in [100_000u64, 20_000_000, 100_000_000] {
        let mut other = d;
        other[8..16].copy_from_slice(&fee.to_le_bytes());
        other[484] = 1;
        assert_eq!(
            sample(&mut other),
            Ok(Head {
                at: NOW,
                price: 1,
                warmup_end: NOW + LAUNCH_WARMUP
            })
        );
        other[484] = 2;
        assert_eq!(sample(&mut other), Err(MARKET));
    }
    for offset in (0..8)
        .chain(16..48)
        .chain(54..152)
        .chain(168..296)
        .chain(424..456)
        .chain(480..484)
        .chain(485..487)
        .chain([360, 696])
    {
        let mut bad = d;
        bad[offset] ^= 1;
        assert_eq!(sample(&mut bad), Err(MARKET), "offset {offset}");
    }
    let mut future = d;
    future[472..480].copy_from_slice(&(NOW + 1).to_le_bytes());
    assert_eq!(sample(&mut future), Err(MARKET));
    // Mints and vaults must change sides together. Both orders publish Y per X.
    let mut reversed = d;
    reversed[168..232].rotate_left(32);
    assert_eq!(sample(&mut reversed), Err(MARKET));
    reversed[232..296].rotate_left(32);
    reversed[456..472].copy_from_slice(&(2 * Q).to_le_bytes());
    d[456..472].copy_from_slice(&(Q / 2).to_le_bytes());
    assert_eq!(
        sample(&mut reversed),
        Ok(Head {
            at: NOW,
            price: 250_000,
            warmup_end: NOW + LAUNCH_WARMUP
        })
    );
    assert_eq!(sample(&mut d), sample(&mut reversed));
    reversed[168..232].rotate_left(32);
    assert_eq!(sample(&mut reversed), Err(MARKET));
    d[456..472].copy_from_slice(&(ONE_LAMPORT - 1).to_le_bytes());
    assert_eq!(sample(&mut d), Err(ProgramError::Custom(6)));
}

struct Stream {
    history: [u8; SIZE],
    feed: [u8; FEED],
    now: u64,
    warmup_end: u64,
}

impl Stream {
    fn new() -> Self {
        Self::at_price(BASE)
    }

    fn at_price(price: u64) -> Self {
        Self::with_warmup(price, 0)
    }

    fn with_warmup(price: u64, warmup_end: u64) -> Self {
        let mut s = Self {
            history: [0; SIZE],
            feed: [0; FEED],
            now: 1000,
            warmup_end,
        };
        let head = Head {
            at: s.now,
            price,
            warmup_end,
        };
        observe(&mut s.history, &mut s.feed, true, head, s.now).unwrap();
        s
    }

    fn step(&mut self, dt: u64, price: u64) {
        self.now += dt;
        let head = Head {
            at: self.now,
            price,
            warmup_end: self.warmup_end,
        };
        observe(&mut self.history, &mut self.feed, false, head, self.now).unwrap();
    }

    fn row(&self) -> [u64; 5] {
        assert_eq!(&self.feed[512..], b"ATHREF03");
        assert_eq!(self.feed[..32], self.feed[32..64]);
        core::array::from_fn(|i| number(&self.feed, 32 + 8 * i).unwrap())
    }
}

#[test]
fn one_lamport_survives_history_and_publication() {
    let mut s = Stream::at_price(1);
    for _ in 0..15 {
        s.step(60, 1);
    }
    assert_eq!(s.row(), [1900, 1, 1, 1, 1]);
    s.step(60, 2);
    assert_eq!(s.row(), [1960, 1, 1, 1, 1]);
    assert_eq!(lamports(0), Err(STATE));
}

#[test]
fn equal_weight_buckets_and_per_sample_clamp() {
    let mut s = Stream::new();
    let anchor = s.history;
    s.step(0, 8 * BASE);
    s.step(59, 8 * BASE);
    assert_eq!(s.history, anchor);
    s.step(1, BASE);
    assert_eq!(s.history[32], 1);
    assert_eq!(number(&s.history, 33), Ok(BASE));
    assert_eq!(s.history[41], 60);
    // 9 buckets at BASE, 6 buckets at 2*BASE (equal weight 60s regardless of dt).
    for _ in 0..7 {
        s.step(60, BASE);
    }
    s.step(60, 2 * BASE); // bucket 9 (left endpoint BASE)
    for _ in 0..5 {
        s.step(240, 2 * BASE); // buckets 10..14 (left endpoint 2*BASE)
    }
    assert_eq!(s.feed, [0; FEED]);
    s.step(240, 3 * BASE); // bucket 15 -> publishes median = BASE
    assert_eq!(s.row(), [s.now, BASE, BASE, BASE, BASE]);
    // 2 more steps holding 2*BASE -> 8 buckets >= 1.2*BASE -> median = 1.2*BASE (clamped to +20%),
    // high stays BASE until 12 consecutive rows exceed it.
    s.step(60, 2 * BASE);
    s.step(60, 2 * BASE);
    assert_eq!(s.row(), [s.now, 1_200_000, BASE, BASE, BASE]);
    let snapshot = (s.history, s.feed);
    let earlier = Head {
        at: s.now - 1,
        price: BASE,
        warmup_end: 0,
    };
    assert_eq!(
        observe(&mut s.history, &mut s.feed, false, earlier, earlier.at),
        Err(TIME)
    );
    assert_eq!((s.history, s.feed), snapshot);
    // Huge jump is clamped to +20% relative to the last published price (1.2M -> 1.44M).
    s.step(60, 100 * BASE);
    assert_eq!(number(&s.history, 33), Ok(1_440_000)); // prior head 2*BASE clamped to 1.2 * 1.2M
    s.step(60, BASE);
    assert_eq!(number(&s.history, 33), Ok(1_440_000)); // 100*BASE clamped to 1.2 * 1.2M
}

#[test]
fn warmup_floating_baseline_and_twelve_row_confirmed_ath() {
    // 24h warmup: launch spike (clamped +20%/sample) floats up and down without ratcheting ATH.
    let mut s = Stream::with_warmup(BASE, 1000 + LAUNCH_WARMUP);
    for _ in 0..15 {
        s.step(60, BASE);
    }
    assert_eq!(s.row()[1..], [BASE, BASE, BASE, BASE]);
    for _ in 0..15 {
        s.step(60, 5 * BASE);
    }
    assert_eq!(s.row()[1..], [1_200_000, 1_200_000, 1_200_000, 1_200_000]);
    for _ in 0..15 {
        s.step(60, BASE);
    }
    assert_eq!(s.row()[1..], [BASE, BASE, BASE, BASE]);
    assert_eq!(s.feed[72..512], [0; 440]);

    // Post-warmup: a spike lasting <12 publications cannot raise ATH; row 12 promotes ATH.
    let mut s = Stream::new();
    let high = 2 * BASE;
    for _ in 0..15 {
        s.step(60, BASE);
    }
    assert_eq!(s.row()[1..], [BASE, BASE, BASE, BASE]);
    // 8 samples at 1.2M fill the median (8/15 = majority) on step 9 -> 1st high pub;
    // ATH stays BASE for publications 1..11, then promotes to 1.2M on publication 12.
    for _ in 0..9 {
        s.step(60, 1_200_000);
    }
    assert_eq!(s.row()[1..], [1_200_000, BASE, BASE, BASE]);
    for _ in 0..10 {
        s.step(60, 1_200_000);
    }
    assert_eq!(s.row()[1..], [1_200_000, BASE, BASE, BASE]);
    s.step(60, 1_200_000);
    assert_eq!(s.row()[1..], [1_200_000, 1_200_000, BASE, BASE]);
    // 240s gap survives without resetting the window.
    let before_gap = s.now;
    s.step(240, 1_200_000);
    assert_eq!(s.now, before_gap + 240);
    assert_eq!(s.history[32], 15);
    assert_eq!(s.row()[0], s.now);
    // 241s gap re-anchors the window and clears prior rows on next publication.
    let old = s.feed;
    s.step(241, 1_200_000);
    assert_eq!(s.history[32], 0);
    for _ in 0..14 {
        s.step(60, 1_200_000);
    }
    assert_eq!(s.feed, old);
    s.step(60, high);
    assert_eq!(s.feed[72..512], [0; 440]);
    assert_eq!(s.row()[1..], [1_200_000, 1_200_000, 1_200_000, BASE]);
}

#[test]
fn median_matches_equal_weight_fifteen_bucket_window() {
    let mut s = Stream::new();
    let mut previous = BASE;
    let mut samples = Vec::new();
    let mut rng = 37u64;
    for i in 0..500 {
        rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1);
        let dt = 60 + rng % 181; // always within [60, 240]
        let raw_price = BASE + (rng % (BASE / 5));
        let published = if s.feed == [0; FEED] {
            0
        } else {
            number(&s.feed, 8).unwrap()
        };
        let clamped = if published > 0 {
            let lo = (u128::from(published) * 4 / 5)
                .min(u128::from(published.saturating_sub(1)))
                .max(1) as u64;
            let hi = (u128::from(published) * 6 / 5)
                .max(u128::from(published.saturating_add(1)))
                .min(u128::from(u64::MAX)) as u64;
            previous.clamp(lo, hi)
        } else {
            previous
        };
        samples.push(clamped);
        previous = raw_price;
        s.step(dt, raw_price);
        if samples.len() < 15 {
            assert_eq!(s.feed, [0; FEED]);
        } else {
            let mut win = samples[samples.len() - 15..].to_vec();
            win.sort_unstable();
            assert_eq!(s.row()[1], win[7]);
        }
        if i == 14 {
            assert_eq!(s.history[32], 15);
        }
    }
}

#[test]
fn malformed_private_state_fails_before_replay_or_reanchor() {
    let mut s = Stream::new();
    for _ in 0..15 {
        s.step(60, BASE);
    }
    for (offset, value) in [
        (0, 0),
        (8, 0),
        (16, 0),
        (24, 0),
        (32, 16),
        (33, 0),
        (41, 59),
        (167, 61),
    ] {
        let mut bad = s.history;
        if matches!(offset, 8 | 16 | 24 | 33) {
            bad[offset..offset + 8].fill(0);
        } else {
            bad[offset] = value;
        }
        for dt in [0, 60, 241] {
            let before = (bad, s.feed);
            let head = Head {
                at: s.now + dt,
                price: BASE,
                warmup_end: 0,
            };
            assert_eq!(
                observe(&mut bad, &mut s.feed, false, head, head.at),
                Err(STATE)
            );
            assert_eq!((bad, s.feed), before);
        }
    }
}
