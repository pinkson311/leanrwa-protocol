"""Offline sBPF regression. Run scripts/build_devnet.sh and scripts/build_localnet.sh first."""
import json
from pathlib import Path
from struct import pack, unpack_from
import sys
from unittest.mock import patch

from solders.account import Account
from solders.keypair import Keypair
from solders.instruction import AccountMeta, Instruction
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from keeper.protocol import TOKEN, TOKEN_2022, WSOL, pda, damm_addresses
from programs import xstocks_farm as farm
from programs.handover import setup_instructions

UNIT = 10**6


def run(local, short=False):
    config = json.loads((ROOT / 'config/devnet.json').read_text())
    router, observer, mint, fee = [Pubkey.from_string(config[k]) for k in ('market','observer','x','fee_wallet')]
    assert str(fee) == (ROOT / "config/fee-wallet.txt").read_text().strip()
    vm = LiteSVM().with_transaction_history(0)
    vm.add_program_from_file(router, str(ROOT / '.devnet/deploy' / ('market_localnet.so' if local else 'market.so')))
    payer = Keypair()
    user = payer.pubkey()
    vm.airdrop(user, 10**10)
    keys = damm_addresses(router, observer, mint, user)
    source = farm.token_ata(keys['mint'], mint, TOKEN)
    def send(*ixs, fail=False, signer=payer):
        tx = Transaction.new_signed_with_payer(ixs, signer.pubkey(), [signer], vm.latest_blockhash())
        assert len(bytes(tx)) <= 1232
        res = vm.send_transaction(tx)
        if isinstance(res, FailedTransactionMetadata):
            assert fail, (res.err(), res.meta().logs()[-10:])
        else:
            assert not fail
    def put(k, raw, program=TOKEN):
        vm.set_account(k, Account(vm.minimum_balance_for_rent_exemption(len(raw)), raw, program))
    def balance(k, offset=64):
        return unpack_from('<Q', vm.get_account(k).data, offset)[0]
    def token(k, owner, m, amount, program=TOKEN):
        put(k, bytes(m) + bytes(owner) + pack('<Q36xB56x', amount, 1), program)
    def set_time(day):
        clock = vm.get_clock()
        clock.unix_timestamp = 1_800_000_000 + day * 86400
        vm.set_clock(clock)
    set_time(0)
    put(WSOL, pack('<44xBB36x', 9, 1))
    put(mint, pack('<I32sQBB36x', int(not local), bytes(keys['mint']), 1_000_000*UNIT, 6, 1))
    token(source, keys['mint'], mint, 400_000*UNIT + (0 if short else 0) - int(short))
    send(*setup_instructions(keys, 6), fail=short)
    if short:
        assert vm.get_account(keys['farm']) is None
        assert vm.get_account(mint).data[:4] == bytes([1,0,0,0])
        return
    assert vm.get_account(mint).data[:4] == bytes(4)
    assert balance(mint, 36) == 1_000_000*UNIT
    assert balance(source) == 0
    vault = pda(router, b'farm_vault')
    assert balance(vault) == 250_000*UNIT
    assert balance(keys['liquidity_vault']) == 150_000*UNIT
    assert vm.get_account(keys['farm']).data[0] == (3 if local else 0)
    barn = pda(router, b'barn')
    assert len(vm.get_account(barn).data) == 1689 and vm.get_account(barn).data[0] == 3
    if not local:
        return  # production needs Tag 3 and the actual external venue
    token(farm.token_ata(user, mint, TOKEN), user, mint, 600_000*UNIT)
    pools = json.loads((ROOT / 'config/devnet-xstocks.json').read_text())['pools']
    stocks = [(p['symbol'], Pubkey.from_string(p['mint'])) for p in pools]
    args = (router, mint, fee, user)
    send(farm.barn_stake_instruction(*args, 50_000*UNIT))
    with patch.object(farm, 'XSTOCK_POOLS', stocks):
        for i, (_, stock) in enumerate(stocks):
            put(stock, pack('<44xBB36x', 8, 1), TOKEN_2022)
            for owner in [user, fee, keys['farm'], pda(router, b'barn')]:
                token(farm.token_ata(owner, stock), owner, stock,
                      100_000_000 if owner == user else 0, TOKEN_2022)
            ix = farm.deposit_delta_instruction if i % 2 else farm.deposit_instruction
            deposit = ix(*args, i, 100_000_000)
            # Exercise the compiled program independently of client validation.
            if i < 2:
                # An otherwise valid ATA for another wallet must never collect this fee.
                other = Keypair().pubkey()
                other_ata = farm.token_ata(other, stock)
                token(other_ata, other, stock, 0, TOKEN_2022)
                metas = list(deposit.accounts)
                assert metas[6].pubkey == farm.token_ata(fee, stock)
                metas[6] = AccountMeta(other_ata, False, True)
                send(Instruction(router, deposit.data, metas), fail=True)
                assert balance(other_ata) == 0
                assert balance(farm.token_ata(user, stock)) == 100_000_000
                for bps in [0, 250, 499, 501]:
                    wrong = deposit.data[:-2] + pack('<H', bps)
                    send(Instruction(router, wrong, deposit.accounts), fail=True)
                assert balance(farm.token_ata(user, stock)) == 100_000_000
                assert balance(farm.token_ata(fee, stock)) == 0
            send(deposit)
            assert balance(farm.token_ata(fee, stock)) == 2_500_000
            assert balance(farm.token_ata(keys['farm'], stock)) == 95_000_000
            send(farm.barn_claim_instruction(*args, i))
            assert balance(farm.token_ata(user, stock)) == 0
        for day in (1, 3, 7, 8):
            set_time(day)
            for i, (_, stock) in enumerate(stocks):
                send(farm.barn_claim_instruction(*args, i))
                due = 2_500_000 * min(day, 7) // 7
                assert balance(farm.token_ata(user, stock)) == due
                assert balance(farm.token_ata(barn, stock)) == 2_500_000 - due
        set_time(120)
        draws = []
        for i, (_, stock) in enumerate(stocks):
            prev = balance(vault)
            send(farm.withdraw_instruction(*args, i))
            draws.append(prev - balance(vault))
            assert balance(farm.token_ata(fee, stock)) == 2_500_000
            assert balance(farm.token_ata(user, stock)) == 97_500_000
        assert min(draws) > 0 and max(draws)-min(draws) <= 2 and balance(vault) > 0, draws
        assert balance(keys['farm'], 65) + balance(vault) == 250_000*UNIT
        assert balance(mint, 36) == 1_000_000*UNIT
        # Barn clock drift tolerance: Clock 2s behind barn.last must not revert claim/unstake.
        c = vm.get_clock()
        c.unix_timestamp -= 2
        vm.set_clock(c)
        send(farm.barn_claim_instruction(*args, 0))
        send(farm.barn_unstake_instruction(*args, 50_000*UNIT))
        set_time(120)
        print('Day 120 draws', draws, 'remaining', balance(vault))
        # Two owners, three funding rounds. Run the exact tape on a clean Barn
        # after the 120-day regression (the existing stream has fully vested).
        alice, bob = Keypair(), Keypair()
        stock = stocks[0][1]
        def account(signer):
            return farm.token_ata(signer.pubkey(), stock)
        for signer in (alice,bob):
            vm.airdrop(signer.pubkey(),10**9)
            token(farm.token_ata(signer.pubkey(),mint,TOKEN),signer.pubkey(),mint,10*UNIT)
            token(account(signer),signer.pubkey(),stock,0,TOKEN_2022)
        def action(signer, fn, amount):
            send(fn(router,mint,fee,signer.pubkey(),amount),signer=signer)
        def fund(share):
            token(account(payer),user,stock,share*40,TOKEN_2022)
            send(farm.deposit_instruction(*args,0,share*40))
        def claims():
            for signer in (alice,bob):
                action(signer,farm.barn_claim_instruction,0)
            return balance(account(alice)), balance(account(bob))
        def vault_x():
            return balance(farm.token_ata(barn,stock))
        acc0 = int.from_bytes(vm.get_account(barn).data[25:41], 'little')
        def trace(step, paid):
            data = vm.get_account(barn).data
            acc = int.from_bytes(data[25:41], 'little') - acc0
            print(
                f"BARN_TRACE step={step} alice={paid[0]} bob={paid[1]}"
                f" vault={vault_x()} budget={balance(barn, 73)}"
                f" released={balance(barn, 81)} acc={acc} carry={balance(barn, 57)}"
            )
        action(alice,farm.barn_stake_instruction,UNIT)
        action(bob,farm.barn_stake_instruction,2*UNIT)
        fund(700_000_000)
        action(bob,farm.barn_unstake_instruction,2*UNIT)
        paid = claims()
        assert paid==(0,0) and vault_x()==700_000_000
        trace('day120', paid)
        set_time(123)
        action(bob,farm.barn_stake_instruction,UNIT)
        # Day three: only four SPYx roll forward. Already earned rewards stay with Alice.
        fund(700_000_000)
        paid = claims()
        assert paid==(300_000_000,0)
        assert balance(barn,73)==1_100_000_000
        trace('day123', paid)
        set_time(130)
        paid = claims()
        assert paid==(850_000_000,550_000_000) and vault_x()==0
        trace('day130', paid)
        action(bob,farm.barn_stake_instruction,UNIT)
        fund(250_000_000)
        set_time(137)
        paid = claims()
        assert paid==(933_333_333,716_666_666) and vault_x()==1
        trace('day137', paid)
        action(alice,farm.barn_unstake_instruction,UNIT)
        action(bob,farm.barn_unstake_instruction,2*UNIT)
        paid = claims()
        assert paid==(933_333_333,716_666_667) and vault_x()==0
        trace('exit', paid)
        paid = claims()
        assert paid==(933_333_333,716_666_667)
        trace('repeat', paid)
        print('PASS two-owner stream, same-time exit, day-3 rollover and last-unit reconciliation')
        # Dust below 0.01 xStock (1_000_000 raw units) must fail both client-side and on-chain.
        try:
            farm.deposit_instruction(*args, 0, 999_999)
        except ValueError:
            pass
        else:
            raise AssertionError('client accepted dust deposit < 1_000_000')
        dust_ix = farm.deposit_instruction(*args, 0, 1_000_000)
        send(Instruction(dust_ix.program_id, pack('<BBQH', 10, 0, 999_999, 500), dust_ix.accounts), fail=True)
        # Pro-rata recovery if issuer permanentDelegate shrinks vault_x below tracked total (pool 1).
        stock1 = stocks[1][1]
        token(farm.token_ata(user, stock1), user, stock1, 2_000_000, TOKEN_2022)
        send(farm.deposit_instruction(*args, 1, 2_000_000)) # net = 1_900_000
        vault1 = farm.token_ata(keys['farm'], stock1)
        assert balance(vault1) == 1_900_000
        # Simulate issuer seizing 900_000 raw units from the shared pool vault.
        token(vault1, keys['farm'], stock1, 1_000_000, TOKEN_2022)
        # New deposit into impaired pool must be refused.
        token(farm.token_ata(user, stock1), user, stock1, 1_000_000, TOKEN_2022)
        send(farm.deposit_instruction(*args, 1, 1_000_000), fail=True)
        # Existing farmer still recovers exact pro-rata share (1_000_000) instead of being bricked.
        before_u = balance(farm.token_ata(user, stock1))
        send(farm.withdraw_instruction(*args, 1))
        assert balance(farm.token_ata(user, stock1)) == before_u + 1_000_000

        # Barn v3 dust-queue protection: share < (left >> 4) queues in pending without resetting stream.start/budget.
        stock2 = stocks[2][1]
        token(farm.token_ata(alice.pubkey(), stock2), alice.pubkey(), stock2, 0, TOKEN_2022)
        action(alice, farm.barn_stake_instruction, UNIT)
        p2 = 25 + 2 * 72
        # Fund a large fee (400M share), wait 1s so stream is active, then deposit dust (1M < 400M >> 4 = 25M).
        big_gross = 16_000_000_000  # 5% = 800M -> Barn share = 400M
        dust_gross = 40_000_000     # 5% = 2M -> Barn share = 1M
        token(farm.token_ata(user, stock2), user, stock2, big_gross, TOKEN_2022)
        send(farm.deposit_instruction(*args, 2, big_gross))
        c = vm.get_clock(); c.unix_timestamp += 1; vm.set_clock(c)
        s_start = balance(barn, p2 + 40)
        s_budget = balance(barn, p2 + 48)
        assert balance(barn, p2 + 64) == 0
        token(farm.token_ata(user, stock2), user, stock2, dust_gross, TOKEN_2022)
        send(farm.deposit_instruction(*args, 2, dust_gross))
        assert balance(barn, p2 + 40) == s_start
        assert balance(barn, p2 + 48) == s_budget
        assert balance(barn, p2 + 64) == 1_000_000
        # Advance 15 days so active stream finishes and queued pending promotes and vests completely.
        set_time(152)
        action(alice, farm.barn_claim_instruction, 2)
        assert balance(barn, p2 + 64) == 0
        assert balance(farm.token_ata(alice.pubkey(), stock2)) == s_budget + 1_000_000
        print('PASS Barn v3 dust-queue protection and pending promotion')

        # Tag 14 Barn pro-rata claim cap: if issuer shrinks barn_xstock_vault by 50%, claim succeeds pro-rata.
        stock3 = stocks[3][1]
        token(farm.token_ata(alice.pubkey(), stock3), alice.pubkey(), stock3, 0, TOKEN_2022)
        p3 = 25 + 3 * 72
        token(farm.token_ata(user, stock3), user, stock3, 400_000_000, TOKEN_2022)
        send(farm.deposit_instruction(*args, 3, 400_000_000))  # 10M Barn share
        barn_v3 = farm.token_ata(barn, stock3)
        full_bal = balance(barn_v3)
        outstanding = balance(barn, p3 + 16) - balance(barn, p3 + 24)
        assert full_bal == outstanding
        set_time(160)
        # Simulate issuer seizing half the Barn xStock vault.
        token(barn_v3, barn, stock3, full_bal // 2, TOKEN_2022)
        before_claimed = balance(barn, p3 + 24)
        before_alice = balance(farm.token_ata(alice.pubkey(), stock3))
        action(alice, farm.barn_claim_instruction, 3)
        got = balance(farm.token_ata(alice.pubkey(), stock3)) - before_alice
        assert 0 < got <= full_bal // 2
        assert balance(barn, p3 + 24) > before_claimed
        print('PASS Tag 14 Barn pro-rata claim cap')

        # Farm 24h warmup: deposits during warmup accrue 0 LRWA until clock reaches farm.last.
        farm_raw = bytearray(vm.get_account(keys['farm']).data)
        now_w = vm.get_clock().unix_timestamp
        warmup_end = now_w + 86_400
        farm_raw[9:17] = pack('<Q', warmup_end)
        put(keys['farm'], bytes(farm_raw), router)
        stock4 = stocks[4][1]
        token(farm.token_ata(user, stock4), user, stock4, 2_000_000, TOKEN_2022)
        send(farm.deposit_instruction(*args, 4, 2_000_000))
        prev_lrwa = balance(farm.token_ata(user, mint, TOKEN))
        send(farm.withdraw_instruction(*args, 4))
        assert balance(farm.token_ata(user, mint, TOKEN)) == prev_lrwa
        token(farm.token_ata(user, stock4), user, stock4, 2_000_000, TOKEN_2022)
        send(farm.deposit_instruction(*args, 4, 2_000_000))
        c = vm.get_clock(); c.unix_timestamp = warmup_end + 3600; vm.set_clock(c)
        prev_lrwa = balance(farm.token_ata(user, mint, TOKEN))
        send(farm.withdraw_instruction(*args, 4))
        assert balance(farm.token_ata(user, mint, TOKEN)) > prev_lrwa
        print('PASS Farm 24h delayed emission warmup')
    # Drive a zero-rate Tag 2 all the way through the actual keeper, parser and
    # ledger. A placeholder executable marks the venue. This case never calls it.
    from keeper import damm
    from keeper.test_damm import POSITION_TAG, INITIAL_L, pool_data, wide, tick, feed, history
    from keeper.protocol import CP
    k = damm.addresses(router, observer, mint, user, Pubkey.new_unique(), Pubkey.new_unique())
    vm.add_program_from_file(CP, str(ROOT / '.devnet/deploy/observer.so'))
    now = vm.get_clock().unix_timestamp + 180
    clock = vm.get_clock()
    clock.unix_timestamp = now
    vm.set_clock(clock)
    put(k['tick'], tick(last=now-120), router)
    put(k['price'], feed((now-60, 920_000, UNIT, UNIT, UNIT)), observer)
    put(k['observations'], history(now-60,920_000), observer)
    put(k['pool'], pool_data(k, activation=now-90_000), CP)
    token(k['rx'], k['pool_authority'], mint, 100_000*UNIT)
    rent = vm.minimum_balance_for_rent_exemption(165)
    vm.set_account(k['ry'], Account(rent+10**10, bytes(WSOL) + bytes(k['pool_authority']) +
                   pack('<Q36xBIQ44x',10**10,1,1,rent),TOKEN))
    put(k['workPosition'], POSITION_TAG + bytes(k['pool']) + bytes(k['position']) +
        bytes(80) + wide(INITIAL_L//2) + bytes(240), CP)
    token(k['workNFTAccount'],k['lp'],k['position'],1,TOKEN_2022)
    ix = damm.reprice_instruction(k, {v:vm.get_account(v) for v in k.values()}, now)
    assert len(ix.accounts) == 22
    send(ix)
    assert balance(k['tick'],1) == now and balance(k['farm'],9) == now
    assert balance(k['liquidity_vault']) == 150_000*UNIT
    print('PASS Tag 2 zero-rate tick with keeper accounts')

def check_release_inputs():
    fee = Pubkey.from_string((ROOT / 'config/fee-wallet.txt').read_text().strip())
    local_paths = (str(ROOT).encode(), str(Path.home()).encode() + b'/')
    for role in ('market', 'observer'):
        for suffix in ('', '_localnet'):
            elf = (ROOT / '.devnet/deploy' / f'{role}{suffix}.so').read_bytes()
            assert not any(path in elf for path in local_paths), 'workstation path in binary'
            if role == 'market':
                assert bytes(fee) in elf and b'liquidity_vault' in elf, 'router bindings mismatch'


def run_donation_surplus_burn():
    config = json.loads((ROOT / 'config/devnet.json').read_text())
    router, observer, mint, fee = [Pubkey.from_string(config[k]) for k in ('market','observer','x','fee_wallet')]
    vm = LiteSVM().with_transaction_history(0)
    vm.add_program_from_file(router, str(ROOT / '.devnet/deploy/market.so'))
    payer = Keypair()
    user = payer.pubkey()
    vm.airdrop(user, 10**10)
    keys = damm_addresses(router, observer, mint, user)
    source = farm.token_ata(keys['mint'], mint, TOKEN)
    def put(k, raw, program=TOKEN):
        vm.set_account(k, Account(vm.minimum_balance_for_rent_exemption(len(raw)), raw, program))
    def balance(k, offset=64):
        return unpack_from('<Q', vm.get_account(k).data, offset)[0]
    clock = vm.get_clock()
    clock.unix_timestamp = 1_800_000_000
    vm.set_clock(clock)
    put(WSOL, pack('<44xBB36x', 9, 1))
    put(mint, pack('<I32sQBB36x', 1, bytes(keys['mint']), 1_000_000*UNIT, 6, 1))
    put(source, bytes(mint) + bytes(keys['mint']) + pack('<Q36xB56x', 400_000*UNIT + 77, 1))
    tx = Transaction.new_signed_with_payer(setup_instructions(keys, 6), user, [payer], vm.latest_blockhash())
    res = vm.send_transaction(tx)
    assert not isinstance(res, FailedTransactionMetadata), (res.err(), res.meta().logs()[-10:])
    assert vm.get_account(mint).data[:4] == bytes(4)
    assert balance(mint, 36) == 1_000_000*UNIT - 77
    assert balance(source) == 0
    assert balance(pda(router, b'farm_vault')) == 250_000*UNIT
    assert balance(keys['liquidity_vault']) == 150_000*UNIT
    print('PASS Tag 6 donation surplus burn leaves issuer_x=0 and supply=1,000,000 - 77')


if __name__ == '__main__':
    check_release_inputs()
    run(False, short=True)
    run_donation_surplus_burn()
    run(False)
    run(True)
    print('PASS Tag 6, mint seal, reserves, Tag 10–15 in LiteSVM')
