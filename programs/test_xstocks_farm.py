"""Unit tests for Fixed-Supply 8-pool Multi-xStocks Farm, Zap, and Real Yield Barn builders."""

import unittest
from struct import unpack

from solders.pubkey import Pubkey

from keeper.protocol import ATA, SYSTEM, TOKEN, TOKEN_2022
from programs.xstocks_farm import (
    XSTOCK_POOLS,
    ZAP_PRESETS,
    barn_claim_instruction,
    barn_stake_instruction,
    barn_unstake_instruction,
    deposit_delta_instruction,
    deposit_instruction,
    farm_addresses,
    init_vault_instructions,
    resolve_pool,
    split_sol_basket,
    withdraw_instruction,
)


def pub(byte: int) -> Pubkey:
    return Pubkey.from_bytes(bytes([byte]) * 32)


class XStocksFarmTests(unittest.TestCase):
    def setUp(self):
        self.router = pub(11)
        self.reward_mint = pub(22)
        self.fee_wallet = pub(33)
        self.wallet = pub(44)

    def test_pool_resolution_and_eight_mainnet_mints(self):
        self.assertEqual(len(XSTOCK_POOLS), 8)
        self.assertEqual(resolve_pool("spyx")[0], 0)
        self.assertEqual(resolve_pool("QQQx")[0], 1)
        self.assertEqual(resolve_pool("NVDAx")[0], 2)
        self.assertEqual(resolve_pool("3")[1], "TSLAx")
        self.assertEqual(resolve_pool("googlx")[0], 4)
        self.assertEqual(resolve_pool("gldx")[0], 5)
        self.assertEqual(resolve_pool("coinx")[0], 6)
        self.assertEqual(resolve_pool("metax")[0], 7)
        with self.assertRaises(ValueError):
            resolve_pool(8)
        with self.assertRaises(ValueError):
            resolve_pool("CRCLx")

    def test_init_vault_instructions_cover_farm_barn_and_fee_atas(self):
        ixs = init_vault_instructions(self.router, self.fee_wallet, self.wallet)
        self.assertEqual(len(ixs), 24)
        for ix in ixs:
            self.assertEqual(ix.program_id, ATA)
            self.assertEqual(ix.data, bytes([1]))
            self.assertEqual(ix.accounts[5].pubkey, TOKEN_2022)
        subset = init_vault_instructions(
            self.router, self.fee_wallet, self.wallet, pools=("SPYx", "NVDAx", "TSLAx")
        )
        self.assertEqual(len(subset), 9)

    def test_fixed_deposit_fee(self):
        args = (self.router, self.reward_mint, self.fee_wallet, self.wallet, "SPYx")
        for builder in (deposit_instruction, deposit_delta_instruction):
            for bps in (0, 250, 499, 501):
                with self.assertRaises(ValueError):
                    builder(*args, 100_000_000, fee_bps=bps)
        with self.assertRaises(ValueError):
            deposit_instruction(*args, 19)

    def test_deposit_and_zap_delta_wire_layouts(self):
        gross = 150_000_000  # 1.50000000 NVDAx (8 decimals)
        ix = deposit_instruction(
            self.router, self.reward_mint, self.fee_wallet, self.wallet, "NVDAx", gross, 500
        )
        self.assertEqual(ix.program_id, self.router)
        self.assertEqual(len(ix.data), 12)
        self.assertEqual(unpack("<BBQH", ix.data), (10, 2, gross, 500))
        self.assertEqual(len(ix.accounts), 11)
        self.assertEqual(ix.accounts[7].pubkey, TOKEN_2022)
        self.assertEqual(ix.accounts[8].pubkey, SYSTEM)

        # Tag 12: atomic zap deposit delta (20 bytes, 11 accounts with Barn).
        zap_ix = deposit_delta_instruction(
            self.router, self.reward_mint, self.fee_wallet, self.wallet, "GLDx", 99_500_000, 12_345, 500
        )
        self.assertEqual(len(zap_ix.data), 20)
        self.assertEqual(unpack("<BBQQH", zap_ix.data), (12, 5, 99_500_000, 12_345, 500))
        self.assertEqual(len(zap_ix.accounts), 11)
        addrs = farm_addresses(self.router, self.reward_mint, self.fee_wallet, 5, self.wallet)
        self.assertEqual(zap_ix.accounts[2].pubkey, addrs["stake"])
        self.assertEqual(zap_ix.accounts[5].pubkey, addrs["farm_vault"])
        self.assertEqual(zap_ix.accounts[6].pubkey, addrs["fee_ata"])
        self.assertEqual(zap_ix.accounts[9].pubkey, addrs["barn"])
        self.assertEqual(zap_ix.accounts[10].pubkey, addrs["barn_xstock_vault"])

    def test_withdraw_and_barn_instruction_wire_layouts(self):
        ix = withdraw_instruction(
            self.router, self.reward_mint, self.fee_wallet, self.wallet, "TSLAx"
        )
        addrs = farm_addresses(self.router, self.reward_mint, self.fee_wallet, 3, self.wallet)
        self.assertEqual(ix.program_id, self.router)
        self.assertEqual(ix.data, bytes([11, 3]))
        self.assertEqual(len(ix.accounts), 11)
        self.assertEqual(ix.accounts[6].pubkey, TOKEN_2022)
        self.assertEqual(ix.accounts[9].pubkey, addrs["farm_lrwa_vault"])
        self.assertTrue(ix.accounts[9].is_writable)
        self.assertEqual(ix.accounts[10].pubkey, TOKEN)

        stake_ix = barn_stake_instruction(
            self.router, self.reward_mint, self.fee_wallet, self.wallet, 50_000_000_000
        )
        self.assertEqual(unpack("<BQ", stake_ix.data), (13, 50_000_000_000))
        self.assertEqual(len(stake_ix.accounts), 8)
        self.assertEqual(stake_ix.accounts[1].pubkey, addrs["barn"])
        self.assertEqual(stake_ix.accounts[5].pubkey, addrs["barn_lrwa_vault"])

        claim_ix = barn_claim_instruction(
            self.router, self.reward_mint, self.fee_wallet, self.wallet, "TSLAx"
        )
        self.assertEqual(claim_ix.data, bytes([14, 3]))
        self.assertEqual(len(claim_ix.accounts), 7)
        self.assertEqual(claim_ix.accounts[4].pubkey, addrs["barn_xstock_vault"])

        unstake_ix = barn_unstake_instruction(
            self.router, self.reward_mint, self.fee_wallet, self.wallet, 10_000_000_000
        )
        self.assertEqual(unpack("<BQ", unstake_ix.data), (15, 10_000_000_000))
        self.assertEqual(len(unstake_ix.accounts), 7)

    def test_sol_basket_splitting_for_jito_bundles(self):
        for name, symbols in ZAP_PRESETS.items():
            legs = split_sol_basket(1_000_000_003, symbols)
            self.assertEqual(len(legs), len(symbols), name)
            self.assertEqual(sum(lamports for _, _, _, lamports in legs), 1_000_000_003)
        with self.assertRaises(ValueError):
            split_sol_basket(1_000_000_000, ("SPYx", "SPYx"))


if __name__ == "__main__":
    unittest.main()
