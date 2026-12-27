//! Permissionless observations of a single compile-time market.
#![allow(unexpected_cfgs)]
#[cfg(any(
    all(feature = "mainnet", feature = "devnet"),
    all(feature = "mainnet", feature = "local-fixture"),
    all(feature = "devnet", feature = "local-fixture"),
))]
compile_error!("mainnet, devnet, and local-fixture bindings are mutually exclusive.");
#[cfg(all(
    target_os = "solana",
    not(any(feature = "local-fixture", feature = "mainnet", feature = "devnet"))
))]
compile_error!("Missing reviewed bindings. No production entrypoint.");
#[cfg(any(feature = "local-fixture", feature = "mainnet", feature = "devnet"))]
mod instruction;
#[cfg(any(feature = "local-fixture", feature = "mainnet", feature = "devnet"))]
use instruction::process;
#[cfg(any(feature = "local-fixture", feature = "mainnet", feature = "devnet"))]
solana_program_entrypoint::entrypoint!(process);
#[cfg(any(test, feature = "local-fixture", feature = "mainnet", feature = "devnet"))]
mod filter;
#[cfg(test)]
#[cfg_attr(feature = "damm-v2", path = "damm_tests.rs")]
mod tests;
#[cfg(all(
    feature = "damm-v2",
    any(test, feature = "local-fixture", feature = "mainnet", feature = "devnet")
))]
mod venue_fees;
