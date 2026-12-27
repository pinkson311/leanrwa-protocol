"""Compare six observable checkpoints after building both sBPF test variants."""
import argparse
import difflib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
MODEL = ROOT / "proofs" / "barn"
STEPS = ["day120", "day123", "day130", "day137", "exit", "repeat"]


def run(*args, **kwargs):
    result = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            timeout=240, **kwargs)
    if result.returncode:
        raise SystemExit(result.stdout or f"{args[0]} failed with exit code {result.returncode}")
    return result.stdout.splitlines()


def trace(lines):
    rows = [line for line in lines if line.startswith("BARN_TRACE ")]
    if [line.split()[1:2] for line in rows] != [["step=" + step] for step in STEPS]:
        raise ValueError("Missing, duplicate or out-of-order Barn checkpoints")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    args = parser.parse_args()
    compiler = args.lean.resolve(strict=True)
    with tempfile.TemporaryDirectory() as path:
        env = {**os.environ, "LEAN_PATH": path}
        run(compiler, "-DwarningAsError=true", "-o", Path(path) / "Bounty.olean",
            MODEL / "Bounty.lean", env=env)
        model = trace(run(compiler, "-DwarningAsError=true", "--run",
                          MODEL / "Trace.lean", env=env))
    rust = trace(run("cargo", "test", "--locked", "--manifest-path", "programs/farm/Cargo.toml",
                     "--features", "local-fixture,integrated", "--test", "barn_trace",
                     "--", "--nocapture"))
    vm = trace(run(sys.executable, "-B", "programs/treasury/tests/fixed_vm.py"))
    for name, actual in (("Rust", rust), ("LiteSVM", vm)):
        if actual != model:
            raise SystemExit("\n".join(difflib.unified_diff(model, actual, "Lean", name, lineterm="")))
    print(*model, sep="\n")
    print("PASS Lean, Rust and LiteSVM agree at all six Barn checkpoints")


if __name__ == "__main__":
    main()
