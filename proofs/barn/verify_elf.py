"""Verify that FeeCode.code matches Barn::split_and_credit_fee in compiled sBPF ELFs."""
import argparse
import hashlib
from pathlib import Path
import re
import struct

ROOT = Path(__file__).resolve().parents[2]
FEECODE = Path(__file__).resolve().parent / "FeeCode.lean"
DEFAULT_ELFS = [
    ROOT / ".devnet" / "deploy" / "market.so",
    ROOT / ".devnet" / "deploy" / "market_localnet.so",
]


def load_words(source: Path = FEECODE) -> list[int]:
    text = source.read_text(encoding="utf-8")
    m = re.search(r"def code : List Nat := \[(.*?)\]", text, re.S)
    if not m:
        raise ValueError(f"Could not find `def code : List Nat` in {source}")
    words = [int(tok, 16) for tok in re.findall(r"0x[0-9a-fA-F]+", m.group(1))]
    if len(words) != 77:
        raise ValueError(f"Expected 77 sBPF instruction words in {source}, got {len(words)}")
    return words


def verify_elf(elf_path: Path, raw: bytes) -> dict:
    data = elf_path.read_bytes()
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        raise ValueError(f"{elf_path}: expected ELF64 little-endian binary")
    e_phoff = struct.unpack_from("<Q", data, 32)[0]
    e_phentsize, e_phnum = struct.unpack_from("<HH", data, 54)
    matches = []
    for i in range(e_phnum):
        p_type, p_flags, p_offset, p_vaddr, _p_paddr, p_filesz, _p_memsz, _p_align = (
            struct.unpack_from("<IIQQQQQQ", data, e_phoff + i * e_phentsize)
        )
        if p_type != 1 or not (p_flags & 1):
            continue
        seg = data[p_offset:p_offset + p_filesz]
        start = 0
        while True:
            pos = seg.find(raw, start)
            if pos < 0:
                break
            if pos % 8 != 0:
                raise ValueError(f"{elf_path}: unaligned match at {hex(p_vaddr + pos)}")
            target_idx = pos // 8
            calls = []
            for idx in range(len(seg) // 8):
                op, regs, off, imm = struct.unpack_from("<BBhi", seg, idx * 8)
                if op == 0x85 and regs == 0x10 and off == 0 and idx + 1 + imm == target_idx:
                    calls.append(hex(p_vaddr + idx * 8))
            matches.append((hex(p_vaddr + pos), calls))
            start = pos + 8
    if len(matches) != 1:
        raise ValueError(f"{elf_path}: expected exactly 1 match for FeeCode.code, found {len(matches)}")
    entry, calls = matches[0]
    if not calls:
        raise ValueError(f"{elf_path}: matched {entry}, but found no internal sBPF call targeting it")
    return {
        "elf": str(elf_path),
        "sha256": hashlib.sha256(data).hexdigest(),
        "entry": entry,
        "calls": calls,
        "words": len(raw) // 8,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elfs", nargs="*", type=Path, default=DEFAULT_ELFS)
    args = parser.parse_args()
    words = load_words()
    raw = b"".join(struct.pack("<Q", w) for w in words)
    for elf in args.elfs:
        info = verify_elf(elf.resolve(strict=True), raw)
        print(
            f"PASS {elf}: sha256={info['sha256']} words={info['words']} "
            f"entry={info['entry']} calls={','.join(info['calls'])}"
        )


if __name__ == "__main__":
    main()
