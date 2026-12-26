"""Reconstruct the grade word and ten-bit support masks of SymGradeTable.

Uses the column order and the sign labels already present in Lean.
Run with --write to refresh the generated constants in SymGradeTable.lean.
The Lean checker independently verifies all generated constants it uses.
"""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / "lean" / "SP03"


def constants():
    labels = (ROOT / "SymGrade.lean").read_text()
    data = (ROOT / "SymBoundaryData.lean").read_text()
    tags = [int(x) for x in re.search(r"def tagN .*?#\[(.*?)\]", labels, re.S)[1].split(",")]
    cols = [int(x) for x in re.search(r"def cols .*?#\[(.*?)\]", data, re.S)[1].split(",")]
    if len(tags) != 32 or max(tags) >= 32 or len(cols) != 528:
        raise ValueError("unexpected column or sign table")
    grade = [tags[w//32] ^ tags[w % 32] for w in cols]
    word = sum(g << (5*j) for j, g in enumerate(grade))
    masks = [sum(1023 << (10*k) for k, g in enumerate(grade[128:]) if g == t)
             for t in range(32)]
    lines = ",\n  ".join(map(hex, masks))
    return f"def packed : ℕ := {hex(word)}\n\ndef masks : Array ℕ := #[\n  {lines}]\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    path = ROOT / "SymGradeTable.lean"
    left, content = path.read_text().split("-- Begin generated constants\n")
    _, right = content.split("-- End generated constants\n")
    expected = (left + "-- Begin generated constants\n" + constants()
                + "-- End generated constants\n" + right)
    if args.write:
        path.write_text(expected)
    if path.read_text() != expected:
        raise SystemExit("inconsistent grade data")
    print("Checked 528 column grades and the masks of the 400 retained columns.")
