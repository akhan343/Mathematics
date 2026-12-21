"""Compare archived or fresh exact computations with Section 19.
This consistency check does not redo elimination or establish boundary lower bounds.
"""
from pathlib import Path
import re
import sys


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def read_tables(lines):
    tables = {}
    label = None
    for line in lines:
        if re.fullmatch(r"(mirror|symmetric) (homogenized|boundary)", line):
            require(line not in tables, "duplicate table")
            label = line
            tables[label] = {}
        m = re.match(r"degree (\d+) dimension (\d+) CPU seconds ", line)
        if m:
            degree, size = map(int, m.groups())
            require(label and degree not in tables[label], "unexpected degree")
            tables[label][degree] = size
    require(len(tables) == 4, "table count")
    return tables


def verify(path):
    tables = read_tables(path.read_text().splitlines())
    tex = Path("symplectic.tex").read_text()
    for sector, count, lo, filename in [
        ("mirror", 2544, 8, "mirror-route"),
        ("symmetric", 2784, 7, "joint-affine"),
    ]:
        for part, letter in [("homogenized", "R"), ("boundary", "T")]:
            label = sector + " " + part
            tag = "H_{" + letter + ",\\rm " + sector[:3] + "}&"
            line, = [line.strip() for line in tex.splitlines() if line.strip().startswith(tag)]
            values = list(map(int, line.rstrip("\\").split("&")[1:]))
            require(len(values) == 9, tag)
            require(dict(enumerate(values, 2)) == tables[label], label)
        ms = re.findall(r"^d ([6-9]) dim (\d+) z (\d+) time ",
                        Path("logs", filename+".txt").read_text(), re.MULTILINE)
        last = [tuple(map(int, row)) for row in ms[-4:]]
        profile = {6: count-9, 7: count-1, 8: count, 9: count}
        require([(d, n) for d, n, _ in last] == list(profile.items()), "filtered dimensions")
        for d, _, z in last[1:]:
            require(z == profile[d-1], "singleton columns")
        for d in range(lo, 11):
            delta = tables[sector+" homogenized"][d] - tables[sector+" boundary"][d]
            require(profile[d-1] == delta, "difference of table entries")
        print(sector, "18 entries match, singleton counts and indices", lo, "to 10 agree")
    print("Consistency only. Attainment of the boundary bounds in characteristic zero is open.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if sys.argv[1:] else Path("logs/hilbert-boundary.txt"))
