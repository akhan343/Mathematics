"""Independent integer audit of the short incidence lists in dualstress-saddle.tex.

Enumerate all labelled systems before testing the manuscript table.
The constraints used here are three switches per label and at most
two two-element masks at any label. No other pruning is needed.
"""
from itertools import combinations, permutations, product
from pathlib import Path
import re


def mask(digits):
    return sum(1 << int(i) for i in digits)


def indices(x):
    return [i for i in range(6) if x >> i & 1]


V = 63
T = 7
CUTS = [x for x in range(1, 64) if (x ^ T).bit_count() == 3]
SINGLES = [x for x in CUTS if x.bit_count() == 2]
TRANSPORT = []
for a, b in product(permutations(range(3)), permutations(range(3, 6))):
    for order in (a + b, b + a):
        TRANSPORT.append([mask(order[i] for i in indices(x)) for x in range(64)])


def canonical(system):
    return min(tuple(sorted(f[x] for x in system)) for f in TRANSPORT)


def enumerate_systems(number):
    result = {}
    for system in combinations(CUTS, number):
        if any(sum((x >> i) & 1 for x in system) != 3 for i in range(6)):
            continue
        if any(sum((x >> i) & 1 for x in system if x in SINGLES) > 2
               for i in range(6)):
            continue
        key = canonical(system)
        result[key] = result.get(key, 0) + 1
    print(number + 1, "contacts", sum(result.values()), "labelled", len(result), "orbits")
    return result


def rank(system, keep):
    # Fraction-free row reduction.
    rows = [[x >> i & 1 for i in indices(keep)] for x in system]
    r = 0
    for j in range(keep.bit_count()):
        pivot = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        for i in range(r + 1, len(rows)):
            rows[i] = [a * rows[r][j] - b * rows[i][j] for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def check(system, parts=None):
    if parts is not None:
        assert sum(parts) == V and sum(p.bit_count() for p in parts) == 6
        assert rank(system, V) == 6 - len(parts)
        for p in parts:
            for x in system:
                assert (x & p & T).bit_count() == (x & p & (V ^ T)).bit_count()
    reasons = []
    for J in range(1, 64):
        if any(x & J != x for x in system if x in SINGLES):
            continue
        # Check connectivity independently by every two-part cut.
        assert all(x & J for x in system)
        assert all(any(x & a and x & (J ^ a) for x in system)
                   for a in range(1, J) if a & J == a)
        r = rank(system, J)
        if r != J.bit_count() - 1 or any(rank(system, J ^ (1 << i)) != r for i in indices(J)):
            continue
        if J != V:
            assert (V ^ J) in SINGLES and (V ^ J) not in system
            assert any(x.bit_count() == 4 and x | J == V for x in system)
            reasons.append(("isolated pair", J))
        elif any(x & y == y and (x ^ y) in SINGLES and (x ^ y) not in system
                 for x, y in permutations(system, 2)):
            reasons.append(("missing difference", J))
        else:
            assert V in system
            reasons.append(("full mask", J))
    return reasons


def main():
    seven = enumerate_systems(6)
    eight = enumerate_systems(7)
    assert len(seven) == 8 and len(eight) == 4
    src = (Path(__file__).resolve().parents[1] / "dualstress-saddle.tex").read_text()
    lines = re.findall(r"^([1-8])&([0-9,]+)&([0-9,]+)&([01])&([0-9,]+)", src, re.M)
    assert len(lines) == 8
    for num, singles, doubles, full, groups in lines:
        masks = [mask(d) for d in (singles + "," + doubles).split(",")]
        if int(full):
            masks.append(V)
        size = seven.pop(canonical(masks))
        reasons = check(masks, [mask(d) for d in groups.split(",")])
        print("table row", num, "orbit", size, "tests beyond column rank", reasons)
        assert [J for _, J in reasons] == ({2: [mask("1234")], 3: [V], 5: [V], 8: [V]}
                                         .get(int(num), []))
    assert not seven
    for system, size in eight.items():
        reasons = check(system)
        print("eight orbit", size, "tests beyond column rank", reasons)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    main()
