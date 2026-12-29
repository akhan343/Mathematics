#!/usr/bin/env python3
"""Check arithmetic of the saved routes without importing the generator."""
from collections import Counter
import csv
from functools import cache
from math import isqrt
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
N = 8192


def require(p, explanation):
    if not p:
        raise ValueError(explanation)


def read(name):
    with (HERE / name).open(newline="") as stream:
        return list(csv.DictReader(stream))


@cache
def prime_base(n):
    if n < 2:
        return 0
    for p in range(2, isqrt(n)+1):
        if n % p == 0:
            while n % p == 0:
                n //= p
            return p if n == 1 else 0
    return n


def pp(n, mod=2, rem=1):
    return n % mod == rem and prime_base(n) != 0


def power(n, q):
    if q < 2 or n < q:
        return False
    while n % q == 0:
        n //= q
    return n == 1


def parse(tag):
    m = re.fullmatch(r"([A-Za-z]+)(?:\(([0-9]+(?:,[0-9]+)*)\))?", tag)
    require(m, tag)
    return m[1], tuple(map(int, m[2].split(","))) if m[2] else ()


def amicable(h):
    if h in (2, 52, 76, 100, 124) or pp(h-1, 4, 3):
        return True
    v = h // (h & -h)
    a = v//2
    return a > 0 and h == v << (8*a.bit_count()-4*(a % 2))


def design(h, tag, is_skew, skew, sym):
    op, x = parse(tag)
    match op, x:
        case "survey", ():
            return h <= 400 if is_skew else h in (66, 86, 118, 154, 186, 406)
        case "Paley", (q,):
            return h == q+1 and pp(q)
        case "Koval", (833,):
            return h == 834
        case "Verma", (v, t):
            return h == v << t and v % 2 and amicable(h)
        case "Kumar", (q,):
            return is_skew and h == 3*(q+1) and pp(q, 4, 3)
        case "Szekeres", (q,):
            return is_skew and h == 2*(q+1) and prime_base(q) % 8 == 5
        case "WallisWhiteman", (q, r):
            return is_skew and pp(q, 16, 9) and power(r, q) and h == 4*(r+1)
        case "Mathon", (q,):
            return not is_skew and h == q*q*(q+2)+1 and pp(q, 4, 3) and pp(q+2)
        case "SeberryWhiteman", (v,):
            return not is_skew and h == v+1 and any(v == 5*9**k for k in (1, 3))
        case "Kline", (q, b):
            return is_skew and pp(q, 8, 5) and (b == 2 or pp(b-1, 4, 3)) and h == (q+1)*b
        case "Spence", (q,):
            v = q*q+q+1
            return (is_skew and prime_base(q) and h == 4*v and
                    ((prime_base(v) == v and v % 8 in (3, 5, 7)) or pp(2*v+1)))
        case "Wallis", (j, b):
            return is_skew and j in skew and amicable(b) and h == j*b
        case "Turyn", (j, k):
            return (j in (skew | sym) and k >= 2 and h == (j-1)**k+1 and
                    is_skew == (j in skew and k % 2 == 1))
        case "amicable", ():
            return is_skew and amicable(h)
    return False


def designs():
    skew, sym = set(), set()
    last = 0
    for row in read("designs.csv"):
        h = int(row["h"])
        require(last < h <= 2*N and h % 2 == 0, h)
        last = h
        require(row["amicable_factor"] == str(int(amicable(h))), h)
        for kind, table in (("skew_hadamard", skew), ("symmetric_conference", sym)):
            if tag := row[kind]:
                require((h % 4 == 0) == (table is skew), h)
                require(design(h, tag, table is skew, skew, sym), row)
                table.add(h)
    return skew, sym


def route(d, tag, col, rows, skew, sym):
    op, x = parse(tag)
    if col == "lean_rule" and op not in {"paley", "odd", "double", "product", "endpoint"}:
        return False
    if col.startswith("prior") and op in {"product", "productSkew", "endpoint", "grid"}:
        return False
    if col in ("explicit", "prior_explicit") and op in {"IJM", "Colbrook", "grid"}:
        return False
    if op in {"tensor", "double", "power", "endpoint"}:
        if not (2 <= x[0] < d and rows[x[0]][col]):
            return False
    match op, x:
        case "paley", (q,):
            return q == 2*d-1 and pp(q)
        case "odd", (q,):
            return q == d and pp(q)
        case "eighthRoots", ():
            return d == 4
        case "symmetric", (h,):
            return h in sym and h == 2*d
        case "graph", (v,):
            return v+1 in sym and v == d
        case "skew", (h,):
            return h in skew and h == 2*d
        case "skewCore", (h,):
            return h in skew and h == d+1
        case "skewTriple", (h,):
            return h in skew and d == 3*(h-1)
        case ("twin" | "twinTriple"), (q,):
            return pp(q) and pp(q+2) and d == q*(q+2)*(1 if op == "twin" else 3)
        case "double", (e,):
            return d == 2*e
        case "tensor", (e, b):
            return d == e*b and (pp(b-1) or amicable(b))
        case "power", (e, k):
            return k >= 2 and 2*d-1 == (2*e-1)**k
        case "product", (m, q):
            return d == m*q and q > 2*m >= 4 and pp(2*m-1) and pp(q, 4, 3)
        case "productSkew", (m, h):
            return d == m*(h-1) and h-1 > 2*m >= 4 and pp(2*m-1) and h in skew
        case "endpoint", (e, m):
            return e == m+1 and m >= 2 and pp(2*m-1) and d == m*(2*m+1)
        case "IJM", ():
            return d <= 165
        case "Colbrook", ():
            return d in (166, 209, 256, 1505)
        case "grid", ():
            return bool(rows[d]["grid_file"])
    return False


def audit():
    skew, sym = designs()
    records = read("dimensions.csv")
    require([int(r["d"]) for r in records] == list(range(2, N+1)), "row order")
    rows = {int(r["d"]): r for r in records}
    lean = set()
    archive = Counter()
    for d, r in rows.items():
        steps = r["eligible_steps"].split("|") if r["eligible_steps"] else []
        for step in steps:
            require(route(d, step, "proof", rows, skew, sym), (d, step))
        for col in ("prior_explicit", "prior_proof", "lean_rule", "explicit", "proof"):
            tag = r[col]
            if tag:
                require(tag in steps and route(d, tag, col, rows, skew, sym), (d, col, tag))
            else:
                require(not any(route(d, t, col, rows, skew, sym) for t in steps), (d, col))
        products = []
        ends = []
        for m in range(2, isqrt(d)+1):
            q, rem = divmod(d, m)
            if rem or q <= 2*m or not pp(2*m-1):
                continue
            if pp(q, 4, 3):
                products.append(f"product({m},{q})")
            if q == 2*m+1 and m+1 in lean:
                ends.append(f"endpoint({m+1},{m})")
        require("|".join(products) == r["product_routes"], d)
        require("|".join(ends) == r["endpoint_routes"], d)
        if pp(d) or pp(2*d-1) or (d % 2 == 0 and d//2 in lean) or products or ends:
            lean.add(d)
        require((d in lean) == bool(r["lean_rule"]), d)
        case = r["archive_case"]
        if d <= 4096:
            require(case in {"grid", "eighthRoots", "double", "paley", "odd"}, d)
            require(case == "grid" or any(t.startswith(case) for t in steps), d)
        require((case == "grid") == bool(r["grid_file"]), d)
        archive[case] += 1
    require(archive == Counter({"grid": 2612, "eighthRoots": 1, "double": 1023,
                                "paley": 241, "odd": 220, "": 4094}), archive)
    print(f"Checked {len(rows)} rows, including {len(lean)} selected by Lean rules.")
    print(f"Design inputs included {len(skew)} skew and {len(sym)} symmetric orders.")


if __name__ == "__main__":
    audit()
