#!/usr/bin/env python3
"""Generate a bounded FR-09 index. No external Python packages or network calls.

Use computation/replay.py for the full certificate verification. This script
validates the inventory and reported bounds, then computes arithmetic closure.
"""
from __future__ import annotations
import argparse
import csv
from fractions import Fraction
import hashlib
import io
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "computation" / "data"
LIMIT = 8192
DIMS = range(2, LIMIT + 1)
MAX_ORDER = 2 * LIMIT
CLOSED = {
    2: "FR09.Cert.CheckTwo.grid_two",
    3: "FR09.Cert.CheckThree.grid_three",
    105: "FR09.etf105",
    133: "FR09.etf133",
    413: "FR09.etf413",
}


def require(p, msg):
    if not p:
        raise ValueError(msg)


def odd_prime_powers():
    """Record the base prime of each odd prime power via Eratosthenes."""
    small = [True] * (MAX_ORDER + 1)
    base = {}
    for p in range(2, MAX_ORDER + 1):
        if not small[p]:
            continue
        for j in range(p*p, MAX_ORDER + 1, p):
            small[j] = False
        if p != 2:
            q = p
            while q <= MAX_ORDER:
                base[q] = p
                q *= p
    return base


def certificates(pp):
    grids = {}
    for line in (DATA / "inventory.log").read_text().splitlines():
        if line.startswith("Classical additions"):
            break
        group, total, sha = line.split()
        path = DATA / (group + ".txt")
        raw = path.read_bytes()
        require(hashlib.sha256(raw).hexdigest() == sha, path)
        lines = raw.splitlines()
        with path.with_suffix(".csv").open(newline="") as f:
            records = list(csv.reader(f))
        require(records.pop(0) == ["d", "residual_units_2m36", "gram_error_units_2m32"], group)
        require(len(records) == len(lines) == int(total), group)
        for i, (line, record) in enumerate(zip(lines, records, strict=True), 1):
            d, r, e = map(int, record)
            n = d-1
            m = n + n//2
            anchors = list(map(int, line.split()))
            require(d in DIMS and d not in grids and anchors[0] == d, (group, i))
            require(len(anchors) == m+1 and all(abs(z//2) <= 2**22 for z in anchors[1:]), d)
            require(0 <= 1024*r <= 2**36 and 0 <= 32*e < d*2**32, d)
            require(4096*n*m <= d*2**32, d)
            grids[d] = (path.name, i, r, e)
    expected = {2, 3, 4096, 8189, 8192} | set(range(5, 2049))
    expected.update(d for d in range(2049, 4096, 2) if d not in pp and 2*d-1 not in pp)
    require(set(grids) == expected and len(grids) == 2612, "unexpected grid inventory")
    prior = set()
    for row in json.loads((DATA / "colbrook.json").read_text()):
        d = row["d"]
        a, b, K, r = (Fraction(row[k]) for k in ("a", "b", "K", "radius"))
        require(min(a, b) >= 0 and min(r, K) > 0, d)
        require(a+b*r+16*d*K*r*r == Fraction(row["selfmap"]) < r, d)
        require(b+32*d*K*r == Fraction(row["lipschitz"]) < 1, d)
        require(d not in prior, d)
        prior.add(d)
    require(prior == {166, 209, 256, 1505}, "unexpected Colbrook replay")
    return grids, prior


def designs(pp):
    """Return selected skew Hadamard and symmetric conference orders and multipliers."""
    skew = {}
    sym = {}
    amic = {2, 52, 76, 100, 124}
    for q in sorted(pp):
        if q % 4 == 3:
            skew[q+1] = f"Paley({q})"
            amic.add(q+1)
        else:
            sym[q+1] = f"Paley({q})"
    for a in range(1, MAX_ORDER//2+1):
        odd = 2*a+1
        t = 8*a.bit_count()-4*(a % 2)
        if (odd << t) <= MAX_ORDER:
            amic.add(odd << t)
            skew.setdefault(odd << t, f"Verma({odd},{t})")
    for h in range(4, 401, 4):
        skew.setdefault(h, "survey")
    for h in (66, 86, 118, 154, 186, 406):
        sym[h] = "survey"
    sym[834] = "Koval(833)"
    for q in sorted(pp):
        if q % 4 == 3:
            if 3*(q+1) <= MAX_ORDER:
                skew.setdefault(3*(q+1), f"Kumar({q})")
            if q+2 in pp and q*q*(q+2)+1 <= MAX_ORDER:
                sym.setdefault(q*q*(q+2)+1, f"Mathon({q})")
        if pp[q] % 8 == 5 and 2*(q+1) <= MAX_ORDER:
            skew.setdefault(2*(q+1), f"Szekeres({q})")
        if q % 16 == 9:
            r = q
            while 4*(r+1) <= MAX_ORDER:
                skew.setdefault(4*(r+1), f"WallisWhiteman({q},{r})")
                r *= q
        if q % 8 == 5:
            for b in sorted(amic):
                if b*(q+1) > MAX_ORDER:
                    break
                if b == 2 or (b-1 in pp and b % 4 == 0):
                    skew.setdefault(b*(q+1), f"Kline({q},{b})")
    for q in sorted(set(pp) | {2**i for i in range(1, MAX_ORDER.bit_length())}):
        v = 1+q+q*q
        if 4*v > MAX_ORDER:
            break
        if (pp.get(v) == v and v % 8 in (3, 5, 7)) or 2*v+1 in pp:
            skew.setdefault(4*v, f"Spence({q})")
    v = 45
    while v < MAX_ORDER:
        sym.setdefault(v+1, f"SeberryWhiteman({v})")
        v *= 81
    for b in sorted(amic - {2}):
        skew.setdefault(b, "amicable")
    for h in range(4, MAX_ORDER+1):
        if h in skew:
            for b in sorted(amic):
                if h*b > MAX_ORDER:
                    break
                skew.setdefault(h*b, f"Wallis({h},{b})")
        # Starting from i times a skew core gives a purely imaginary core
        # at odd exponents and a real core at even exponents.
        if h in sym or h in skew:
            p, k = (h-1)**2, 2
            while p < MAX_ORDER:
                table = skew if h in skew and k % 2 else sym
                table.setdefault(p+1, f"Turyn({h},{k})")
                p *= h-1
                k += 1
    require(all(4 <= h <= MAX_ORDER and h % 4 == 0 for h in skew), "skew order")
    require(all(6 <= h <= MAX_ORDER and h % 4 == 2 for h in sym), "symmetric order")
    return skew, sym, amic


def catalogue():
    pp = odd_prime_powers()
    grids, colbrook = certificates(pp)
    skew, sym, amic = designs(pp)
    orders = [dict(h=h, skew_hadamard=skew.get(h, ""), symmetric_conference=sym.get(h, ""),
                   amicable_factor=int(h in amic)) for h in sorted(set(skew) | set(sym) | amic)]
    # A route has a label, an optional strictly smaller ETF input,
    # and a set of columns in which it is permitted.
    columns = ("prior_explicit", "prior_proof", "lean_rule", "explicit", "proof")
    old = ("prior_explicit", "prior_proof", "explicit", "proof")
    new = ("lean_rule", "explicit", "proof")
    paths = {d: [] for d in DIMS}

    def add(d, label, allowed, prev=0):
        if d in paths:
            require(prev == 0 or 2 <= prev < d, label)
            paths[d].append((label, allowed, prev))

    for d in DIMS:
        if 2*d-1 in pp:
            add(d, f"paley({2*d-1})", columns)
        if d in pp:
            add(d, f"odd({d})", columns)
    add(4, "eighthRoots", old)
    for h in sorted(sym):
        add(h//2, f"symmetric({h})", old)
        add(h-1, f"graph({h-1})", old)
    for h in sorted(skew):
        add(h//2, f"skew({h})", old)
        add(h-1, f"skewCore({h})", old)
        add(3*(h-1), f"skewTriple({h})", old)
    for q in sorted(pp):
        if q+2 in pp:
            add(q*(q+2), f"twin({q})", old)
            add(3*q*(q+2), f"twinTriple({q})", old)

    # Every admissible factor b multiplies any input of dimension >= 2.
    multipliers = sorted((amic | {q+1 for q in pp}) - {2})
    for e in DIMS:
        add(2*e, f"double({e})", columns, e)
        for b in multipliers:
            if e*b > LIMIT:
                break
            add(e*b, f"tensor({e},{b})", old, e)
        k = 2
        while (2*e-1)**k < MAX_ORDER:
            add(((2*e-1)**k+1)//2, f"power({e},{k})", old, e)
            k += 1
    for m in DIMS:
        if m*(2*m+1) > LIMIT:
            break
        if 2*m-1 not in pp:
            continue
        for q in range(2*m+1, LIMIT//m + 1):
            if q % 4 == 3 and q in pp:
                add(m*q, f"product({m},{q})", new)
            elif q+1 in skew:
                add(m*q, f"productSkew({m},{q+1})", ("explicit", "proof"))
        add(m*(2*m+1), f"endpoint({m+1},{m})", new, m+1)
    for d in range(2, 166):
        add(d, "IJM", ("prior_proof", "proof"))
    for d in colbrook:
        add(d, "Colbrook", ("prior_proof", "proof"))
    for d in grids:
        add(d, "grid", ("proof",))

    rows = {}
    for d in DIMS:
        row = rows[d] = dict(d=d)
        for col in columns:
            row[col] = next((tag for tag, allowed, prev in paths[d] if col in allowed and
                             (not prev or rows[prev][col])), "")
        # Prefer an explicit derivation to one built from a grid certificate.
        for target, source in (("prior_proof", "prior_explicit"), ("proof", "explicit")):
            if row[source]:
                row[target] = row[source]
        ijm = "proof" if d <= 165 else "numerical" if d <= 1500 else ""
        cb = "certificate" if d in colbrook else "report" if 167 <= d <= 255 else ""
        if row["prior_explicit"]:
            old_status = "construction"
        elif row["prior_proof"]:
            old_status = "computer-assisted"
        else:
            old_status = "numerical" if ijm or cb else "unclassified"
        status = "construction" if row["explicit"] else "computer-assisted" if row["proof"] else old_status
        file, line, resid, gram = grids.get(d, ("", "", "", ""))
        exact = HERE.parent / "exact" / f"d{d}.json"
        row.update(prior_status=old_status, status=status, IJM=ijm, Colbrook=cb,
                   grid_file=file, grid_line=line, residual_units_2m36=resid, gram_error_units_2m32=gram,
                   archive_case=("grid" if file else "eighthRoots" if d == 4 else
                                 "" if d > 4096 else "double" if d % 2 == 0 else
                                 "paley" if 2*d-1 in pp else "odd"),
                   exact_matrix=exact.name if exact.is_file() else "", closed_theorem=CLOSED.get(d, ""),
                   product_routes="|".join(t for t, _, _ in paths[d] if t.startswith("product(")),
                   endpoint_routes="|".join(t for t, _, p in paths[d] if t.startswith("endpoint(")
                                            and rows[p]["lean_rule"]),
                   eligible_steps="|".join(t for t, _, p in paths[d] if not p or rows[p]["proof"]))
        require(not row["lean_rule"] or row["explicit"], d)
        require(not row["prior_proof"] or row["proof"], d)
        require(not row["closed_theorem"] or row["lean_rule"], d)
        require(row["proof"] or (d > 4096 and d % 2), d)
    require(rows[133]["lean_rule"] == "product(7,19)", 133)
    require("endpoint(8,7)" in rows[105]["endpoint_routes"], 105)
    require(rows[413]["lean_rule"] == "product(7,59)", 413)
    require(all(rows[d]["prior_explicit"] for d in (77, 93, 105)), "historical gaps")
    return list(rows.values()), orders


def table(rows):
    f = io.StringIO(newline="")
    writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return f.getvalue()


def summary(rows):
    counts = [
        ("Dimensions", lambda r: True),
        ("Prior construction", lambda r: r["prior_explicit"]),
        ("Prior proof including prior computations", lambda r: r["prior_proof"]),
        ("Prior numerical evidence only in this index", lambda r: r["prior_status"] == "numerical"),
        ("Prior unclassified", lambda r: r["prior_status"] == "unclassified"),
        ("Direct bundled grid certificate", lambda r: r["grid_file"]),
        ("Direct two-field weighted product", lambda r: r["product_routes"]),
        ("Endpoint with Lean-rule input", lambda r: r["endpoint_routes"]),
        ("Lean rule coverage, Python selection", lambda r: r["lean_rule"]),
        ("Construction including this project", lambda r: r["explicit"]),
        ("With construction here and no prior construction indexed",
         lambda r: r["explicit"] and not r["prior_explicit"]),
        ("Proof including computations here", lambda r: r["proof"]),
        ("With proof here and no prior proof indexed", lambda r: r["proof"] and not r["prior_proof"]),
        ("Unclassified after all rules", lambda r: r["status"] == "unclassified"),
    ]
    bounds = [165, 1500, 2048, 4096, LIMIT]
    lines = ["# Counts by inclusive upper bound", "",
             "Each column starts at 2. Rows overlap. See the [scope and sources](README.md).", "",
             "| Criterion | " + " | ".join(map(str, bounds)) + " |",
             "|---|" + "---:|" * len(bounds)]
    for name, test in counts:
        vals = [sum(bool(test(r)) for r in rows if r["d"] <= b) for b in bounds]
        lines.append("| " + name + " | " + " | ".join(map(str, vals)) + " |")
    lines += ["", "## First omissions from selected columns", "",
              "These are gaps in the implemented tests. They carry no nonexistence or priority claim.", ""]
    for col in ("prior_explicit", "prior_proof", "lean_rule", "explicit", "proof"):
        absent = [str(r["d"]) for r in rows if not r[col]]
        lines.append(f"- `{col}` omits " + ", ".join(absent[:12]) + " and others." if len(absent)>12
                     else f"- `{col}` has {len(absent)} gaps.")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check saved outputs without writing")
    args = parser.parse_args()
    rows, orders = catalogue()
    for filename, content in (("dimensions.csv", table(rows)), ("designs.csv", table(orders)),
                              ("counts.md", summary(rows))):
        path = HERE / filename
        if args.check:
            require(path.read_bytes() == content.encode(), f"stale file {path}")
            print("checked", filename)
        else:
            path.write_bytes(content.encode())
            print("wrote", filename)


if __name__ == "__main__":
    main()
