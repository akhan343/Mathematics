#!/usr/bin/env python3
"""Integer arithmetic for the prior and additional RA-17 bounds.

Rebuild the checked-in tables with
    python3 code/bounds.py --max-d 32 --write
Print a single comparison with
    python3 code/bounds.py --pair 7 2
The recovery proof in Lean does not import these tables.  The hypotheses and
mathematical sources of each rule are spelled out in research/bounds.md.
"""
from __future__ import annotations

import argparse
import csv
import json
from functools import cache
from itertools import combinations
from math import comb, factorial, isqrt, prod
from pathlib import Path


def require(test: bool, message: str) -> None:
    if not test:
        raise ArithmeticError(message)


def nu(n: int) -> int:
    if n < 1:
        raise ValueError("v2 requires a positive integer")
    return (n & -n).bit_length() - 1


def rho(n: int) -> int:
    b, a = divmod(nu(n), 4)
    return 8 * b + (1 << a)


def degree(d: int, c: int) -> int:
    """Square determinantal degree, with empty-product convention at c=0."""
    if not 0 <= c <= d:
        raise ValueError("require 0 <= c <= d")
    top = prod(factorial(d+i) * factorial(i) for i in range(c))
    bottom = prod(factorial(d-c+i) * factorial(c+i) for i in range(c))
    ans, rem = divmod(top, bottom)
    require(rem == 0, f"degree not integral at {d,c}")
    return ans


def degree_v2(d: int, c: int) -> int:
    """Use Legendre's formula, independently of the large degree integer."""
    return sum((d-c+i).bit_count() + (c+i).bit_count() -
               (d+i).bit_count() - i.bit_count() for i in range(c))


def odd_degree(d: int, c: int) -> bool:
    if c == 0:
        return True
    modulus = 2 << (c-1).bit_length()
    return (d-c) % modulus == 0 or (d+c) % modulus == 0


def schur_valuation(d: int, lam: tuple[int, ...]) -> int:
    """Hook-content valuation, independent of the binary row elimination."""
    cols = [sum(row > j for row in lam) for j in range(max(lam, default=0))]
    return sum(nu(d+j-i) - nu(row-j + cols[j]-i-1)
               for i, row in enumerate(lam) for j in range(row))


def odd_schur_max(d: int, k: int) -> tuple[int, ...]:
    """Maximize |lam| over the k by (d-k) rectangle by Jacobi-Trudi.

    Rows are integers encoding vectors over F_2. A bit is 1 precisely when
    the corresponding coefficient of (1-z)^(-d) is odd.
    """
    if not 0 <= k <= d:
        raise ValueError("require 0 <= k <= d")
    pivots = {}
    rows = []
    for a in reversed(range(d)):
        # t = a-k+j with 1 <= j <= k
        v = sum(1 << (t-a+k-1) for t in range(max(0, a-k+1), a+1)
                if t & (d-1) == 0)
        while v:
            p = v.bit_length()-1
            if p not in pivots:
                pivots[p] = v
                rows.append(a)
                break
            v ^= pivots[p]
        if len(rows) == k:
            break
    require(len(rows) == k, "Jacobi-Trudi row rank dropped")
    lam = tuple(a-k+i+1 for i, a in enumerate(rows))
    require(schur_valuation(d, lam) == 0, "Schur witness is even")
    return lam


def index_exponent(n: int, r: int) -> int:
    return (2*r*(n-r) + r - r % 2 -
            sum((n-j-1).bit_count()-j.bit_count()
                for m in (r//2, (r+1)//2) for j in range(m)))


def yw_even_corank(d: int, c: int) -> int:
    """Upper bound U(d,c) on kernel dimension from YW, Theorem 1.1."""
    if c < 2 or c > d or c % 2:
        raise ValueError("require even c with 2 <= c <= d")
    u = c + 2*sum(((c-abs(j)+1)//2)*nu(d+j) for j in range(1-c, c))
    alt = c*c + degree_v2(d, c) if d % 2 == 0 else c*(c+2)+degree_v2(d,c+1)
    require(u == alt, f"YW valuations disagree at {d,c}")
    return u


def rectangular_bound(d: int, c: int) -> int:
    """Additional restricted-column deduction R, separately documented."""
    if not d % 2 or not c % 2 or c < 3 or c >= d:
        raise ValueError("require odd d,c with 3 <= c < d")
    u = yw_even_corank(d, c-1)
    return d*d - d - u + (u//2) % 2


def direct(d: int, r: int) -> tuple[dict[str, int], dict[str, int], tuple[int, ...]]:
    """Prior results applied directly, before propagation."""
    k, c = 2*r, d-2*r
    m0 = d*d-c*c
    if not c:
        return {"B": d*d}, {"B": d*d}, (0,)*k
    lam = odd_schur_max(d, k)
    v = degree_v2(d,c)
    require((v == 0) == odd_degree(d,c), f"parity mismatch at {d,c}")
    lo = {"E": d*k, "SW": d*k+sum(lam)}
    hi = {"A": m0, "HR": d*d-max(rho(n) for n in range(d-c+1, d+c))}
    if not v:
        lo["OD"] = m0
    if c == 1:
        lo["DET"] = m0
        return lo, hi, lam
    s = c//2
    lo["PE"] = d*k+2*r*s+(r*(s+d%2)) % 2
    if r == 1:
        a = comb(d+s-1,s)
        lo["EU"] = 3*d-2 + int(d % 2 == 0 and (s % 2 or isqrt(a)**2 != a))
    if d % 2 == 0:
        lo["YW"] = d*d-yw_even_corank(d,c)
        q = index_exponent(d//2,r)
        require(v == 2*degree_v2(d//2,s) == 2*(2*r*s-q), f"index mismatch at {d,r}")
        lo["I"] = d*k+2*max(q,0)+q%2*(q>0)
        if c == 2:
            lo["C"] = d*d-2*nu(d)-2
        if d % 8 == 4:
            hi["X"] = d*d-5
        if v:
            hi["Y"] = m0-1
        if d == 4 and r == 1:
            lo["H1"] = 11
    else:
        lo["YW"] = d*d-min(yw_even_corank(n,c+1) for n in (d-1,d+1))
    return lo, hi, lam


@cache
def direct_lower(d: int, r: int) -> int:
    return max(direct(d,r)[0].values())


@cache
def propagated(d: int, r: int, extra: bool) -> int:
    return max(lower_candidates(d,r,extra).values())


def lower_candidates(d: int, r: int, extra: bool) -> dict[str, int]:
    opts = direct(d, r)[0]
    c = d-2*r
    if c == 0:
        return opts
    if extra and d % 2 and c >= 3:
        opts["R"] = rectangular_bound(d,c)
    if c >= 1:
        opts["P"] = propagated(d-1, r, extra)
    if r >= 2:
        opts["D"] = 2*d-1 + propagated(d-1, r-1, extra)
    if r > 1:
        opts["T"] = propagated(d,r-1,extra)
    # Pad a kernel with zero rows and columns. Once (c+j)^2 >= d*c this
    # comparison cannot beat the elementary evaluation lower bound.
    for j in range(1, isqrt(d*c-1)-c+1):
        opts[f"Z{j}"] = direct_lower(d+j,r) - (d+j)**2 + d*d
    return opts


def active(opts: dict[str, int], best: int) -> str:
    return "+".join(k for k,v in opts.items() if v == best)


def new_upper_candidates(d: int, r: int) -> dict[str, int]:
    """Signed bands and the size-seven pencils, keeping corank fixed.

    Every seed gives a kernel of dimension p=c^2+1.  Block extension
    uses a design in p variables of order d-a, reflection one of order
    d+a subject to the additional size threshold in RA17.Reflection.
    """
    c = d-2*r
    p = c*c+1
    seeds = {}
    if (c+1).bit_count() != 1:  # a = c+2, so a-1 is not a power of two
        seeds["SB"] = c+2
    if c in (3,5):
        seeds["S7"] = 7
    opts = {}
    for rule, a in seeds.items():
        if d == a:
            opts[rule] = d*d-p
        if d > a and rho(d-a) >= p:
            opts[rule+"-b"] = d*d-p
        if a*p <= d+a and rho(d+a) >= p:
            opts[rule+"-f"] = d*d-p
    return opts


@cache
def triangular_minor(rows: tuple[frozenset[int], ...]) -> int:
    """Size of a triangular minor forced by the nonzero pattern.

    Put a nonempty row first, pivot in that row, and exclude its entire
    support from all later pivot columns.  This constructs a lower
    triangular submatrix over any field.
    """
    return max((1 + triangular_minor(tuple(q-row for q in rows if q-row))
                for row in rows if row), default=0)


def boundary_holes(width: int, bands: tuple[int, ...]):
    """Zero patterns on active slots and a lower bound on their total cost."""
    if width == 7:
        # The central real entry can vanish. Positive band one has at most
        # one zero, which is paired with its conjugate in the opposite band.
        pairs = [()]
        if 1 in bands:
            pairs += [tuple(sorted(((i,i-1),(6-i,7-i)))) for i in range(1,7)]
        for holes in pairs:
            yield holes,len(holes)
            if 0 in bands:
                yield holes+((3,3),),len(holes)+1
    else:
        yield (),0
        if 1 in bands:
            for i in range(4):
                for j in range(8):
                    if abs(i-j)==1:
                        yield ((i,j),),2


@cache
def corank_three_checks() -> tuple:
    """Reproduce the finite step of the C3 proof in research/bounds.md.

    Each tuple records the boundary width, the signed bands, the missing
    slots, the required bound, and all fifteen values by T.
    All cases below the target are handled separately in the proof.
    """
    tables = []
    exceptions = set()
    for w in (7,8):
        for s in [(2,4), (0,2,4), (1,4), (0,1,4), (1,2,4), (0,1,2,4)]:
            target = 2*len(s) + 2*(1 in s) - 1
            for holes,cost in boundary_holes(w,s):
                rows = [frozenset(j for j in range(w)
                                  if abs(i-j) in s and (i,j) not in holes)
                        for i in range(4)]
                losses = []
                for t in range(1,5):
                    for T in combinations(range(4), t):
                        H = [*rows[:w-4], frozenset(T)]
                        ranks = [len(B)-(w-3)+triangular_minor(tuple(R-B for R in H))
                                 for B in rows]
                        loss = sum(ranks) + 1-t + cost
                        losses.append((T,loss))
                        if loss < target:
                            exceptions.add((w,s,holes,T,loss))
                tables.append((w,s,holes,target,tuple(losses)))
    full = (0,1,2,3)
    require(exceptions == {(w,(1,4),(),T,4) for w in (7,8) for T in [(1,),full]} |
                           {(8,(1,4),((0,1),),full,4),
                            (7,(1,4),((0,1),(6,5)),full,4),
                            (7,(1,4),((3,2),(3,4)),full,4)},
            f"unexpected corank-three exceptions {exceptions}")
    return tuple(tables)


def bounds(d: int, r: int) -> dict:
    if type(d) is not int or type(r) is not int or d < 2 or not 1 <= r <= d//2:
        raise ValueError("require integers d >= 2 and 1 <= r <= floor(d/2)")
    c = d-2*r
    deg = degree(d,c)
    v = nu(deg)
    require(v == degree_v2(d,c), "factorial and digit valuations differ")
    _, hi, lam = direct(d,r)
    lo = lower_candidates(d,r,False)
    ext = lower_candidates(d,r,True)
    L, Lr, U = max(lo.values()), max(ext.values()), min(hi.values())
    new = new_upper_candidates(d,r)
    Us = min([U, *new.values()])
    if c == 3 and d >= 7 and d % 8 in (1,7):
        corank_three_checks()
        new["C3"] = d*d-10
    Un = min([Us, *new.values()])
    require(L <= Lr <= Un <= Us <= U, f"inconsistent interval for {d,r}")
    return dict(d=d, r=r, c=c, degree=deg if c else "", v2=v if c else "",
                complex=d*d-c*c, lower=L, upper=U, exact=L==U, gap=U-L,
                lower_rules=active(lo,L), upper_rules=active(hi,U),
                schur_weight=sum(lam), schur_partition=" ".join(map(str,lam)),
                schur_lower=2*d*r+sum(lam), lower_with_R=Lr,
                rules_with_R=active(ext,Lr), upper_SB_S7=Us, upper_with_new=Un,
                new_upper_rules=active(new,Un), exact_with_new=Lr==Un,
                gap_with_new=Un-Lr)


def all_pairs(max_d: int) -> list[dict]:
    return [bounds(d,r) for d in range(2,max_d+1) for r in range(1,d//2+1)]


def make_tables(rows: list[dict]) -> None:
    dest = Path(__file__).resolve().parents[1] / "research"
    path = dest / "bounds.md"
    marker = "<!-- generated bounds below -->"
    header = path.read_text(encoding="utf-8").split(marker)[0].rstrip()
    lines = [header,"",marker,"",
             f"## All admissible pairs through $d={rows[-1]['d']}$", "",
             f"Of {len(rows)} pairs, {sum(z['exact'] for z in rows)} have matching endpoints, "
             f"{sum(z['gap']==1 for z in rows)} have an interval of width one, and "
             f"{sum(z['gap']>1 for z in rows)} have wider intervals. "
             f"R improves {sum(z['lower_with_R']>z['lower'] for z in rows)} lower endpoints.",
             "", f"SB and S7, including their transfers, lower {sum(z['upper_SB_S7']<z['upper'] for z in rows)} "
             f"upper endpoints. C3 lowers {sum(z['upper_with_new']<z['upper_SB_S7'] for z in rows)} more, "
             f"giving {sum(z['upper_with_new']<z['upper'] for z in rows)} upper improvements. "
             f"Together with R these shorten {sum(z['gap_with_new']<z['gap'] for z in rows)} "
             f"intervals and produce {sum(z['exact_with_new'] and not z['exact'] for z in rows)} "
             f"new matches, giving {sum(z['exact_with_new'] for z in rows)} matches in total.",
             "", "In the last two columns a blank retains the corresponding endpoint from Real. "
             "The upper column also records ties when an additional construction reaches the prior endpoint.",
             "", "| $d$ | $r$ | $c$ | $v$ | Complex | Real | Lower rules | Upper rules | Lower with R | Upper with new results |",
             "|---:|---:|---:|---:|---:|:---|:---|:---|---:|:---|"]
    for z in rows:
        value = f"**{z['lower']}**" if z["exact"] else f"{z['lower']}–{z['upper']}"
        extra = z['lower_with_R'] if z['lower_with_R']>z['lower'] else ""
        rules = z["new_upper_rules"]
        upper = f"{z['upper_with_new']} ({rules})" if rules else ""
        lines.append(f"| {z['d']} | {z['r']} | {z['c']} | {z['v2']} | {z['complex']} | "
                     f"{value} | {z['lower_rules']} | {z['upper_rules']} | {extra} | {upper} |")
    path.write_text("\n".join(lines)+"\n",encoding="utf-8")
    with (dest/"bounds.csv").open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pair",nargs=2,type=int,metavar=("D","R"))
    parser.add_argument("--max-d",type=int,default=32)
    parser.add_argument("--write",action="store_true",help="regenerate bounds.md and bounds.csv")
    parser.add_argument("--gaps",action="store_true",help="print only non-singletons after all rules")
    parser.add_argument("--corank-three", action="store_true",
                        help="check and display the C3 finite rank bounds")
    args = parser.parse_args()
    if args.corank_three:
        print("Width, bands, missing slots, target, minimum, exceptions (support T and bound)")
        for w,s,holes,target,losses in corank_three_checks():
            print(w,s,holes,target,min(v for T,v in losses),[(T,v) for T,v in losses if v<target])
    elif args.pair:
        print(json.dumps(bounds(*args.pair),indent=2))
    else:
        if args.max_d < 2:
            parser.error("--max-d must be >= 2")
        rows = all_pairs(args.max_d)
        if args.write:
            make_tables(rows)
        else:
            for row in rows:
                if not (args.gaps and row["exact_with_new"]):
                    print(row["d"],row["r"],row["lower"],row["upper"],
                          row["lower_with_R"],row["upper_with_new"])
