#!/usr/bin/env python3
"""Optional exact search for cyclic Goethals-Seidel ingredients, Python 3.10+."""
from argparse import ArgumentParser
from fractions import Fraction
from math import factorial


# n -> multiplier fixing each row, symmetry constraint for last three
# rows, and selected absolute sums of those rows. The first row sums to 1.
CASES = {
    9: (1, False, (1,3,5)),
    13: (1, False, (1,1,7)),
    17: (1, False, (3,3,7)),
    23: (1, True, (3,1,9)),
    25: (1, True, (3,3,9)),
    29: (1, True, (5,3,9)),
    37: (10, False, (1,5,11)),
    39: (16, False, (5,3,11)),
    43: (4, False, (1,1,13)),
    49: (18, False, (1,5,13)),
}


def test_coordinate(n, i):
    # A rational approximation used only to select a useful integer
    # test vector. Every integer vector gives a valid inequality.
    x = Fraction(710*min(i,n-i), 113*n)
    return round(10**5 * sum((-x*x)**k / factorial(2*k) for k in range(11)))


def orbit_pairs(n, g):
    used = set()
    for i in range(1,n):
        if i in used:
            continue
        x = i
        orbit = 0
        opposite = 0
        while x not in used:
            used.update((x,n-x))
            orbit |= 1 << x
            opposite |= 1 << (n-x)
            x = g*x % n
        assert x == i
        yield orbit,opposite,i


def generate_candidates(n,g,symmetric,targets):
    orbits = list(orbit_pairs(n,g))
    signs = [0]
    skew = [0]
    for a,b,_ in orbits:
        if symmetric:
            signs += [w+a+b for w in signs]
        else:
            signs += [w+a for w in signs]
            signs += [w+b for w in signs]
        skew = [w+x for w in skew for x in (a,b)]

    # Filter by v^t R v <= 4n v^t v for each proposed row's Gram
    # matrix R. Only the correlation at one representative per
    # multiplier orbit and its negative is needed.
    coords = [test_coordinate(n,i) for i in range(n)]
    tests = []
    for _,_,frequency in orbits:
        t = [coords[i*frequency % n] for i in range(n)]
        ac = [sum(t[i]*t[(i+k)%n] for i in range(n)) for k in range(n)]
        weights = [sum(ac[k] for k in range(n) if (a+b)>>k & 1)
                   for a,b,_ in orbits]
        tests.append((weights,3*n*ac[0]))

    def group(rows, weights):
        classes = {u: {} for u in weights}
        seen = set()
        mask = (1<<n)-1
        for w in rows:
            m = abs(n-2*w.bit_count())
            if m not in classes:
                continue
            key = 0
            r = []
            for _,_,s in orbits:
                v = n-2*((w ^ (w>>s) ^ (w<<(n-s))) & mask).bit_count()
                r.append(v)
                key = (key<<10) + v
            if key in seen:
                continue
            seen.add(key)
            if any(sum(a*b for a,b in zip(r,t)) > limit for t,limit in tests):
                continue
            classes[m][key] = w
        return classes

    first = group(skew,[1])[1]
    rest = group(signs,targets)
    return [first] + [rest[t] for t in targets]


def search(n):
    g,sym,targets = CASES[n]
    assert 1 + sum(x*x for x in targets) == 4*n
    a,b,c,d = generate_candidates(n,g,sym,targets)
    # Keep the first matching C,D in lexicographic enumeration order.
    # Batching keeps the dictionary small on the two largest searches.
    stride = max(1,250000//len(b))
    ai = list(a.items())
    result = None
    for start in range(0,len(a),stride):
        pairs = {-(x+y): (p,q) for x,p in ai[start:start+stride]
                 for y,q in b.items()}
        for i,(z,r) in enumerate(c.items()):
            if result and i > result[0]:
                break
            for j,(t,s) in enumerate(d.items()):
                if z+t in pairs:
                    if not result or (i,j) <= result[:2]:
                        result = i,j,(*pairs[z+t],r,s)
                    break
    if result is None:
        raise ValueError(n)
    return result[-1]


if __name__ == "__main__":
    from generate import ROWS
    parser = ArgumentParser()
    parser.add_argument("orders", type=int, nargs="*", help="circulant orders")
    for n in parser.parse_args().orders or CASES:
        rows = search(n)
        print(n, *(hex(r) for r in rows), flush=True)
        if rows != ROWS[n]:
            raise ValueError(f"different ingredients recovered for n={n}")
