"""Independent exact audit of signcontact.tex using only Python integers.

Run with python3 -IB experiments/signs_check.py. No imports from the
primary certificate generator, no input files, and no orbit reduction
for the tests of parity feasibility.
"""

from itertools import combinations, permutations
from math import gcd

V = range(6)


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def subsets(indices, n):
    for choice in combinations(indices, n):
        yield sum(1 << i for i in choice)


pairs = list(subsets(V, 2))
triples = list(subsets(V, 3))
ALL = (1 << 20) - 1
ONE = 1 << 20  # auxiliary bit for the affine term


def check(value):
    if not value:
        raise ArithmeticError("independent audit failed")


def tbit(t):
    return 1 << triples.index(t)


def between(edge):
    i, j = bits(edge)
    return (1 << j) - (2 << i)


# For a contact S the exchange equation for edge e={i,j}
# reads b_i + b_j = <D, p> + c in F_2. Store D and c together.
def chart(s):
    for e in pairs:
        t = s ^ e
        if t in triples:
            c = (s & between(e)).bit_count() % 2
            yield tbit(t), e, tbit(s) | tbit(t) | c * ONE


charts = {tbit(s): list(chart(s)) for s in triples}


def even_subgraphs():
    # All nonempty even subgraphs of the 9 possible exchanges at S.
    # The six b bits cancel precisely on these. A parity constraint
    # becomes active as soon as S and every used neighbor are present.
    for s, edges in charts.items():
        for choice in range(1, 512):
            odd = equation = 0
            need = s
            for j in bits(choice):
                t, e, row = edges[j]
                odd ^= e
                equation ^= row
                need |= t
            if odd == 0:
                yield need, equation


cycles = list(even_subgraphs())
check(len(cycles) == 300)


def feasible(rows):
    # Pivot starting at the low bit. The last pivot is the contradiction.
    basis = {}
    for row in rows:
        while row:
            key = row & -row
            if key == ONE:
                return False
            if key not in basis:
                basis[key] = row
                break
            row ^= basis[key]
    return True


def distinct(family):
    return feasible(row for need, row in cycles if family & need == need)


def partitions():
    # A marks a null pair with repeated line, B its extension labels.
    for a in pairs:
        for b in subsets(bits(63 ^ a), 2):
            mandatory = sum(tbit(a | (1 << i)) for i in bits(b))
            holes = sum(tbit(a | (1 << i)) for i in bits(63 ^ a ^ b))
            holes |= sum(tbit(b | (1 << i)) for i in bits(a))
            yield mandatory, holes


patterns = list(partitions())
check(len(patterns) == len({h for _, h in patterns}) == 90)
check(max((h & k).bit_count() for (_, h), (_, k) in combinations(patterns, 2)) == 2)


def block_rows(family, block):
    # One block of triples with common b bits. Eliminate those bits
    # by a spanning forest with polynomial labels in determinant bits.
    tree = [{i: 0} for i in V]
    for i in bits(block):
        for t, e, row in charts[1 << i]:
            if t & (family ^ block):
                a, b = bits(e)
                left, right = tree[a], tree[b]
                delta = left[a] ^ right[b] ^ row
                if left is right:
                    yield delta
                else:
                    for k, label in right.items():
                        tree[k] = left
                        left[k] = label ^ delta


def repeat_count(family):
    cands = [m for m, h in patterns if family & (m | h) == m]
    count = 0
    for mask in range(1, 1 << len(cands)):
        blocks = [cands[k] for k in bits(mask)]
        union = 0
        for b in blocks:
            union |= b
        if union.bit_count() != 2 * len(blocks):
            continue
        if family.bit_count() == 15:
            check(len(blocks) == 1)
            for i in bits(blocks[0]):
                check(not distinct(family ^ (1 << i)))
        count += len(blocks)  # count each distinguished null pair
        blocks.extend(1 << k for k in bits(family ^ union))
        check(not feasible(row for b in blocks for row in block_rows(family, b)))
    return count


def labeled(size):
    survivors, repeats = set(), 0
    for absent in subsets(range(20), 20 - size):
        family = ALL ^ absent
        if distinct(family):
            survivors.add(family)
        repeats += repeat_count(family)
    check(repeats == 90 * {14: 98, 15: 14}[size])
    print(size, "triples,", len(survivors), "distinct-line survivors,",
          repeats, "marked repeated-line cases, all excluded")
    return survivors


def representative(omissions):
    return ALL ^ sum(tbit(sum(1 << int(i) for i in word))
                     for word in omissions.split())


def orbit(family):
    for perm in permutations(V):
        yield sum(tbit(sum(1 << perm[i] for i in bits(triples[j])))
                  for j in bits(family))


def determinant_orbits(family):
    # Exhaust all 2^14 sign assignments, then quotient by row flips.
    relations = [row for need, row in cycles if family & need == need]
    flips = {sum(1 << i for i in bits(family) if (triples[i] & f).bit_count() % 2)
             for f in range(64)}
    valid = set()
    d = family
    while True:
        if all(((d | ONE) & r).bit_count() % 2 == 0 for r in relations):
            valid.add(d)
        if not d:
            break
        d = (d - 1) & family
    while valid:
        d = min(valid)
        coset = {d ^ f for f in flips}
        check(coset <= valid)
        valid -= coset
        yield d | ONE


def angles(family, determinants):
    # Enumerate all 64 local b words. A pair sign with a single possible
    # value lies within a connected component of the exchange graph.
    for i in bits(family):
        constraints = [(e, (row & determinants).bit_count() % 2)
                       for t, e, row in charts[1 << i] if family & t]
        local = [b for b in range(64)
                 if all((b & e).bit_count() % 2 == v for e, v in constraints)]
        check(local)
        coefficients = {tuple((-1)**((b & e).bit_count()) if e & triples[i] == e else 0
                              for e in pairs) for b in local}
        if len(coefficients) == 1:
            yield [*coefficients.pop(), -1]


def echelon(rows):
    # Fraction-free reduction over Q, treating the constant as column 15.
    basis = {}
    for row in rows:
        row = reduce_row(basis, row)
        if any(row):
            basis[next(i for i, x in enumerate(row) if x)] = row
    return basis


def reduce_row(basis, row):
    for k in sorted(basis):
        if row[k]:
            b = basis[k]
            row = [b[k]*x - row[k]*y for x, y in zip(row, b)]
            d = gcd(*row) or 1
            row = [x // d for x in row]
    return row


templates = [
    ("I", 14, [1,2,-2,-1,2,-2,2,-1,2,1,-2,-1,-2,-1,0],
     [0,-1,-1,0,1,-1,-1,0,1,0,1,0,1,0,1]),
    ("II", 13, [-1,1,-1,0,-4,-1,1,4,4,-1,-4,0,0,0,1],
     [0,0,0,-1,-1,0,0,1,1,0,-1,-1,1,1,0]),
]


def classify(rows):
    basis = echelon(rows)
    if 15 in basis:
        return "inconsistent"
    for j in basis:
        v = reduce_row({i: b for i, b in basis.items() if i > j}, basis[j])
        if not any(v[j+1:15]) and abs(v[-1]) > abs(v[j]):
            return "outside"
    check(all(any(r[i] for r in rows) for i in range(15)))
    # Check membership of each proposed linear identity in the row space.
    sigma = (3, 2, 1, 0, 5, 4)
    for f in range(64):
        sign = [(-1)**((f & e).bit_count()) for e in pairs]
        for kind, j, const, slope in templates:
            for i in range(15):
                row = [0]*15 + [-const[i]]
                row[i] += 3*sign[i]
                row[j] -= 3*sign[j]*slope[i]
                if any(reduce_row(basis, row)):
                    break
            else:
                return kind
        if sum(1 << sigma[i] for i in bits(f)) == f:
            for i, e in enumerate(pairs):
                row = [0]*16
                row[i] += sign[i]
                row[pairs.index(sum(1 << sigma[k] for k in bits(e)))] -= 1
                if any(reduce_row(basis, row)):
                    break
            else:
                return "III"
    raise ArithmeticError("unclassified angle space")


def burnside():
    # A fixed subset of triples is a union of permutation cycles.
    totals = [0]*7
    for perm in permutations(V):
        todo = set(triples)
        coeffs = [1] + [0]*6
        while todo:
            t = next(iter(todo))
            length = 0
            while t in todo:
                length += 1
                todo.remove(t)
                t = sum(1 << perm[i] for i in bits(t))
            for i in range(6, length-1, -1):
                coeffs[i] += coeffs[i-length]
        totals = [a+b for a, b in zip(totals, coeffs)]
    check(totals[5:] == [43*720, 94*720])
    print("Orbit counts from Burnside's lemma", [t // 720 for t in totals[5:]])


def projection_tests():
    # Any identity below is linear in the eight unknowns, with degree
    # at most three in each of p,q. Test on a basis and a 4x4 grid.
    # Matrix entries store twice the corresponding trigonometric value.
    for p in range(4):
        for q in range(4):
            r = p - q
            for kind, _, offsets, slopes in templates:
                # 2 G_ij = -2 sin(pi*(k + l*v)/6) for k,l in the template.
                lookup = {(1, 0): -1}
                if kind == "I":
                    lookup.update({(2, -1): -2*p, (2, 1): -2*q, (0, 1): 2*r})
                    perm = (1, 0, 3, 2, 4, 5)
                else:
                    lookup.update({(0, 1): 2*p, (4, 1): -2*q})
                    perm = (2, 1, 0, 3, 5, 4)
                lookup.update({(-k, -l): -v for (k, l), v in lookup.items()})
                G = [[0]*6 for _ in V]
                for e, k, l in zip(pairs, offsets, slopes):
                    i, j = bits(e)
                    G[i][j] = G[j][i] = lookup[k, l]
                check(all(G[i][j] == G[perm[i]][perm[j]] for i in V for j in V))
                for m in range(8):
                    x, y, z, w, a, b, c, d = (int(j == m) for j in range(8))
                    if kind == "I":
                        mass = (x,x,y,y,z,w)
                        u = (a,a,b,b,c,d)
                    else:
                        mass = (x,y,x,z,w,w)
                        u = (a,b,a,c,d,d)

                    def residual(i, j):
                        # Four times left minus right of the projection equation.
                        return (2*(u[i]+u[j])*G[i][j]
                                - sum(mass[k]*G[i][k]*G[k][j] for k in V))

                    if kind == "II":
                        check(residual(0,1)+residual(0,3)+residual(1,3)+residual(0,2)
                              == 4*(p+q)**2*w)
                        continue
                    X = x+y
                    L = 2*(a+b)-X
                    N = p*z-q*w+r*X
                    check(residual(0,3)-residual(0,2) == 2*(p+q)*L)
                    check(q*residual(0,2)+p*residual(0,3) == -2*(p+q)*N)
                    check(residual(0,1)+residual(2,3)+2*L+4*r*N
                          == (1+4*p*q)*(X-z-w)+(4*p*q-3+4*r*r)*X)
                    check(residual(0,4)+residual(2,5)+r*residual(4,5)+4*r*N-L
                          == (2+4*r*r)*(c+d+X))
    print("Projection identities I and II verified by integer interpolation")


def main():
    burnside()
    check(not labeled(15))
    survivors = labeled(14)
    for label, size, required in [
        ("015 024 035 125 134 234", 180, ["I", "outside"]),
        ("015 034 124 145 235 345", 180, ["II"]),
        ("014 015 024 135 234 235", 60, ["III"]),
        ("013 023 045 124 125 345", 30, ["inconsistent"]),
    ]:
        f = representative(label)
        copies = set(orbit(f))
        check(len(copies) == size and copies <= survivors)
        survivors -= copies
        verdicts = sorted(classify(list(angles(f, d))) for d in determinant_orbits(f))
        check(verdicts == required)
        print(label, size, verdicts)
    check(not survivors)
    projection_tests()


if __name__ == "__main__":
    main()
