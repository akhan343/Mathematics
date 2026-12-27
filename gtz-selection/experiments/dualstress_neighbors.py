"""Exact finite sign check for the neighbor lemma. Use Python 3.10 or newer."""

from itertools import combinations


labels = tuple(range(6))
triples = tuple(combinations(labels, 3))
pairs = tuple(combinations(labels, 2))
bits = {t: 1 << j for j, t in enumerate(triples)}
constant = 1 << len(triples)


def parity(x):
    return x.bit_count() % 2


def oriented(t):
    """Mask for the sign bit of the bracket in ordered rows t."""
    inversions = sum(i > j for i, j in combinations(t, 2))
    return bits[tuple(sorted(t))] ^ ((inversions % 2) * constant)


def assignments():
    # The six fixed signs can be set by independent row switches.
    fixed = sum(bits[t] for t in [(0, 1, 2), (0, 1, 3), (0, 1, 4),
                                    (0, 1, 5), (0, 2, 3), (1, 2, 3)])
    switches = {
        fixed & sum(bits[t] for t in triples if sum(row >> i & 1 for i in t) % 2)
        for row in range(64)
    }
    if len(switches) != 64:
        raise ArithmeticError("row switches not transitive")
    relations = []
    for i in labels:
        for a, b, c, d in combinations([j for j in labels if j != i], 4):
            terms = [oriented((i, a, v)) ^ oriented((i, y, z))
                     for v, y, z in [(b, c, d), (c, d, b), (d, b, c)]]
            relations.append((terms[0] ^ terms[1], terms[0] ^ terms[2]))
    free = constant - 1 - fixed
    signs = free
    while True:
        s = signs | constant
        if all(parity(s & x) or parity(s & y) for x, y in relations):
            yield s
        if not signs:
            return
        signs = (signs - 1) & free


def signable(t, s):
    # Within one chart all coefficients have the same denominator.
    rows = [[parity(s & oriented(t[:i] + (j,) + t[i+1:])) for i in range(3)]
            for j in labels if j not in t]
    return all(len({a ^ b for a, b in zip(rows[0], row)}) == 1
               for row in rows[1:])


def edge_positive(pair, s):
    i, j = pair
    value = 0
    for k in labels:
        if k in pair:
            continue
        t = tuple(sorted((i, j, k)))
        complement = tuple(l for l in labels if l not in t)
        value ^= parity(s & bits[t]) ^ parity(s & bits[complement]) ^ (sum(t) % 2)
    return not value


def main():
    admissible = []
    for s in assignments():
        allowed = frozenset(t for t in triples if not signable(t, s))
        positive = frozenset(p for p in pairs if edge_positive(p, s))
        admissible.append((allowed, positive))
    print("Uniform sign assignments up to row switches", len(admissible))
    reference = frozenset((0, 1, 2))
    one = [t for t in triples if len(reference.intersection(t)) == 1]
    two = [t for t in triples if len(reference.intersection(t)) == 2]
    for k in [1, 2]:
        direct = edge = 0
        for neighbors in combinations(two, k):
            for omitted in one:
                required = set(neighbors) | (set(one) - {omitted})
                # Pairs inside R (or R-complement) not in any neighbor
                # (respectively not in any complementary neighbor).
                unused = [
                    p for p in pairs
                    if (reference.issuperset(p) and
                        all(not set(p).issubset(t) for t in neighbors))
                    or (reference.isdisjoint(p) and
                        all(not set(p).isdisjoint(t) for t in neighbors))
                ]
                extensions = [positive for allowed, positive in admissible
                              if allowed.issuperset(required)]
                if not extensions:
                    direct += 1
                elif any(all(p not in positive for positive in extensions) for p in unused):
                    edge += 1
                else:
                    raise ArithmeticError((neighbors, omitted, unused))
        print(k, "neighbors, exclusions by signability", direct, "by edge sign", edge)
        if direct + edge != {1: 81, 2: 324}[k]:
            raise ArithmeticError("incomplete enumeration")


if __name__ == "__main__":
    main()
