"""Exact cycle identities in the six-row projection chart."""
from itertools import combinations, permutations
from math import prod
from collections import Counter


V = tuple(range(6))
EDGES = tuple(combinations(V, 2))


def sign(p):
    return (-1)**sum(a > b for a, b in combinations(p, 2))


def cycles(vertices):
    for q in permutations(vertices[1:]):
        if q[0] < q[-1]:
            yield (vertices[0],) + q


def words(vertices):
    for cycle in cycles(vertices):
        edges = [tuple(sorted(e)) for e in zip(cycle, cycle[1:] + cycle[:1])]
        yield cycle, tuple(EDGES.index(e) for e in edges)


PENTA = [[(sign((i,)+p), edges)
          for p, edges in words(tuple(j for j in V if j != i))] for i in V]
HEXA = [[(-sign(p)*(-1)**p.index(i), edges)
         for p, edges in words(V)] for i in V]


def polynomials(G):
    def evaluate(words):
        return sum(c*prod(G[j] for j in w) for c, w in words)
    return [evaluate(W) for W in PENTA], [evaluate(W) for W in HEXA]


def circle_test():
    # Check 2 G_ij sum_k x_k G_ik G_kj = G_ij^2 (h_i+h_j)
    # after cancelling one G_ij. Variables are formal edge labels.
    for i, j in EDGES:
        terms = Counter()
        for k in V:
            if k in (i,j):
                continue
            e = (EDGES.index(tuple(sorted((i,k)))), EDGES.index(tuple(sorted((j,k)))))
            for c, w in PENTA[k]:
                terms[tuple(sorted(w+e))] += 2*c
        for c, w in HEXA[i]+HEXA[j]:
            terms[tuple(sorted(w+(EDGES.index((i,j)),)))] -= c
        if any(terms.values()):
            raise ArithmeticError((i,j,terms))


def determinant_test():
    from itertools import product
    pairs = tuple((i,j) for i in range(3) for j in range(i,3))
    terms = Counter()
    for cycle, _ in words(V[1:]):
        for indices in product(range(3), repeat=5):
            mon = [None]*5
            for k,i in enumerate(cycle):
                mon[i-1] = pairs.index(tuple(sorted((indices[k-1],indices[k]))))
            terms[tuple(mon)] += sign(cycle)
    terms = {k:v for k,v in terms.items() if v}
    expected = {p[1:]: sign(p) for p in permutations(V)
                if pairs[p[0]][0] == pairs[p[0]][1]}
    if terms == expected:
        return 1
    if terms == {k:-v for k,v in expected.items()}:
        return -1
    raise ArithmeticError((terms,expected))


if __name__ == '__main__':
    circle_test()
    print('Pentad determinant factor', determinant_test())
