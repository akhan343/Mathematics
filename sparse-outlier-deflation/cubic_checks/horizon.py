"""Exact test with a nonzero residual at the prescribed stopping time."""

import json
from fractions import Fraction as Q

from solver import solve
from verify import inverse_cost, work

S = Q(1, 4)
N = 291
BETA = 2*(1+S*S)
SPIKES = [97, 61]


class Path:
    def __init__(self):
        self.steps = 0
        self.core = [BETA+a*a for a in SPIKES]
        self.direction = [Q(0)]*N
        self.direction[2] = Q(1)
        self.y = [Q(0)]*N

    def insert(self, M, j, pivot, X):
        assert pivot == self.core[j]**2
        for a in range(2):
            for b in range(2):
                assert M[a][b] == (self.core[a]**2 if a == b else 0)
                d = self.core[a]**2 if a <= j else Q(1)
                assert X[a][b] == (1/d if a == b else 0)

    def inverse(self, C, X):
        for i in range(2):
            for j in range(2):
                assert C[i][j] == (self.core[i] if i == j else 0)
                assert X[i][j] == (1/self.core[i] if i == j else 0)

    def initialize(self, kept, beta, K):
        assert kept == [0, 1] and beta == BETA

    def step(self, i, y, old, z, direction, v):
        assert self.steps == i
        h = 2+i
        r = (-S)**i
        assert direction == self.direction
        assert old[h] == r and z[h+1] == -S*r
        assert sum(map(bool, old)) == sum(map(bool, z)) == 1
        assert v[h] == r/BETA and v[h+1] == S*r/BETA and sum(map(bool, v)) == 2
        for j in range(2, h+1):
            self.y[j] += BETA*self.direction[j]
            self.direction[j] *= S*S
        self.direction[h+1] = -S*r
        assert y == self.y
        self.steps += 1


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    entries = [[i, i, a] for i, a in enumerate(SPIKES)]
    entries.extend([i, i, 1] for i in range(2, N))
    entries.extend([i, i-1, str(S)] for i in range(3, N))
    case = dict(name='horizon', entries=entries, b=[0, 0, 1]+[0]*(N-3),
                n=N, d=2, k=2, kappa=2, epsilon='1/3')
    # On the trailing block, the one-step shift has norm one. Hence the
    # singular values lie between 1-S and 1+S, with the two spikes above them.
    assert 0 < 1-S and 1+S <= 2*(1-S) and 1+S < min(SPIKES)
    path = Path()
    result = solve(case, path)
    t = result['t']
    assert result['m'] == 10 and result['c'] == 2
    assert t == path.steps == result['iterations'] == 288
    assert result['counts']['guarded'] == 0
    x = [Q(z) for z in result['x']]
    assert x == [0, 0] + [(-S)**i for i in range(t)] + [0]
    residual = [-v for v in case['b']]
    for i, j, a in entries:
        residual[i] += Q(a)*x[j]
    rho2 = sum(r*r for r in residual)
    assert 0 < rho2 == S**(2*t) == Q(1, 2**1152) <= Q(1, 9)
    nnz = len(entries)
    formula = 2*nnz + 2 + 4 + 2 + inverse_cost(2) + work(N, nnz, 2, 2, t)
    assert result['slots'] == formula
    assert formula <= 4608*2**3*(2**3+2*nnz)
    print(json.dumps(dict(n=N, N=nnz, kept=result['kept'], beta=result['beta'],
                          steps=t, relative_squared=str(rho2), counted=result['slots'],
                          formula=formula, stages=result['stages'], counts=result['counts']),
                     indent=2))


if __name__ == '__main__':
    main()
