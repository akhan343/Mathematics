"""Replay accepted binary64 witnesses with exact integers and rationals.

Uses only the standard library. It does not invoke the solver, NumPy or SciPy.
"""
import argparse
import csv
import json
import math
from fractions import Fraction as F
from pathlib import Path


def rows(path):
    with path.open(encoding='utf-8') as f:
        return list(csv.DictReader(f))


def positives(H, shift):
    """Positive inertia of H-shift*I using fraction-free symmetric elimination."""
    n = len(H)
    d = math.lcm(shift.denominator, *(v.denominator for row in H for v in row))
    A = [[int(d*(v-shift if i == j else v)) for j, v in enumerate(row)]
         for i, row in enumerate(H)]
    prev, count = 1, 0
    # After each step the surviving block is prev times a Schur complement.
    # The congruence pivot is pivot/prev. These fixtures need no exchanges.
    for k in range(n):
        pivot = A[k][k]
        assert pivot != 0, 'Zero pivot in witness check'
        count += int((pivot > 0) == (prev > 0))
        for i in range(k+1, n):
            for j in range(i, n):
                val, rem = divmod(pivot*A[i][j] - A[i][k]*A[k][j], prev)
                assert not rem
                A[i][j] = A[j][i] = val
        prev = pivot
    return count


def norm2(x):
    return sum(t*t for t in x)


def gram(A):
    cols = list(zip(*A))
    return [[sum(a*b for a, b in zip(left, right) if a and b)
             for left in cols] for right in cols]


def verify_mask(A, H, row, bound):
    """Reconstruct the mask and test its order bounds at u=R*bound."""
    n, k, N = len(A), int(row['k']), int(row['N'])
    R = 1
    while R*k < n and R*R*k < N:
        R *= 4
    assert R == int(row['R'])
    heavy = {i for i, col in enumerate(zip(*A)) if sum(map(bool, col)) > R} if R*k < n else set()
    assert len(heavy) == int(row['heavy'])
    mass = [sum(x*x for j, x in enumerate(v) if j not in heavy) for v in A]
    marked = set(sorted(range(n), key=lambda i: -mass[i])[:2*k*R])
    masked = [[x if i in marked or j in heavy else F(0) for j, x in enumerate(v)]
              for i, v in enumerate(A)]
    assert sum(sum(map(bool, v)) for v in masked) == int(row['A_prime_nnz'])
    u = R*bound
    diff = [[x-y for x, y in zip(a, b)] for a, b in zip(A, masked)]
    assert positives(gram(diff), 2*u) == 0
    M = gram(masked)
    for X, Y in ((H, M), (M, H)):
        T = [[5*x-y for x, y in zip(a, b)] for a, b in zip(X, Y)]
        assert positives(T, -4*u) == n


def replay(row, witness):
    n, k = int(row['n']), int(row['k'])
    kappa = F(row['kappa'])
    assert 0 < k < n and 1 <= kappa < n
    assert len(witness['A']) == int(row['N'])
    A = [[F(0) for _ in range(n)] for _ in range(n)]
    for i, j, a in witness['A']:
        assert 0 <= i < n and 0 <= j < n and not A[i][j] and a
        A[i][j] = F(a)
    b = list(map(F, witness['b']))
    assert len(b) == n and norm2(b) > 0

    def mul(z):
        assert len(z) == n
        return [sum(A[i][j]*z[j] for j in range(n) if A[i][j]) for i in range(n)]

    # Each serialized binary64 is parsed as its exact binary rational value.
    scale2 = max(abs(F(a)) for i, j, a in witness['A'])**2
    H = gram(A)
    lower = scale2 * F(witness['lower'])
    assert lower > 0 and positives(H, lower) == n
    assert positives(H, kappa**2 * lower) <= k
    verify_mask(A, H, row, kappa**2 * lower)
    if row['status'] != 'pass':
        return
    x = list(map(F, witness['x']))
    assert len(x) == n
    j, tries = int(row['j_start']), 0
    for test in witness['powers']:
        assert j == test['j']
        tries += 1
        assert tries <= 3
        s = F(n*n, 4**j)
        y = list(map(F, test['y']))
        advance = norm2(y) > 0 and norm2(mul(y)) <= 4*s*scale2*norm2(y)
        assert advance == test['advance']
        j += int(advance)
        if advance:
            tries = 0
    assert j == int(row['j_stop'])
    assert j - int(row['j_start']) == int(row['certificates'])
    assert tries == 3
    s = scale2*F(n*n, 4**j)
    assert positives(H, s) == n and positives(H, 16*s) < n
    residual2 = norm2([ax-bi for ax, bi in zip(mul(x), b)])/norm2(b)
    assert residual2 <= F(1, 10**6)**2
    assert abs(math.sqrt(float(residual2))-float(row['residual'])) < 1.e-10
    print(row['run'], 'exact residual test passed, rounded ratio',
          f'{math.sqrt(float(residual2)):.10g}')


def trace(row, samples, levels, powers):
    n, R = int(row['n']), int(row['R'])
    assert len(samples) == 2*len(levels)
    assert int(row['probes']) == 768*len(samples)
    assert int(row['sign_bits']) == (sum(768*(int(z['input_rows'])+int(z['dim']))
                                        for z in samples) + n*len(powers))
    assert int(row['power_steps']) == sum(10*(10+p['j']+math.ceil(math.log2(n*10**6)))
                                          for p in powers)
    assert int(row['empty_samples']) == sum(int(z['kept']) == 0 for z in samples)
    assert int(row['inversions']) == sum(z['stage'].startswith('terminal') for z in levels)
    assert int(row['switches']) == sum(3 if z['stage'].startswith('terminal') else 5 for z in levels)
    for key in ('dot_ops', 'other_ops', 'degrees'):
        assert sum(int(z[key]) for z in levels) <= int(row[key])
    for j in range(int(row['j_start']), int(row['j_stop'])+1):
        group = [z for z in levels if int(z['trial']) == j]
        u = 16*float(row['kappa'])**2*n*n*4.**(-j)*R
        p = 0
        while u < n*n:
            p += 1
            u *= 4
        rho = list(map(int, row['ladder'].split('/')))
        edges = len(rho)-1
        assert rho[0] == 1 and rho[-1] == R
        assert all(x < y for x, y in zip(rho, rho[1:]))
        assert [z['stage'] for z in group] == ([f'terminal_{i}' for i in range(p, -1, -1)]
                                               + [f'edge_{i}' for i in reversed(range(edges))])
        for z in group:
            if z['stage'].startswith('edge'):
                i = int(z['stage'].split('_')[1])
                u = 16*float(row['kappa'])**2*n*n*4.**(-j)*rho[i]
            assert math.isclose(float(z['shift']), u, rel_tol=1.e-8)
            u /= 4
    for i, z in enumerate(levels):
        row_draw, col_draw = samples[2*i:2*i+2]
        assert row_draw['kind'] == 'row' and col_draw['kind'] == 'col'
        for sample in (row_draw, col_draw):
            assert all(sample[k] == z[k] for k in ('run', 'trial', 'stage', 'shift'))
            v = float(levels[i-1]['shift']) if z['stage'].startswith('edge') else 4*float(z['shift'])
            assert math.isclose(float(sample['next_shift']), v, rel_tol=1.e-8)
            assert .5 <= float(sample['score_min']) <= float(sample['score_max']) <= 2
            assert .5-1.e-8 <= float(sample['gram_min']) <= float(sample['gram_max']) <= 1.5+1.e-8
        assert row_draw['kept'] == z['rows'] and col_draw['kept'] == z['cols']
        assert int(row_draw['dim']) == int(row_draw['input_rows']) == int(col_draw['input_rows']) == n
        stacked = int(z['rows'])
        if z['stage'].startswith('edge'):
            stacked += int(levels[i-1]['rows'])
            assert max(float(z['primal']), float(z['dual'])) <= 1.e5
        assert int(col_draw['dim']) == stacked
        terminal = z['stage'].startswith('terminal')
        assert int(z['switches']) == (3 if terminal else 5)
        assert int(z['W']) == (1+stacked+int(z['cols'])+int(z['entries_C'])+int(z['entries_F'])
                               + (int(z['cols'])**2 if terminal else 0))
        assert max(float(z['error_K']), float(z['error_M'])) <= 1.e-6


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', type=Path, default=Path(__file__).parent/'results')
    base = parser.parse_args().out
    if not __debug__:
        raise SystemExit('Assertions are required. Run Python without -O.')
    witnesses = json.loads((base/'witnesses.json').read_text())
    summary = rows(base/'runs.csv')
    samples, levels = rows(base/'samples.csv'), rows(base/'suffixes.csv')
    assert len(summary) == len({z['run'] for z in summary}) == 14
    assert set(witnesses) == {z['run'] for z in summary}
    successes = sum(z['status'] == 'pass' for z in summary)
    assert successes >= 7
    assert {z['status'] for z in summary} >= {'row-cap', 'row-sandwich'}
    for row in summary:
        name = row['run']
        replay(row, witnesses[name])
        if row['status'] == 'pass':
            trace(row, [z for z in samples if z['run'] == name],
                  [z for z in levels if z['run'] == name], witnesses[name]['powers'])
    print(len(witnesses), 'input promises and masks,', successes, 'accepted witnesses and traces verified')


if __name__ == '__main__':
    main()
