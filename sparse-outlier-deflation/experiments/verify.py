"""Independent audit of packaged data and deterministic arithmetic counts."""
import argparse
import csv
import hashlib
import json
from fractions import Fraction
from pathlib import Path
from subprocess import run
import sys
import tempfile

from run import SEED  # set thread variables before importing BLAS
from freeze import read
from methods import Ledger, marked, trim

import numpy as np
from scipy.linalg import norm


def table(path):
    with path.open() as fh:
        return list(csv.DictReader(fh))


def audit_cgls(n, N, row):
    steps = int(row['iterations'])
    if row['exit'] not in ('cap', 'residual'):
        raise ValueError('ledger requires no breakdown in the CGLS control')
    fixed = 2*n+2 + 2*N + 2*n
    update = 2*N + 2*n + 1 + 4*n
    verify = 2*N + 3*n
    direction = 2*N + 4*n + 1
    recomputed = fixed + steps*(update + verify + direction) + verify + 1
    if row['exit'] == 'residual':
        recomputed -= direction
    assert int(row['field_ops']) == recomputed


def audit_peel(n, N, r, layers, F, G, row):
    def factor(m):
        return sum(j+2*j*j for j in range(m))
    def solve(m):
        return 2*m*m-m
    prep = 2*n+2 + 2*N + layers+2
    steps = int(row['iterations'])
    verify = 2*N + 3*n
    if row['route']=='direct':
        prep += factor(n)
        work = solve(n)
    else:
        if r == 0:
            apply = n
        else:
            charges = sum(int(x)**2 for x in np.diff(F.indptr))
            charges += sum(int(x)**2 for x in np.diff(G.tocsc().indptr))
            prep += 2*charges + 2*r**3 + r + factor(r)
            apply = 4*G.nnz + 2*r*r + solve(r) + 2*n
        matvec = 4*N + apply + 2*n
        work = 2*n + steps*(matvec + 1 + 4*n + verify + 4*n + 1)
        if row['exit']=='residual':
            work -= 4*n + 1
        if row['exit']=='breakdown':
            work += matvec
    assert prep == int(row['setup_ops'])
    assert prep + work + verify + 1 == int(row['field_ops'])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', type=Path, default=Path('results'))
    parser.add_argument('--inputs', type=Path, default=Path('data/inputs.npz'))
    args = parser.parse_args()
    data = args.out
    cases = {r['case']:r for r in table(data/'cases.csv')}
    rows = table(data/'runs.csv')
    records = {(r['case'],r['method']):r for r in rows}
    assert len(rows)==len(records) and len(cases)==84
    for r in rows:
        assert int(r['field_ops'])==int(r['setup_ops'])+int(r['solve_ops'])
        assert float(r['wall_ms']) > 0 and int(r['draws']) >= 0
        ok = float(r['relative_residual']) <= float(cases[r['case']]['eps'])
        assert ok == bool(int(r['passed']))
    for info in table(data/'summary.csv'):
        sub = [r for r in rows if r['method']==info['method']]
        assert int(info['tests'])==len(sub)
        assert int(info['passed'])==sum(int(r['passed']) for r in sub)
        assert np.median([int(r['field_ops']) for r in sub])==float(info['median_ops'])
    seen = set()
    errors = []
    for x, b in read(args.inputs):
        description = cases[x.name]
        A, k = x.A, x.k
        n, N = A.shape[0], A.nnz
        assert (n, N, k)==tuple(int(description[s]) for s in ('n', 'N', 'k'))
        m = hashlib.sha256()
        for a in (A.indptr, A.indices, A.data):
            m.update(a)
        m.update(b)
        key = (m.hexdigest(), k, x.eps)
        assert key not in seen
        seen.add(key)
        F, G, beta, layers = trim(A,k,Ledger())
        r = F.shape[1]
        audit_cgls(n, N, records[x.name,'cgls'])
        audit_peel(n, N, r, len(layers), F, G, records[x.name,'peel'])
        a = float(description['sigma_tail'])
        E = (A-F@G).toarray()
        assert norm(E, 2)**2 <= (1.+1.e-8)*beta
        d = int(description['d'])
        assert beta <= (1.+1.e-8)*2*len(layers)**2*d*a*a
        assert r <= 2*k*len(layers)*d
        # Check the inverse equation only on moderately conditioned samples.
        if beta and float(description['kappa2']) < 1.e4:
            y = np.random.default_rng(SEED+n).normal(size=n)
            f = marked(A,k,Ledger())
            v = f(y)
            L = F@G
            err = norm(beta*v + L.T@(L@v) - y)/norm(y)
            assert err < 1.e-6
            errors.append(err)
    assert len(seen)==len(cases)
    stack = table(data/'stack.csv')
    assert len(stack) == 168
    for r in stack:
        passed = all(float(r[p+'_min']) >= 0.5-1.e-10 and float(r[p+'_max']) <= 1.5+1.e-10
                     for p in ['row_lo','row_hi','column'])
        assert bool(int(r['premises']))==passed
        assert not passed or float(r['distortion'])<=1000
        assert float(r['mask_error_ratio'])<=1+1.e-8
    with tempfile.TemporaryDirectory() as tmp:
        run([sys.executable, str(Path(__file__).with_name('exact.py')), '--out', tmp], check=True)
        measured = json.loads((Path(tmp)/'exact.json').read_text())
        assert measured==json.loads((data/'exact.json').read_text())
        assert all(Fraction(x['residual_squared'])==0 for x in measured)
    print(f'{len(rows)} numeric records, {len(seen)} unique scenarios, '
          f'{2*len(seen)} independently priced deterministic runs')
    print(f'{len(errors)} Woodbury checks, largest relative inverse defect {max(errors):.4g}')
    print(f'{len(stack)} stack records checked')


if __name__ == '__main__':
    main()
