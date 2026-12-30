"""Run from the experiments directory. Timings depend on the machine."""
import os
for lib in ['OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS',
            'VECLIB_MAXIMUM_THREADS', 'BLIS_NUM_THREADS']:
    os.environ[lib] = '1'
import argparse
import csv
import json
import platform
import statistics
from pathlib import Path
import numpy as np
import scipy

from cases import SEED, suite, diagnostics
from methods import Ledger, trim, run


def write_csv(path, records):
    names = list(dict.fromkeys(k for row in records for k in row))
    with path.open('w', newline='') as f:
        out = csv.DictWriter(f, fieldnames=names)
        out.writeheader()
        out.writerows(records)


def assess(case, diag):
    c = Ledger()
    F, G, beta, info = trim(case.A, case.k, c)
    d = c.notes['d']
    target = 2*diag['sigma_tail']**2
    err = np.linalg.norm((case.A - F@G).toarray(), ord=2)**2
    assert all((np.diff(B.tocsc().indptr) <= d).all() and m <= target*(1+1.e-7)
               and r <= 2*d*case.k for B, _, m, r in info)
    assert err <= (1+1.e-7)*beta
    assert F.nnz + G.nnz <= case.A.nnz + c.notes['core']
    bound = target*d*len(info)**2
    assert beta <= bound*(1+1.e-7)
    return dict(**c.notes, worst_omitted_over_threshold=max(x[2] for x in info)/target,
                error_over_beta=err/beta if beta else None, beta_over_bound=beta/bound)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', type=Path, default=Path('results'))
    parser.add_argument('--only', nargs='+')
    parser.add_argument('--inputs', type=Path)
    parser.add_argument('--repeats', type=int, default=3)
    args = parser.parse_args()
    assert args.repeats > 0
    args.out.mkdir(parents=True, exist_ok=True)
    info = dict(python=platform.python_version(), numpy=np.__version__, scipy=scipy.__version__,
                platform=platform.platform(), seed=SEED, repeats=args.repeats,
                thread_limits=1, timing="median wall time in milliseconds")
    (args.out/'environment.json').write_text(json.dumps(info, indent=2)+'\n')
    rows, cases = [], []
    if args.inputs:
        from freeze import read
        source = read(args.inputs)
    else:
        source = ((case, None) for case in suite())
    for case, frozen in source:
        if args.only and case.name not in args.only:
            continue
        b, diag = diagnostics(case, frozen)
        diag.update(assess(case, diag))
        cases.append(diag)
        methods = ['cgls', 'peel', 'range', 'ridge', 'kaczmarz']
        if case.flat:
            methods.append('holden_gram')
        if case.flat == 'spd':
            methods.append('holden_spd')
        for j, method in enumerate(methods):
            seed = SEED + 1000*j + diag['n']
            trials = [run(case.A, b, case.k, case.eps, method, seed)
                      for _ in range(args.repeats)]
            row = trials[0].copy()
            assert all(t['field_ops']==row['field_ops'] and t['passed']==row['passed']
                       for t in trials)
            row['wall_ms'] = statistics.median(t['wall_ms'] for t in trials)
            rows.append(dict(case=case.name, **row))
        print(case.name, len(cases), flush=True)
    assert cases and len(cases) == len(set(x['case'] for x in cases))
    write_csv(args.out/'cases.csv', cases)
    write_csv(args.out/'runs.csv', rows)
    totals = []
    for name in dict.fromkeys(r['method'] for r in rows):
        sub = [r for r in rows if r['method']==name]
        totals.append(dict(method=name, tests=len(sub), passed=sum(r['passed'] for r in sub),
                           median_ops=statistics.median(r['field_ops'] for r in sub),
                           median_ms=statistics.median(r['wall_ms'] for r in sub)))
    write_csv(args.out/'summary.csv', totals)
    print(*totals, sep='\n')


if __name__ == '__main__':
    main()
