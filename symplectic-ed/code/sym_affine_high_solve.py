"""Explicit row combinations for ordinary degree-five multiplication."""
import argparse
from pathlib import Path

import numpy as np
from flint import nmod_mat

from sym_affine_high_five import CHUNK, END, blocks, header, selected
from sym_affine_high_tables import matrix
from sym_affine_high_dense import dense
from sym_affine_three import ROOT
from sym_rank import require


def solve(work):
    _, R = selected(work)
    pivots = np.r_[0:1293, 1308:1313, 1315:1316, 1353:1498]
    free = np.setdiff1d(np.arange(5670), pivots)
    require(len(pivots) == 1444 and len(free) == 4226, 'ordinary dimensions')
    A = nmod_mat(R[:, pivots].tolist(), 1009)
    L = np.asarray(A.inv().tolist(), dtype=np.int64)
    T = matrix(work/'normal.5')[pivots]
    print('ordinary determinant', int(A.det()), flush=True)
    # All products here have inner dimension 1444 and coefficients below
    # 1009. Integer sums and products are exact in binary64.
    product = (L.astype(np.float64) @ R.astype(np.float64)).astype(np.int64) % 1009
    require(np.array_equal(product[:, pivots], np.eye(1444)), 'inverse')
    require(np.array_equal(-product[:, free] % 1009, T), 'normal forms')
    return L, T


def sources(work):
    L, T = solve(work)
    name = 'SymAffineHighFactors'
    table = header(['SymAffineHighFiveRows', 'SymAffineHighSolve'],
                   'Witness rows and target reductions for the 1444 eliminated slots.')
    table = table.replace('sym_affine_high_five.py', 'sym_affine_high_solve.py')
    table += 'noncomputable ' + dense('L', L, 10) + '\n'
    table += 'noncomputable ' + dense('T', T) + '\n'
    table += """theorem targets : Dense.rightOK 1444 4226 T = true := by decide +kernel
"""
    yield name, table+END
    for mod, deps, lo, hi, body in blocks(
            'SymAffineHighSolveBlock', [name], 'solve', 'solved', 'testSolve R L T', 1444, CHUNK):
        block = header(deps, f'Verify row combinations {lo} through {hi-1}.')
        block = block.replace('sym_affine_high_five.py', 'sym_affine_high_solve.py')
        yield mod, block + body + END


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for name, expected in sources(args.work):
        path = ROOT/f'{name}.lean'
        if args.write:
            path.write_text(expected)
        require(path.read_text() == expected, path.name)
