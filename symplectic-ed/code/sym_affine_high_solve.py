"""Explicit row combinations for ordinary degree-five multiplication."""
import argparse
from pathlib import Path

import numpy as np
from flint import nmod_mat

from sym_affine_high_five import CHUNK, END, header, segment, selected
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
    for lo in range(0, 1444, CHUNK):
        hi = min(1444, lo+CHUNK)
        block = header([name], f'Verify row combinations {lo} through {hi-1}.')
        block = block.replace('sym_affine_high_five.py', 'sym_affine_high_solve.py')
        block += segment(f'solve{lo}', 'testSolve R L T', lo, hi)
        if lo:
            block += f'\ntheorem solved{hi} : between 0 {hi} (testSolve R L T) :=\n'
            block += f'  join solved{lo} solve{lo}\n'
        else:
            block += f'\ntheorem solved{hi} : between 0 {hi} (testSolve R L T) := solve{lo}\n'
        name = f'SymAffineHighSolveBlock{lo//CHUNK}'
        yield name, block+END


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
