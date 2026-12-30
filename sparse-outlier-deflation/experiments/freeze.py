"""Freeze and replay numeric inputs without importing Python objects."""
import argparse
from pathlib import Path
import os
for lib in ['OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS',
            'VECLIB_MAXIMUM_THREADS', 'BLIS_NUM_THREADS']:
    os.environ[lib] = '1'
from cases import Case, diagnostics, suite
import numpy as np
import scipy.sparse as sp


def write(path):
    arrays = {}
    for case in suite():
        b, _ = diagnostics(case)
        arrays[case.name] = np.array([str(case.k), case.rhs, case.flat, str(case.eps)])
        arrays[case.name+'_p'] = case.A.indptr
        arrays[case.name+'_i'] = case.A.indices
        arrays[case.name+'_a'] = case.A.data
        arrays[case.name+'_b'] = b
    np.savez_compressed(path, **arrays)


def read(path):
    with np.load(path, allow_pickle=False) as arrays:
        for key in arrays.files:
            if key.endswith(('_p','_i','_a','_b')):
                continue
            k, rhs, flat, eps = arrays[key].tolist()
            b = arrays[key+'_b']
            A = sp.csr_matrix((arrays[key+'_a'], arrays[key+'_i'], arrays[key+'_p']),
                              shape=(len(b), len(b)))
            case = Case(key, A, int(k), rhs, flat, float(eps))
            yield case, b


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    write(parser.parse_args().output)
