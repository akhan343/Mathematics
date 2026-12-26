"""Lean literal encoding used by SymAffineHighLoad.

The elaborator emits a standard Array Nat. Each string is a row, and
two printable ASCII characters encode a ten-bit coefficient. Width
specifies the starting bit spacing in the resulting integer.
"""
import numpy as np


def digits(row):
    row = np.asarray(row)
    if row.ndim != 1 or np.any(row < 0) or np.any(row >= 1024):
        raise ValueError("expected a row of ten-bit coefficients")
    data = np.empty((row.size, 2), dtype=np.uint8)
    data[:, 0] = (row % 32) + 48
    data[:, 1] = (row // 32) + 48
    return '"' + data.tobytes().decode('ascii') + '"'


def dense(name, values, bits=34):
    if not 10 <= bits <= 64:
        raise ValueError("invalid column spacing")
    body = ',\n  '.join(digits(row) for row in values)
    return f'def {name} : Array ℕ := denseRows {bits} [\n  {body}]\n'
