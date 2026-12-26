"""Lean literal encoding used by SymAffineHighLoad.

The elaborator emits a standard Array Nat. Each string is a row, and
two ASCII characters encode a ten-bit coefficient or a run of zeros.
Width specifies the starting bit spacing in the resulting integer.
"""
import numpy as np


def digits(row):
    row = np.asarray(row)
    if row.ndim != 1 or np.any(row < 0) or np.any(row >= 1024):
        raise ValueError("expected a row of ten-bit coefficients")
    data = np.empty((row.size, 2), dtype=np.uint8)
    data[:, 0] = (row % 32) + 48
    data[:, 1] = (row // 32) + 48
    text = data.tobytes().decode('ascii')
    # High digits P..Z are outside the coefficient alphabet 0..O.
    # Keep two characters per token, including runs of up to 11*32 zeros.
    zeros = row == 0
    if not np.any(zeros[:-1] & zeros[1:]):
        return '"' + text + '"'
    edges = np.flatnonzero(np.diff(np.r_[False, zeros, False]))
    parts = ['"']
    start = 0
    for a, b in edges.reshape(-1, 2):
        if b - a < 2:
            continue
        parts.append(text[2*start:2*a])
        for i in range(a, b, 352):
            k = min(b-i, 352) - 1
            parts.append(chr(48 + k%32) + chr(80 + k//32))
        start = b
    return ''.join(parts) + text[2*start:] + '"'


def dense(name, values, bits=34):
    if not 10 <= bits <= 64:
        raise ValueError("invalid column spacing")
    body = ',\n  '.join(digits(row) for row in values)
    return f'def {name} : Array ℕ := denseRows {bits} [\n  {body}]\n'
