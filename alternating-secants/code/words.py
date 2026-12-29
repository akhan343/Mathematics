"""Generate sparse cubic right-inverse proofs for TR31.WordCubic.

Use --six for six-step certificates, --anchor for mixed cubic anchor files.
All numerical data are checked by the Lean kernel after generation.
"""
import argparse
from itertools import combinations
from pathlib import Path

from packing import split
from small import num


def table(xs, direct=False):
    """Binary tree for bounded-time lookup under kernel reduction."""
    def tree(left, right):
        if right == left + 1:
            return hex(xs[left])
        mid = (left + right)//2
        branch = f'bif Nat.ble i {mid-1}' if direct else f'if i < {mid}'
        return f'({branch} then\n    {tree(left, mid)} else\n    {tree(mid, right)})'
    return 'fun i =>\n    ' + tree(0, len(xs))


def pack(xs):
    return int.from_bytes(b''.join(x.to_bytes(4, 'little') for x in xs), 'little')


def inverse(matrix):
    """Packed modular elimination. Only the output needs to be trusted by the
    generator, and it is checked independently in the proof.
    """
    size = len(matrix)
    byte_mask = pack([255]*(2*size))

    # 0 <= x <= 250 + 250^2 gives floor(x/251) = floor(66842*x/2^24).
    # The intermediate product fits in an unsigned 32-bit lane.
    def reduce_word(word):
        return word - 251 * (((66842*word) >> 24) & byte_mask)

    z = [pack(row) + (1 << (32*(size + i))) for i, row in enumerate(matrix)]
    for i in range(size):
        shift = 32*i
        pivot = next(t for t in range(i, size) if (z[t] >> shift) & 255)
        z[pivot], z[i] = z[i], z[pivot]
        inv = pow((z[i] >> shift) & 255, -1, 251)
        z[i] = reduce_word(z[i]*inv)
        for j in range(size):
            if j != i:
                multiple = (-((z[j] >> shift) & 255)) % 251
                if multiple:
                    z[j] = reduce_word(z[j] + multiple*z[i])
    return [word >> (32*size) for word in z]


def cofactor(row, col, frames):
    j, k, slot = col
    if k not in row:
        return 0
    i = row.index(k)
    a, b = frames[j][row[(i+1)%3]], frames[j][row[(i+2)%3]]
    u, v = (slot+1)%3, (slot+2)%3
    return (a[u]*b[v] - a[v]*b[u]) % 251


def load(path, anchor):
    data = iter(map(int, path.read_text().split()))
    if anchor and next(data) != -5:
        raise ValueError('expected mixed marker')
    p, n, t = [next(data) for _ in range(3)]
    widths = [next(data) for _ in range(4 if anchor else 3)]
    m, _ = next(data), next(data)
    if p != 3 or not 0 < m < 65536:
        raise ValueError('bad dimensions')
    frames, indices = {}, []
    counts = [0]*(len(widths)+1)
    for i in range(t):
        tag = next(data)
        if anchor:
            next(data)  # kind, interpreted by the geometric proof
        j = i if anchor else tag*16 + counts[tag]
        if j in frames:
            raise ValueError('duplicate frame')
        indices.append(j)
        counts[tag] += 1
        frames[j] = [[next(data) for _ in range(3)] for _ in range(n)]
    blocks = [range(sum(widths[:i]), sum(widths[:i+1]))
              for i, w in enumerate(widths) if w]
    choices = [r for r in combinations(range(n), 3)
               if all(any(k in block for k in r) for block in blocks)]
    rows = [choices[next(data)] for _ in range(m)]
    cols = []
    for _ in range(m):
        z, k = divmod(next(data), n)
        cols.append((indices[z//3], k, z%3))
    if list(data):
        raise ValueError('unexpected trailing data')
    cols.sort(key=lambda c: c[1])
    return n, m, frames, rows, cols


def word_data(n, m, frames, rows, cols, direct=False, compact=False):
    starts = sum(sum(k < e for _, k, _ in cols) << (16*e) for e in range(n+1))
    data = num(x for t in range(max(frames)+1)
               for v in frames.get(t, [[0]*3]*n) for x in v)
    matrix = [[cofactor(row, c, frames) for c in cols] for row in rows]
    v = inverse(matrix)
    if compact:
        byte_rows = ',\n    '.join(num(word.to_bytes(4*m, 'little')[::4]) for word in v)
        return f"""def witness : TR31.Word.T := wordData% {n}
  {data}
  {num(a for r in rows for a in r)}
  {num(a for c in cols for a in c)}
  {hex(starts)}
  [ {byte_rows} ]"""
    q = [(sum(a*w for a, w in zip(row, v)) - (1 << (32*i)))//251
         for i, row in enumerate(matrix)]
    return f"""def witness : TR31.Word.T where
  frames := {data}
  rows := {num(a for r in rows for a in r)}
  cols := {num(a for c in cols for a in c)}
  offsets := {hex(starts)}
  V := {table(v, direct)}
  Q := {table(q, direct)}"""


def generate(directory, name, six=None):
    anchor = six is None
    path = Path('certificates') / (f'anchor/{name}.txt' if anchor else f'six-{name}.txt')
    n, m, frames, rows, cols = load(path, anchor)
    namespace = ('CubeAnchor.' if anchor else 'Six.') + name.upper()
    file = ('Anchor' if anchor else 'Six') + name.upper() + '.lean'
    header = 'WordCubic' if anchor else 'WordSix'
    answer = 'decide +kernel'
    if m > 400:
        header = 'WordDirect'
        answer = '\n  rw [← Direct.correct]\n  unfold Direct.test\n' + split(m, 48).replace('apply split_test', 'apply TR31.Small.split_test').rstrip()
    body = f"""module

public import TR31.{header}

/- Generated by code/words.py from {path}. -/
@[expose] public section
namespace TR31.{namespace}
open TR31.Word
set_option maxRecDepth 64000
set_option maxHeartbeats 128000000

{word_data(n, m, frames, rows, cols, direct=m > 400)}

theorem orderedColumns : ordered witness {n} {m} := by
  unfold ordered
  decide +kernel

theorem bitsV : bitTest witness.V {m} (mask 8 {m}) = true := by decide +kernel
theorem bitsQ : bitTest witness.Q {m} (mask 24 {m}) = true := by decide +kernel

theorem entries : test witness {n} {m} = true := by {answer}
"""
    if anchor:
        body += f"""
theorem rows : ∀ i : Fin {m}, StrictMono (row witness i) ∧
    ∀ l, row witness i l < {n} := by
  simp only [Fin.strictMono_iff_lt_succ]
  decide +kernel

theorem raw_det : (raw witness {n} {m}).det ≠ 0 :=
  TR31.Word.check witness (by decide) rows orderedColumns bitsV bitsQ entries
"""
    else:
        n0, h, a, b = six
        if n != n0:
            raise ValueError('wrong format')
        body += f"""
theorem slots : TR31.Word.ok witness {h} {n} {a} {b} {m} := by
  simp only [TR31.Word.ok,Split.ColOK,Fin.strictMono_iff_lt_succ]
  decide +kernel

theorem seed : Split.W 3 cuts {h} {n} (counts {a} {b}) {m} :=
  TR31.Word.six witness (by decide) slots orderedColumns bitsV bitsQ entries
"""
    (directory / file).write_text(body + f'\nend TR31.{namespace}\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=Path('lean/TR31'))
    parser.add_argument('--only', nargs='+', help='optional certificate stems')
    kind = parser.add_mutually_exclusive_group(required=True)
    kind.add_argument('--six', action='store_true')
    kind.add_argument('--anchor', action='store_true')
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    if args.six:
        from six import jobs
        cases = {name: (n, h, a, b) for name, n, h, a, b in jobs()}
    else:
        cases = dict.fromkeys(('a', 'b', 'one', 'c0s', 'c0a', 'c1s', 'c1a', 'dA', 'dB'))
    for name in args.only or cases:
        generate(args.out, name, cases[name])


if __name__ == '__main__':
    main()
