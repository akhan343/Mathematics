# TR-31 kernel and certificate review

Source review, 2026-12-29. I examined the path to [`TR31.four_exception`](../lean/TR31/Resolution.lean) and sampled the literal data independently. I found no way in the reviewed code for a failed finite test to supply the required rank bound. **This review did not compile the project, replay every certificate or check the complete proof in another kernel.** Build and audit results must be assessed separately.

## Where an incorrect computation would matter

* [`Geometry.lean`](../lean/TR31/Geometry.lean) states the equality for the Krull dimension of the closed affine sum over $\mathbb C$, with $p\ge3$, $N\ge2p$, $s\ge1$. [`Pieces.all`](../lean/TR31/Assembly.lean) needs evidence for eight fields. `verified_pieces` supplies them. The target has no parameter for a search, rank oracle, genericity premise or certificate. [`Statements.lean`](../Statements.lean) expands the numerical conclusion independently. The [semantic review](../REPORT.md) covers the bridge to geometry.
* The six custom term elaborators in [WordEncoding](../lean/TR31/WordEncoding.lean), [DirectEncoding](../lean/TR31/DirectEncoding.lean) and [BinaryProposal](../lean/TR31/BinaryProposal.lean) construct data. Their partial lookup builders and elimination routines could propose a wrong inverse. The soundness lemmas quantify over the proposed functions and require the actual equations. I found no project axiom declaration, proof hole, native decision tactic or kernel-check disabling option in the Lean sources. In the pinned [Lean decision tactic](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Lean/Elab/Tactic/Decide.lean), `decide +kernel` submits a proof to `mkAuxLemma` with asynchronous elaboration disabled. The native branch is separate.
* **Carries, signs and offsets.** [Word](../lean/TR31/Word.lean) bounds the left digits by $m\,2^{16}<2^{32}$ and the right digits by $1+251(2^{24}-1)<2^{32}$. The masks also exclude hidden high digits. [WordCubic](../lean/TR31/WordCubic.lean) identifies each interval with precisely the selected columns and proves the cyclic cofactor signs. [CubeAnchorWord](../lean/TR31/CubeAnchorWord.lean) checks the frame identifiers, allowed slots, row constraints and required zeros. [Small](../lean/TR31/Small.lean) checks the exceptional entries against actual column replacements. Repeated rows or columns cannot create a nonzero determinant. A modular inverse supplies a lower bound. The exceptional upper bounds require [separate proofs](../lean/TR31/Exceptions.lean).
* **Binary indexing.** [BinaryEval](../lean/TR31/BinaryEval.lean) checks word $2^j$ at every flattened column $j$. The map is indexed by group, so all columns in a group use the same map. Nonzero byte $b$ selects $(b-1)\bmod n$ in Lean. Even a noncanonical byte defines a map. [BinarySound](../lean/TR31/BinarySound.lean) identifies a single integer pairing matrix whose reduction is the identity. Its complex determinant is nonzero. The change from possibly singular maps to automorphisms uses [polynomial maximal rank](../lean/TR31/BinaryGood.lean). A [tree](../lean/TR31/Forest.lean) must match the actual normalized groups and dimensions of a numerical leaf carrying an independence proof.
* **Skipped cases.** [LayerSchedule](../lean/TR31/LayerSchedule.lean) lets `inspect` return true on `none`. Those entries are collected into a list excluded from `covered`. [High/Join](../lean/TR31/High/Join.lean) supplies the outstanding cases after the small branch. I separately compared the ordered list of distinct floor and ceiling jobs with the ledger and the filtered remainder with the tree list. The 2,854 jobs split into 2,528 plans, 24 small endpoints and 302 tree endpoints. [Fidelity checks](fidelity.md) give a reproducible enumeration.

## What the audit establishes

From a fresh source copy without project build products, keep the pinned [manifest](../lake-manifest.json) and [toolchain](../lean-toolchain). Run `./check.sh lean` followed by `python3 code/project_audit.py --audit`. Inspect the printed theorem and definitions and require successful exits. [Audit](../Audit.lean) screens project declarations against `propext`, `Classical.choice` and `Quot.sound`. Lean's [collectAxioms](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Lean/Util/CollectAxioms.lean) can use cached axiom sets on imports. [Walk](../Walk.lean) starts at `four_exception` and reads types and bodies, including opaque values, bypassing that cache. Both rely on Lean's [constant traversal](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Lean/Util/FoldConsts.lean) and imported environment. Axiom scans alone cannot authenticate prebuilt objects, detect a kernel arithmetic bug or prove that the theorem states the intended mathematics. A replay limited to geometry also leaves the finite reductions outside its scope.

## Independent integer spot checks

I used fraction-free elimination over Python integers, checking exact division at each step. This reads the frame and index literals without the proposed matrix or inverse. All thirteen small minors had nonzero residues modulo 251. In the order $(3,7,3),(4,8,3),(4,8,4),(3,9,4)$ the residues were **63, 125, 182, 159**. The first [mixed cubic cell](../lean/TR31/Residue4/CubeCells0000.lean) gave **69** at order 100. Its fifth frame vanishes on the first four coordinates. For [the direct quartic test](../lean/TR31/Direct/P4N9.lean), I formed every signed exterior coordinate of the six groups of 21 columns, with increasing row sets in lexicographic order and descending slots. The $126\times126$ integer determinant was **−614290637103**, odd as required.

Run from `alternating-secants/` with assertions enabled. Tested with Python 3.15.2. Each of the first fourteen lines gives the degree, dimension and frame count, followed by the minor order, bit length of the absolute determinant and residue. The line for $(3,10,5)$ counts four free frames and one tagged frame in the mixed test.

```sh
sed -n '/^```python$/,/^```$/p' notes/kernel-review.md | sed '1d;$d' | python3 -
```

<details>
<summary>Recompute the fifteen determinants</summary>

```python
from pathlib import Path
from math import comb
from itertools import combinations
import re
src = Path("lean/TR31")

def det(a):
    sign = prev = 1
    n = len(a)
    for k in range(n-1):
        i = next((i for i in range(k,n) if a[i][k]), None)
        if i is None:
            return 0
        if i != k:
            a[i], a[k] = a[k], a[i]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                t = pivot*a[i][j] - a[i][k]*a[k][j]
                assert t % prev == 0
                a[i][j] = t // prev
        prev = pivot
    return sign*a[-1][-1]

def numbers(s):
    return [int(x,16) for x in re.findall(r"0x[0-9a-fA-F]+",s)]

def ordinary(p,n,s,m,data):
    f,rows,cols = [x.to_bytes(k,"little") for x,k in zip(data,[s*n*p,m*p,3*m])]
    def entry(r,c):
        b,i,t = cols[3*c:3*c+3]
        assert b < s and i < n and t < p
        I = rows[p*r:p*r+p]
        assert max(I) < n and sorted(set(I)) == list(I)
        return det([[int(a==i) if l==t else f[(b*n+a)*p+l]
                     for l in range(p)] for a in I])
    z = det([[entry(r,c) for c in range(m)] for r in range(m)])
    assert z % 251
    print((p,n,s),m,z.bit_length(),z%251)

exc = {(3,7,3):34,(3,9,4):74,(4,8,3):50,(4,8,4):64}
paths = sorted(src.glob("Test*.lean"))
assert len(paths)==13
for path in paths:
    p,n,s = map(int,path.stem[4:].split("_"))
    m = exc.get((p,n,s),min(comb(n,p),s*(p*(n-p)+1)))
    ordinary(p,n,s,m,numbers(path.read_text().split("matrix :=")[0]))

cell = (src/"Residue4/CubeCells0000.lean").read_text().split("wordData% 10",1)[1]
data = numbers(cell.split("[",1)[0])[:3]
f,r,c = [x.to_bytes(k,"little") for x,k in zip(data,(150,300,300))]
assert not any(f[120:132])
assert all(a<4 for a in r[::3])
assert all(b!=4 or i<4 for b,i in zip(c[::3],c[1::3]))
ordinary(3,10,5,100,data)

d = (src/"Direct/P4N9.lean").read_text()
def line(key):
    return numbers(next(x for x in d.splitlines() if x.startswith("private def "+key+" ")))
T,G = line("T"),line("g")
assert not line("X") and len(G)>=6
assert sorted(T)==[x for x in range(512) if x.bit_count()==4 and (x&15).bit_count()>=3]
def entry(I,g,x):
    J = [j for j in reversed(range(9)) if x>>j & 1]
    b = g.to_bytes(27,"little")
    assert max(b)<=9
    return det([[b[3*j:3*j+3].count(i+1)%2 for j in J] for i in I])
C = [[entry(I,g,x) for g in G[:6] for x in T] for I in combinations(range(9),4)]
assert len(C)==len(C[0])==126
z = det(C)
assert z==-614290637103
print("4,9,6 determinant",z)
```

</details>
