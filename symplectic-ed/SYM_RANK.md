# SP-03 marked rank certificate

The [Lean proof](lean/SP03/SymAffineNextFinal.lean) bounds the joint
negative image at the marked datum by **3,652**. The [trace argument](SYM_TRACE.md)
transfers this bound to the independent complex family. The
[lower bound](lean/SP03/JetCount.lean) forces equality over both fields,
including all multiplicities. The [earlier calculation](logs/sym-rank.txt)
uses a longer homogeneous elimination and gives the same result.

The sample has diagonal $(1,5,12,70,23,68,83,37)$ and symmetric marks
$7,11$ at one-based pairs $(1,4),(2,4)$ over $\mathbb F_{1009}$.
It uses the ordinary transpose. The three signs are the conjugation
at pair $(3,7)$, transpose and the mirror. Their joint negative
character has mask 26.

## What is checked

| Step | Result | Lean proof |
|---|---|---|
| Orbit slice | 32 coordinates, 11 invariant and 21 moving | [Chart](lean/SP03/SymCompressSection.lean) |
| Generation | Four cubic minors of order 226 reduce the moving words | [Generation](lean/SP03/SymHiddenComplete.lean) |
| Degrees three and four | 433 and 1,854 representatives | [Three](lean/SP03/SymAffineThird.lean) and [four](lean/SP03/SymAffineNextResult.lean) |
| Degree five | 1,444 relations leave 4,226 words. Then 721 direct and 82 further cancellations leave 3,423 | [Quintic proof](lean/SP03/SymAffineHighComputed.lean) |
| Degree six | 1,497 relations reduce 1,717 products to 220, and 862 closing products are checked | [Pencil](SYM_AFFINE_NEXT.md) |
| Two matrices of order 220 | Explicit right inverses prove nonsingularity. The external determinants are 140 and 347 modulo 1009 | [First](lean/SP03/SymRankFirst.lean), [last](lean/SP03/SymRankLast.lean) |
| Higher degrees | At most nine new classes in degree seven and none thereafter | [Stabilization](lean/SP03/SymRankFiltration.lean) |
| Marked dimensions | $0,3,54,433,1854,3423,3643,3652$ in degrees zero through seven | [Exact dimensions](lean/SP03/SymExact.lean) |
| Independent family | Two [projective exclusions](SYM_POWER.md) allow transfer. The independent dimension is 3,652 | [Exact count](lean/SP03/SymExact.lean) |

The [projected rank theorem](lean/SP03/SymRankResult.lean) is an
implication. The [quintic](SYM_AFFINE_HIGH.md) and
[sextic](SYM_AFFINE_NEXT.md) arguments supply its two inputs in the
marked quotient. The lower-degree reductions and a different sufficient
test are described in the [affine notes](SYM_AFFINE.md). The
[statement listing](logs/statements.txt) and [audit](logs/axioms.txt)
include the unconditional conclusion.

## Reproduce the calculation

From the workspace root, use the pinned Lake toolchain, the [Python dependencies](requirements.txt), a C++17 compiler, and CBLAS. The recorded system was macOS arm64 with Accelerate. The C++ sources use the CBLAS header and link against BLAS on other platforms. The large rank run temporarily stores roughly 4.6 GB of generated tables and used about 5.7 GB peak resident memory on the recorded machine. It took approximately 153 seconds.

    python3 symplectic-ed/code/sym_hidden.py
    python3 symplectic-ed/code/sym_certificate.py
    python3 symplectic-ed/code/sym_trace.py
    python3 symplectic-ed/code/sym_trace.py --alternate
    lake build SP03
    lake env lean symplectic-ed/lean/Dependencies.lean
    lake env lean symplectic-ed/lean/Statements.lean

The first two Python commands check the stored source data byte for byte. Adding --write to either regenerates the respective Lean tables. The [selection record](certificates/sym-rank.json) stores zero-based row indices and SHA-256 digests of the two 4,226 by 220 top multiplication tables, flattened by rows as little-endian unsigned 16-bit entries. The large intermediates can all be regenerated. Only the two final matrices and their inverses need to be retained for those kernel checks.

With the dependencies available, the full project checks also run these computations when SP03_SYMMETRIC_RANK=1 is set. To package the current sources and logs separately, run python3 symplectic-ed/code/package.py --symmetric.

The [control](logs/sym-control.txt) reproduces the earlier diagonal block sizes 1,118, 1,118, 1,118 and 1,012. The two boundary commands are separate from the affine calculation.

    python3 symplectic-ed/code/sym_rank.py --sample control
    python3 symplectic-ed/code/sym_place_rank.py
    python3 symplectic-ed/code/sym_place_three.py

## Why the special computation has a stopping point

Use $z$ for the homogenizer and $x,y$ for the first two diagonal coordinates. The degree-six presentation has 3,505 independent slots among the 4,226 products with $z$. Each dependency gives a quintic $q$ with $zq=0$. At $z=1$ it is legitimate to use $q=0$. Multiplying these 721 relations by the first six diagonal coordinates gives a list of 3,643, of which 3,423 come from the preceding degree. There are 220 remaining slots modulo lower degree.

The top multiplications $B_x,B_y$ from degree five are 4,226 by 220. Multiplication by $x$ covers the new slots. Since the component is generated over the eleven invariant variables by low-degree words, commuting $x$ with those variables gives the same surjectivity in every subsequent degree. The pairwise commutator rows have rank 431 in 440 columns and then rank 18 in 18 columns. See [the module argument](SYM_COMPRESS.md) and [the cubic checks](SYM_HIDDEN.md).

For a second calculation, FLINT selects 220 rows $u$ of $B_x$ and forms $L=B_x[u]^{-1}B_y[u]$. The rows indexed by $v$ in $B_y-B_xL$ give a matrix $N$ of rank 211. The nine rows indexed by $t$ in $NL$ complete $N$ to rank 220. This is the pair of matrices used in Lean. Both reductions are detailed in [Section 26 of the paper](symplectic.pdf#page=184).

## Alternative transfer via the degree-six matrix

Let $T$ take all homogeneous degree-six equation multiples in the joint character to their degree-six terms free of $z$. In the 32-coordinate chart, it has 289,492 output coordinates. At the marked sample the external rank lower bound is 287,161. This alternative route would follow from

$$
\dim_{\mathbb C}\operatorname{coker}T_{\mathbb C}\ge 2,331.
$$

A bound in this direction would make the rank constant under specialization. [Stack.nine](lean/SP03/SymRankStack.lean) proves the general transfer by placing one copy of the leading constraint on the inputs of each multiplier. Section 8 explains the concrete matrix and the external coverage check. That construction and its numerical hypotheses have yet to be instantiated in Lean. The modular calculation by itself gives the opposite inequality on the cokernel.

The [one-prime trace proof](SYM_TRACE.md) avoids this additional inequality. [The direct syzygy approach](SYM_SYZ.md) gives an external leading rank calculation up to degree four.

## Declaration of AI assistance

GPT-6 through OpenAI Codex developed the calculation, the accompanying proofs, and this note.
