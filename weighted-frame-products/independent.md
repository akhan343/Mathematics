# Audit of the weighted product, 2026-12-29

This is a second AI-assisted review of nine modules, separate from proof development. The theorem is **partial**. No checked declaration in these modules settles FR-09 for all dimensions or rules out a dimension.

## What the statements establish

* [Basic](FR09/Basic.lean) defines `ExistsETF d` using an actual $d\times 2d$ complex matrix. The Gram diagonal is the squared Euclidean norm of each column. The norm in the off-diagonal condition is the complex modulus. The frame operator is $VV^*=2I_d$. `existsETF_iff` holds for $d\ge1$, including the whole requested range. The conference side uses only Hermiticity, zero diagonal, unit off-diagonal modulus and $C^2=(2d-1)I$. The forward and reverse proofs use the same normalization. `Conference.factor` gives $V^*V=G$ and all frame identities. The characteristic polynomial is $X^d(X-2)^d$.
* [Circulant](FR09/Circulant.lean) proves the equivalence **within the prescribed block form** for admissible sequences on a finite abelian group. With Mathlib's $a_{i-j}$ convention the row inner product at $(i,j)$ is $R_{j-i}$. The opposite convention reverses this shift. The vanishing test is the same. This does not assert that every ETF can be put in that form. Doubling is unconditional for positive dimensions with an ETF.
* [Data](FR09/Data.lean), [Phases](FR09/Phases.lean), and [Product](FR09/Product.lean) spell out the extra inputs. The seed of order $N$ must have a Hermitian monomial involution $M$ that anticommutes with $X$. Since $M^2=I$, the one nonzero per column condition also forces one per row. $T=iXM$ and $M$ have complementary supports. For $A,B$ the commuting Hermitian weights, $(N-1)A^2+B^2=N(q-1)I$ gives $(N-1)+N(q-1)=Nq-1$ in the tensor square. No preservation of the reversing symmetry under this operation is assumed or proved.
* [Paley](FR09/Paley.lean), [Family](FR09/Family.lean), and [Odd](FR09/Odd.lean) supply inputs from finite fields. In the projective involution $x\mapsto a/x$, it is $-a$ that must be nonsquare. In particular the involution may have fixed points. The theorem `product_etf` requires $m\ge2$, both $2m-1$ and $q$ prime powers, $q\equiv3\bmod4$ and $2m<q$. Its conclusion is an ETF in dimension $mq$. The doubled form permits every factor $2^k$, $k\ge0$. `etf133` and `etf413` are closed proofs. The odd-prime-power and Paley seed results are independent of the product theorem's arithmetic restrictions.
* `progression` uses primes $q\equiv59\bmod252$. At $d=7q$, $d\bmod49=21$ and $(2d-1)\bmod9=6$. The residue exclusions and Dirichlet's theorem give arbitrarily large examples passing the specific filters of `OutsideBasicFamilies`. Those filters do not classify every earlier construction or establish priority.
* [Limit](FR09/Limit.lean) proves the obstruction only for weighted pairs. For odd $q>1$ and $N>1$ the trace bound forces $N\le q$. In the presence of a skew core, for even $N>2$ this gives the exact criterion $N<q$. It supplies no obstruction for unrestricted conference matrices.

## Exact entries

I inspected [the generator](exact/product.py) and [its verifier](exact/check.py). The four archived matrices for $d=44,133,135,413$ agreed with regeneration, including the nonprime field orders $9$ and $27$ for $d=135$. The algorithm represents $v=-Ltyu/b$ where $L=N-1$ and $b=u^2>0$. The scalar balance and the signs of the chosen square roots give exactly $v=-\sqrt{1-b}$. Working modulo the four square relations is sufficient even for dependent radicals, since evaluation at the specified square roots preserves all the verified equalities.

I also tested $d=14,21,114,434$ including the boundary $q=N+1$. Corrupting the diagonal, adjoint, modulus, and one conjugate pair triggered four different verifier failures. The generator rejected wrong congruences, small multipliers and composite non-prime-power orders. The JSON files and the Python programs are external to Lean. The general Lean proof needs no exported instance or numerical approximation.

A second calculation evaluated each entry of $C^2$ directly for all four archived matrices. It multiplies ordered entries without conjugation and packs 16 rational coordinates, after clearing denominators, into one integer. The chosen base exceeds twice the maximum possible coordinate magnitude after subtracting the target. Repeated reduction modulo the base proves that the packed integer vanishes only when all coordinates vanish. Every entry passed.

## Verification record

The [replay log](logs/replay.txt) contains commands, outputs and source fingerprints. Lean 4.37.0-rc1 replayed the nine modules with `leanchecker`. The bundled `leanchecker-paranoid` also accepted them, together with the then-built versions of `Endpoint` and `Contraction`. Both runs used the compiled dependency imports. Neither was a fresh rebuild of dependencies. The separate `lean4lean` executable failed to read the compiled file headers, so no proof-checking claim rests on it. All 281 declarations from the nine modules passed the transitive axiom filter allowing only `propext`, `Classical.choice` and `Quot.sound`.

This audit covers the indicated source revisions. It does not audit the analytic certificates or the remaining project modules.

