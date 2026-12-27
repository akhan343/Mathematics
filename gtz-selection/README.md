# Volume sampling and real row selection in the GTZ conjecture

**RA-18 remains unresolved in this work.** The project proves upper bounds valid for every rank, reductions and sharp structured cases. It contains no real counterexample and no proof of the unrestricted upper bound.

[Short paper on finite tests](decision.pdf) · [Source](decision.tex) · [Decision audit](AUDIT-DECISION.md) · [Half-rank audit](AUDIT-HALF.md) · [Full manuscript](gtz.pdf) · [LaTeX](gtz.tex) · [Spherical proof audit](AUDIT-SPHERE.md) · [Volume audit](AUDIT-VOLUME.md) · [High-rank audit](AUDIT-LONG.md) · [Contact audit](AUDIT-CONTACT.md) · [Sign audit](AUDIT-SIGNS.md) · [Lean entry point](lean/RA18.lean) · [Statement audit](REPORT.md) · [Research and literature log](RESEARCH.md) · [Proposed catalogue update](RA18-update.md)

## One sequence of square blocks suffices

The [half-rank theorem](lean/RA18/Half.lean) proves that the full real conjecture is equivalent to the following asymptotic assertion.

> For every $\epsilon>0$ there are arbitrarily large $D$ such that every real $2D\times D$ isometry with each row of squared length $1/2$ has a square row basis of squared inverse spectral norm at most $(1+\epsilon)2D$.

An equivalent [reflection test](lean/RA18/Reflection.lean) asks that, at arbitrarily large $D$, every real symmetric orthogonal matrix of order $2D$ with zero diagonal have a principal block of order $D$ whose smallest eigenvalue is at least $-1+1/D$. Neither target condition is proved here.

The [construction](completion.tex) uses two groups of auxiliary variables to prevent choosing individual rows within pairs from circumventing the transfer. A [further written proof](flat_all.tex) shows that even with exactly equal lengths, the worst normalized square tends to the unrestricted supremum along **every** sequence with rank and corank tending to infinity. [Permuting identical blocks](symmetric_blocks.tex) yields a second family of finite real algebraic tests. A [smaller version](inertia.tex) uses one coupling matrix of order $2d$ and at most $6d^2+d+4$ real variables for local rank $d$, with a large discrete disjunction. Another [written equivalence](two_families.tex) couples two families of vectors with weighted identity covariance. See [scope and checks](AUDIT-HALF.md).

## What can be reduced to a finite check?

**Every prescribed rank.** For each $r\ge 1$, the [one-size theorem](lean/RA18/Bound.lean) proves that checking all $n>r$ is equivalent to checking just $N_*(r)$ rows. There is a terminating [Boolean test](lean/RA18/GridTest.lean) with a proved specification `RA18.Height.decision_iff`. The formula for $N_*$ in [the short paper](cutoff.tex) makes even rank three far too large for direct enumeration. We have no proof that the answer is yes at every rank.

At this one size, a failure exists exactly when there is an integer matrix $Z$ with full column rank and at most $r(r+1)/2$ distinct rows, with an integer vector $v_I$ for each $r$-subset satisfying

$$
2v_I^\top (N_* Z_I^\top Z_I - Z^\top Z)v_I \le -N_*^{15}.
$$

All entries of $Z$ and the probes are bounded in absolute value by $N_*^4$. A compact extremal problem and the [polynomial proof](lean/RA18/Cutoff.lean) give the separation needed for integer rounding. The [audit](AUDIT-DECISION.md) distinguishes the fully formal bound from a smaller one proved on paper.

**A different reduction in rank three.** The [chart search](seven.tex) with [symmetry and forced contacts](seven_short.tex) reduces possible failures to 123 systems. [Two eliminations](seven_two.tex) leave five real projective parameters and two short lists of roots. A [further elimination](seven_dixon.tex) bounds the degrees but the resulting systems have not been decided. Coverage uses written proofs and external integer checks.

## Main bounds

Let $b(U)$ be the least squared inverse spectral norm among square row bases. The desired inequality is $b(U)\le n$.

Let $k=\min(r,n-r)$. The following bounds apply to all real isometries in the indicated dimensions.

| Range | Lower bound on $t(r,n)^2$ | Upper bound | Direct Lean statements |
| --- | --- | --- | --- |
| $k\le 2$ | $n$ | $n$ | [t_small](lean/RA18/Simplex.lean) |
| $k=3$ | $n$ | $<200n/183$ | [t_wave](lean/RA18/SpinWave.lean) |
| $4\le k\le7$ | $n$ | $4k(n-k+3)/11$ | [t_refined](lean/RA18/DualEquality.lean) |
| $k\ge8$ | $n$ | $19k(n-k+3)/54$ | [t_long](lean/RA18/Long.lean) |

For $k\ge34$ take the minimum also over the applicable lines among eight [finite moment bounds](flags.tex), each with a minimum rank requirement. In particular for $k\ge5000$ we have $t(r,n)^2\le 33k(n-k+2048)/106$. Thus the limsup of $t(r,n)^2/[r(n-r)]$ as $k\to\infty$ is at most $33/106$. See [FlagsBound](lean/RA18/FlagsBound.lean) and the [variance theorem](flag_variance.tex).

[Repeated simplices](lean/RA18/Simplex.lean) attain the lower bound on the worst case for any positive multiplicities. The upper bound improves the classical $r(n-r)+1$ for every $k\ge3$. Its ratio to $n$ still grows with $k$.

The proof uses a [fourth-moment estimate](fourth.tex), [volume sampling and interlacing](sampling.tex) and [projection onto hyperplanes](descent.tex). The [rank-three proof](spin.tex) reaches weighted mass $183/200$ for the covariance inequality in rank or corank three, allowing zero weights and dependent data. The last improvement uses a geometric argument around equality in the volume estimate. For full column rank with strictly positive weights, the [higher rank](refinement.tex) and [rank eight onward](long.tex) arguments require that after deleting any $r-3$ indices the remaining mass is at most $11/(4r)$ for $r\ge4$ or $54/(19r)$ for $r\ge8$.

## A finite problem and an asymptotic criterion

Set $D_r=r(r+1)/2$ and $C_r=\sup_{n>r}t(r,n)^2/n$. The [finite error estimate](lean/RA18/Asymptotic.lean) gives

$0\le n C_r-t(r,n)^2\le (D_r-1)C_r.$

The numbers $C_r$ are nondecreasing. The [optimal guaranteed mass](lean/RA18/MassLimit.lean) for the weighted covariance problem in rank $r$ equals $1/C_r$. It is the [attained minimum](lean/RA18/Attainment.lean) of the weight sum over isometries with at most $D_r$ rows and nonnegative weights of sum at most one for which no selection strictly dominates the target covariance. The refined [rank-three argument](lean/RA18/SpinWave.lean) proves $C_3<200/183$.

For any sequence along which **both rank and corank tend to infinity**, the normalized square tends to $\sup_r C_r$ in the extended reals. This includes balanced sizes $(2k,k)$. If there is a least failing rank $r_0$, then for all sufficiently large $n$ the failing ranks are exactly $[r_0,n-r_0]$. See [Aspect](lean/RA18/Aspect.lean) and [Dichotomy](lean/RA18/Dichotomy.lean).

[Equal row lengths](lean/RA18/Flat.lean) suffice to test the full conjecture. It even suffices to prove an asymptotic normalized upper bound of one for equal-length frames at sizes $(2m,m-j)$ as $m$ tends to infinity, for every fixed $j>0$. The [unit-vector formulation](lean/RA18/Isotropic.lean) only needs $D_r$ labels with positive weights and identity second moment, in every rank. These changes of formulation may change the rank.

The [diagonal criterion](lean/RA18/Diagonal.lean) gives a second way to state the open problem. The real conjecture holds exactly when $\liminf_{j\to\infty} t(j,j^2)^2/j^2=1$. Any strict failure forces a uniform positive gap above one for every sufficiently large $j$. See [the proof](asymptotic.tex) for a more general statement about tall matrices.

At rank three, a failure would force a six-row weighted minimum with **eight through eleven tight triples**, each of nullity one if the minimum is chosen with the fewest contacts. A tight triple has selected Gram matrix minus target positive semidefinite and singular. The [formal lower bound](lean/RA18/SwitchSubspace.lean) generalizes to $N+2$ contacts in $N$ rows for a minimal weighted obstruction. The [upper bound and simplicity](plucker2nine.tex) use written proofs and external exact sign checks. Failure is also equivalent to [twenty simultaneous strict negative determinants](dualstress-neighbors.tex). See the [four projective configurations](balance.tex) and the separate [joint quadratic form equivalence](lean/RA18/Balance.lean). No claim that the remaining patterns actually occur at a minimum is made.

## Sharp structured results

* At rank three, **all row counts** with $\lvert n\|U_i\|^2-3\rvert\le\epsilon$ for a universal $\epsilon>0$ satisfy the desired threshold. For corank three apply this condition to the complement. In the equal-length case the only equality examples consist of equally repeated tetrahedral lines, up to symmetries. This proof uses written arguments and two separate C++ integer replays. The [Lean reduction](sphere_lean.tex) still has a finite replay hypothesis. See [scope and reproduction](AUDIT-SPHERE.md).
* [Real projective 2-designs in dimension three](lean/RA18/SpinDesign.lean) satisfy the exact threshold by a separate Lean proof. A pair of minimum absolute inner product extends to a suitable triple. [SpinSix](lean/RA18/SpinSix.lean) covers an open neighborhood of the six icosahedral lines with arbitrary weight allocations of total mass one.
* [Series and parallel extensions](series.tex) preserve selection under the stated rescalings and orthogonal complementation. The [Lean construction](lean/RA18/Series.lean) includes all rank-two starts. The [complete deletion criterion](lean/RA18/Complete.lean) holds in all ranks.

## Other results

* The [exchange-distance theorem](radial.tex) bounds the total squared minors at each distance from any basis under a lower bound on the optimal inverse norm. It implies a nuclear norm constraint on the interpolation matrix.
* For every fixed bound $R$ on the smaller of rank and corank, Lean proves an **equivalence** between the original problem in that range and the exclusion of paired weighted obstructions on at most $R(R+1)/2$ rows. A minimal weighted failure yields two complementary configurations. Each admits a positive definite quadratic form taking value one on every row, and each has independent row outer products. Both use the same weights. At $R=3$ the remaining problem concerns pairs of six-row configurations in three dimensions. See [Reduction](lean/RA18/Reduction.lean), [Separation](lean/RA18/Separation.lean) and [Replication](lean/RA18/Replication.lean).
* In rank three, the six rows can be chosen from the original data with new weights. The conjectured bound holds for rows on $Q(x)=1$ whenever $Q$ is homogeneous quadratic and fails to be positive definite. The [eight-row example](lean/RA18/Sharp.lean) attains equality.
* For **every three-column matrix with entries in $\{-1,0,1\}$**, the weighted inequality holds. Lean proves [the chain criterion](lean/RA18/Chains.lean). A separate exact [verifier](experiments/ternary_check.py) checks [the finite certificate](certificates/ternary/flags.json) for all 1,716 supports, including the 49,680 weight orderings left by interpolation. See [counts](logs/ternary.txt).
* For the real block lift $[U\otimes a\ \ I_n\otimes B]$ with a fixed isometry $[a\ B]$ of $m$ rows, we prove $b(\mathrm{child})\le m b(U)+C(a,B)$. This rules out unbounded normalized growth by iterating a fixed such block. The additive term can be dropped when $B$ has one column. The proof uses [a real correlation inequality](lean/RA18/Correlation.lean) and [two local selections](lean/RA18/Block.lean).
* The [uniform tower theorem](lean/RA18/Tower.lean) allows the real block and number of private columns to change at every level with a fixed bound on block sizes. The [canonical realification](lean/RA18/Realified.lean) of Holden's three-phase construction admits complementary selections preserving exactly half of the energy at every depth.
* The conjectured estimate holds when a [globally optimal basis has a signable interpolation matrix](lean/RA18/Exchange.lean), and in rank three under a [sharp condition on five directions](coherence.tex). [MaxVolume](lean/RA18/MaxVolume.lean) gives an equal-length six-row isometry where every maximum-volume triple fails and another triple passes.
* [Direct](lean/RA18/Direct.lean) proves weighted principal pair selection for arbitrary positive contractions of trace two. [Price](price.tex) and [adaptive pivoting](adaptive.tex) give alternative arguments for smaller masses in rank three.
* The weighted selection property is preserved by [joining families along one common row](lean/RA18/Glue.lean). This gives the sharp estimate for repeated planar substitutions when their row budget equals the dimension.
* The [rational obstruction criterion](lean/RA18/Rational.lean) is proved in both directions for all admissible dimensions. Nine integer examples and six near-threshold runs have exact independent checks. All are consistent with the conjecture.

## Reproduce

Run these commands in the parent directory of `gtz-selection`, either in the Mathematics workspace or in the standalone archive. The Lake manifest and toolchain pin the dependencies. On a fresh installation allow network access for Lean and the pinned packages. Fetching the Mathlib cache is optional and avoids rebuilding its dependencies.

```sh
lake exe cache get
lake build
sh gtz-selection/check.sh
```

The full workspace has other default targets. `lake build RA18` builds just this project. Individual passes are also available.

```sh
sh gtz-selection/check.sh lean
sh gtz-selection/check.sh exact
sh gtz-selection/check.sh sphere
sh gtz-selection/check.sh paper
```

* The Lean pass builds the library, scans every imported RA18 declaration, prints theorem types and axiom dependencies, and replays RA18 with `leanchecker`. The [audit](logs/audit.txt) reports the number of declarations and modules checked. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. See the [standalone build](logs/standalone.txt), [theorem dump](logs/axioms.txt) and [supplementary kernel replay record](logs/kernel.txt).
* The exact pass uses Python's standard library. It regenerates all nine individual example certificates and the ternary certificate in memory, compares bytes, verifies 2,189 subsets, checks a complementary interpolation example, attacks the checker with corrupted inputs and checks the six rational enclosures. See [verification](logs/verify.txt), [adversarial results](logs/adversarial.txt), [pair](logs/pair.txt) and [enclosures](logs/rounded.txt).
* The sphere pass needs a C++20 compiler supporting signed 128-bit integers. With `RA18-Sphere.zip` next to this file it checks that archive. Without it, it regenerates the trees and checks them twice. Allow several GB of free temporary space. Set `JOBS=2` to use two workers for the parallel stages of the exact and sphere passes.
* The paper pass uses `latexmk`, pdfLaTeX and AMS-LaTeX, with the packages listed in [gtz.tex](gtz.tex). It reads the included section sources in this directory and writes `gtz.pdf` and `decision.pdf`. The [versions](logs/versions.txt) record the tested platform, compilers, packages and dependency revisions.

The [supplementary replay record](logs/kernel.txt) covers 35 selected modules. The additional full replay in `check.sh lean` can take considerably longer than a cached build. The [exact transcript](logs/exact.txt) combines successful runs in script order.

## Discovery and exact replay

For the two-family experiment run `python3 -B gtz-selection/experiments/exchange_search.py` from the parent directory with the packages in [requirements.txt](requirements.txt). This [numerical experiment](logs/exchange-search.txt) is separate from the exact pass. An [independent rational example](logs/exchange-exact.txt) includes 13 exact ties and six singular choices.

From this directory, the following commands use no numerical packages. The full list is in [check.sh](check.sh). See the [combined output](logs/exact.txt).

```sh
python3 -IB experiments/make.py --check
python3 -IB experiments/verify.py
python3 -B experiments/audit.py
python3 -B experiments/pair.py
python3 -B experiments/rounded.py
python3 -IB experiments/ternary.py --check
python3 -B experiments/ternary_check.py
python3 -IB experiments/critical_coherence.py
python3 -IB experiments/critical_generate.py --check
python3 -IB experiments/price.py
python3 -IB experiments/adaptive_check.py
python3 -IB experiments/bernstein.py
python3 -IB experiments/fourth.py
python3 -IB experiments/fourth.py --relaxed
python3 -IB experiments/fourth.py --quadratic
python3 -IB experiments/fourth.py --shifted
python3 -IB experiments/interval_check.py
python3 -IB experiments/volume_audit.py
python3 -IB experiments/long_audit.py
python3 -IB experiments/descent_check.py
python3 -IB experiments/signcontact.py
python3 -IB experiments/signs_check.py
python3 -IB experiments/compress_check.py
python3 -IB experiments/block2_bounds.py
python3 -IB experiments/seven_audit.py --short
python3 -IB experiments/seven_recheck.py
python3 -IB experiments/seven_dixon.py
python3 -IB experiments/aspect_audit.py
python3 -IB experiments/flat_transfer.py
python3 -IB experiments/half_test.py
python3 -IB experiments/symmetric_blocks.py
python3 -IB experiments/chain_budget.py
```

`experiments/make.py` without `--check` rewrites the example files. `verify.py` also accepts individual paths. The generator uses integer Schur elimination. The standalone verifier uses bit masks, fraction-free determinants of principal minors, and direct vector energies. The additional audit reconstructs the inputs and repeats the endpoint decisions using the verifier's determinant routines. None of these programs supplies an axiom or a premise to Lean.

To select an actual basis on a small rational input, run the following command in this directory.

```sh
python3 -IB experiments/descent_check.py --select certificates/graph126.json
```

The input contains a full-column-rank matrix `A` with $r\ge3$ and optional positive weights `d`, defaulting to $1/n$. Use integers or rational strings. The [output](logs/selection.txt) gives the zero-based deletion order, selected indices and a threshold $s$ such that $A_S^\top A_S\succ sA^\top\operatorname{diag}(d)A$. The implementation enumerates all $r$-sets. It substantiates the proved weaker guarantee. It does not decide which selection has optimal spectral norm.

For a fresh search, use a virtual environment and run the commands below from this directory. Only these discovery steps need NumPy and SciPy. The seven-parameter searches also compile a C++20 shared library. The archived rational outputs can be verified without rerunning a numerical optimizer.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B experiments/search.py --starts 24
.venv/bin/python -B experiments/blocks.py
.venv/bin/python -B experiments/neighbor.py
.venv/bin/python -B experiments/block2_search.py
.venv/bin/python -B experiments/seven_search.py
.venv/bin/python -B experiments/seven_search.py --mass --samples 32768 --starts 48 --iters 200
.venv/bin/python -B experiments/refine.py
.venv/bin/python -B experiments/rounded.py
```

`refine.py` reruns six specified seeds and replaces [logs/binary64.json](logs/binary64.json). Use a copy if preserving the recorded outputs. A different BLAS, compiler or solver may produce different iterates. The replay program checks exact statements about the stored rational entries. It makes no claim about a floating-point optimizer's limit. See [search](logs/search.txt), [scalar blocks](logs/blocks.txt), [several shared coordinates](logs/block2.txt) and [refinement](logs/refine.txt).

## Certificate format

Each top-level JSON file in [certificates](certificates) contains an integer matrix `A` and one pair `[I,v]` per subset in `probes`. Indices start at zero and are strictly increasing. Probes are nonzero integer column vectors. The verifier checks full rank, every determinant and every probe, including on singular subsets.

For `kind=bounds`, the score is $g=n\max_I\min_{x\ne0}\|A_Ix\|^2/\|Ax\|^2$. The `choice` field must satisfy $nA_I^\top A_I-\mathrm{lower}\,A^\top A\succeq0$. Each probe proves $n\|A_Iv\|^2\le\mathrm{upper}\,\|Av\|^2$, strictly when the endpoints differ. Both endpoints are exact rational strings.

For `kind=strict`, every probe must satisfy $n\|A_Iv\|^2<\|Av\|^2$. The generator's `obstruction(A)` returns such a record only if every subset fails. **No supplied file is of this type.** Renaming an equality record fails the adversarial test.

## Distribution and authorship

Run `python3 -IB gtz-selection/bundle.py` from the repository root to produce `gtz-selection/RA18.zip` with a standalone Lake project and checksums. The compact bundle contains regeneration code and the manifest. The optional raw tree archive is separate. No generated dependency directories or credentials are packaged. Nothing has been submitted to an external registry.

GPT-6 through OpenAI Codex generated this research draft, formalization, experiments and checks. No independent human verification is recorded. The manuscript and [report](REPORT.md) mark the boundary between formal theorems, written arguments and computational evidence.
