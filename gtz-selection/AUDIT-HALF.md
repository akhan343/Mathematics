# Half-rank transfer and the limits of the verification

The original question remains open here. This audit concerns an **equivalence** between the original GTZ assertion and a restricted asymptotic assertion. All of the work described here is AI-generated. The second implementations and proof reviews do not constitute human verification.

## Exact statement

Write $b(U)$ for the best squared inverse spectral norm. For $C>0$ the following are equivalent.

1. $b(U)\le Cn$ for every real isometry of every admissible size.
2. At arbitrarily large $D$, every $2D\times D$ real isometry with squared row lengths $1/2$ satisfies $b(W)\le 2CD$.
3. For each $\epsilon>0$, at arbitrarily large $D$ the conclusion of 2 holds with $C+\epsilon$ in place of $C$.

The middle condition uses the exact constant. The final condition permits the sequence to depend on the tolerance. Neither says it suffices to check a single small balanced size.

* [HalfDefs](lean/RA18/HalfDefs.lean) uses `FlatAt D B` with bound $2B$. In [Half](lean/RA18/Half.lean), `exact_iff` and `sharp_iff` pass $B=CD$ and $B=(C+\epsilon)D$, respectively. `Uniform.Wins` selects an injection and tests every real vector with Euclidean sums of squares. The quantifier `∃ᶠ` at `atTop` on the naturals means arbitrarily large. `dichotomy` proves the strict eventual gap on failure.
* [Reflection](lean/RA18/Reflection.lean) uses $R^\top=R$, $R^2=I$ and $R_{ii}=0$. These imply that $(I+R)/2$ is a real symmetric projection with trace $D$ and diagonal $1/2$. `Projector.factor` supplies the frame. The selected PSD test $D(I+R_{S,S})-I\succeq0$ includes the equality case. The equivalence at $C=1$ uses the second condition above.
* The [theorem dump](logs/axioms.txt) includes the definitions and axiom dependencies. There are no numerical premises in the equivalences.

## Checking the transfer

1. [Seed](lean/RA18/HalfSeed.lean) repeats the original frame, with label groups carrying exactly the same total squared length. The upper bound on a repeated leverage is $1/(NL)$, with no equal-length or positive-leverage premise on the parent. The auxiliary isometry repeats the identity, requiring $k\mid N$.
2. [Isometry](lean/RA18/HalfIso.lean) gives the three families in [the construction](completion.tex). The first input is in the kernel of the transpose of the repeated frame. Its coordinates have squared functional norms $1-c_i^2$. Each observation includes the factor $1/\sqrt2$. In the extracted inequality this cancels the factor two in `FlatAt`. This is a spectral bound, with no replacement of a matrix operator norm by its Frobenius norm.
3. For an arbitrary selection the [cardinality identity](lean/RA18/HalfCancel.lean) counts labels with zero, one and two chosen signs. All pairs can be split. When fewer than $k$ labels are missing, [small](lean/RA18/HalfSmall.lean) gives a nonzero auxiliary vector. A free group permits a coordinate vector. Otherwise the selected equations control the $y$ energy by the $z$ energy. Cancellation followed by projection costs at most $2\delta^4/\alpha^2$ of the input energy in the unscaled observations. The [strict comparison](lean/RA18/HalfPass.lean) rules out that case.
4. [Large](lean/RA18/HalfLarge.lean) injects the space of missed coordinates into the $k$ parent columns. There are at most $k$ such coordinates. In the equality case the transpose comparison transfers the bound to the missing square block. Singular choices cannot pass a positive lower bound. The contribution of an extra copy in the selection is controlled by its leverage.
5. [Padding](lean/RA18/HalfPad.lean) adds a rank-one pair. Any passing selection must take at least one new row, leaving at most the original number of columns. [Scale](lean/RA18/HalfScale.lean) rounds down to a whole number of blocks and bounds the cost on the original frame by
   $L^{-1}+C(n+3/L)(1+3/L)$.
   For each fixed $L$, arbitrarily large good sizes suffice to reach this bound. Closedness for the fixed parent justifies the limit in $L$. The argument also works when the unrestricted supremum is infinite, through separate comparisons at each finite $C$.

## Independent exact checks

Run the following in `gtz-selection` with Python 3 and no third-party libraries.

```sh
python3 -IB experiments/half_test.py
python3 -IB experiments/symmetric_blocks.py
python3 -IB experiments/chain_budget.py
```

* [Half transfer](logs/half-test.txt) constructs the rational projection without choosing a kernel basis. It checks idempotence, diagonal, trace, pair distances, ranks and spectral inequalities. It examines 12,870 subsets at $D=8$ with $L=1$ as an auxiliary test and 2,704,156 at $D=12$ with $L=2$ using 75,228 symmetry representatives. Larger cases are sampled. The parent examples have no GTZ violation. An alternative sign on a single selected row is allowed throughout.
* [Block symmetry](logs/symmetric-blocks.txt) compares direct integer tests with the decomposition into group means and zero-sum inputs. The latter avoids irrational square roots by using the common input value in each group and the multiplicity-weighted quadratic forms. All 14,718 selections agreed. An initial third test input had incorrect local squared row lengths. The isometry and diagonal checks rejected it. The corrected local squared numerators are $5,5,13,13$ and $17,17,1,1$ over 18, with multiplicities two and one in the projection average. The same script checks a rounding majorant in 21,875 instances.
* [Chain budgets](logs/chain-budget.txt) check the row totals and squared coefficients in 54 near-reciprocal and six low-proportion examples by rational arithmetic. This does not check the analytic asymptotic estimates.

## Written results beyond the formal theorem

[Completion](completion.tex) also treats pair distances and bounded difference rank. The latter argument uses compactness of finite moment data, a rank obstruction and sign averaging. [A sharper pairing theorem](pair_threshold.tex) uses asymptotic singular-vector estimates. These claims are separate from the formal equivalence.

The [symmetric block proof](symmetric_blocks.tex) retains all local types, including those using fewer or more than half the local rows. A positive floor forces the total local dimension deficit to be at most the input dimension of a block. Only large square types can be rounded. The difference of the two mean operators is bounded by $4\|v'-v\|$, which is compared to the singular-value floor before squaring. The real parameter $t$ is used only in the semialgebraic sentence. The passage to large integers invokes quantifier elimination. No general sentence was evaluated.

The [rational-proportion proof](rational_flat.tex) uses a simplex in place of two signs. The [arbitrary-sequence proof](flat_all.tex) tracks the left and right weights separately under complementation and grouping. In checking this proof we verified that a partial group contributes an exceptional label, the integer total of remaining energies exactly accounts for the unassigned rows, and the sparse solutions in the terminal chains remain available after the bounded number of cross-chain constraints. The small-proportion choices precede the dimension reductions. The near-reciprocal choices can depend on the bounded discrepancy afterwards. Both extensions are conventional arguments.


### Further checks on the written results

* In the [inertia calculation](inertia.tex) the two types of elimination differ by exactly $d$ positive and $d$ negative directions. A zero eigenvalue in the coupled matrix fails the strict test. The parameter $\lambda$ is chosen strictly below the target, avoiding local eigenvalues. The [independent program](experiments/symmetric_inertia.py) verifies the formula, counts signs in characteristic polynomials, and compares strict positivity for every subset. The [results](logs/symmetric-inertia.txt) include 2,508 profile checks, 31,284 selection tests and 19 instances of equality at the smallest eigenvalue.
* The [explicit difference-rank bound](paired_rank.tex) uses positive weights after discarding zero rows. Gaussian integration is used to bound a real maximum over signs. The [strict pairing proof](pair_strict.tex) needs positive bias in the scalar projected equation. These proofs have no Lean verification.
* In the [two-family equivalence](two_families.tex), invertibility of the selected graph submatrix forces distinct source labels on both sides. A single subsequence works for every test vector. In the converse the bound for the transpose forces the first group to span. In the conditional higher-dimensional pairing argument $RU=U$ is exact, avoiding multiplication of an approximation error by an unbounded $\sqrt D\,\Sigma$. The general mixed test has not been decided.

