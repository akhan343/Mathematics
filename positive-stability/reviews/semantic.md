# Semantic and mathematical audit of MF-31

## Current finding, 31 December 2026

The checked implication for arbitrary real matrices has the bound **$n\le6$**. The project also proves all-order restrictions, among them
$$
N(A)=4k,\quad 6k<n\quad(n>0),\qquad
N(A)=N(A_{\hat\imath}),
$$
where $N$ counts eigenvalues with nonpositive real part with algebraic multiplicity. At order seven these leave $k=1$ possible for an unstable matrix. **The project neither proves nor disproves unrestricted MF-31.** I found no hidden extra hypothesis in the theorem through six, and no discrepancy affecting the main mathematical claims in the manuscript sections I examined.

This is a second Codex AI review extending the earlier 28-file review reproduced below. I contributed the original spectral, small-order, homotopy, deletion, rank-two and sharpness modules to that earlier set. Those received review by a different agent. I reviewed the new main proof independently of its authors, using the prior checks for unchanged work, and compared the new results to the manuscript. I checked import coverage and axiom dependencies across the whole project, inspected the main statements and proof routes, and tested potentially fragile mathematical steps. This is neither an external peer review nor a claim to have audited each tactic or all of Mathlib. I did not assess publication priority or certify the numerical search.

### Scope of the executable checks

I reran the following in the project's existing Lean 4.37.0-rc1 environment after checking the import closure from `lean/MF31.lean`. All 101 Lean sources under `lean/` were reachable. All 27 original component modules retained their earlier SHA-256 values. The root import file changed and 73 components were added. The current hashes at the end supersede the earlier list.

```sh
lake env lean Direct.lean
lake env lean Audit.lean
```

* `Direct.lean` passed. It checks the equivalence of the actual conjecture definition to a statement with nonempty finite sets, the same subtype on both matrix axes, and an explicit sum over **all** original indices in each squared entry. The conclusion uses a nonzero complex vector solving $Av=zv$ and demands $0<\Re z$. The theorem `direct_through_six` establishes that statement with the sole additional restriction $n\le6$. The empty order allowed there is harmless. `direct_conjecture` proves an equivalence of formulations, not the quantified assertion.
* `Audit.lean` passed its traversal of 2,533 declarations across 101 modules, allowing only `propext`, `Classical.choice` and `Quot.sound` transitively. The same three appeared in the printed dependency lists of the direct theorems. These were checks against the built modules. Build and library provenance are covered by the project's separate build logs and dependency checks.

### Main proof and attempts to break it

1. **The reflected root count.** Both `Cube.badCount` and `Deletion.countRight` filter a multiset of complex roots, so equal roots are counted repeatedly. For $p_A(x)=\det(xI+A)$ the filter $\Re x\ge0$ is the required closed **left** half-plane for eigenvalues. A positive real zero is excluded by the coefficients, zero by the constant coefficient, and a purely imaginary zero by the square test. In particular the list of roots for $p_{A^2}$ consists of $-z_j^2$ when $z_j$ are the roots of $p_A$, including duplications. The product identity at $-w^2$ has the correct sign in odd as well as even orders. The quantifiers over factorizations in `Angular.matrix_Q_count`, `stable_of_few` and `Cube.four_dvd_count` do not create a vacuity. `Angular.matrix_split` supplies the complete list. The proof of `stability_through_six` discharges the count premise inside the proof, using the two strict principal-minor tests.
2. **Strictness at six.** Each log kernel in the averaged angular proof has absolutely summable integral bounds $2/k^2$ on the series terms. The finite set of exceptional radii cannot destroy strict positivity of the integral. For $\alpha=2\pi/3$ and $0\le t\le\pi/2$, the deficit $2(\alpha-t)_++(\alpha-(\pi-2t))_+$ is at least $\pi$, including at the break $t=\pi/6$. Thus $3N<2n$ is strict. A weak inequality would allow four bad eigenvalues at six. The coefficient assumptions in `Angular.Sharp.family` really are weaker than the principal assumptions. In the displayed construction a diagonal entry is zero. At $r=1$ some coefficients vanish. In degree $3j+2$ the coefficient of $(r-1)^2$ is $\binom{m+1}{2}\binom{m-1}j>0$ for $0\le j<m$, so taking $r$ and $r^2$ sufficiently close to one from above fixes both polynomial tests.
3. **The median and the box.** The sign agreement for each pair among $v,Av,A^2v$ may occur at different indices. To prove nonvanishing, only the pair carrying the two possibly nonzero weights is needed, since $abc=0$. If there is just one nonzero weight choose a pair containing that vector. For the median alone any agreeing pair works. The sign argument occurs in the original coordinates. The similarity used to expose the real invariant plane does not need to preserve the principal minors. The upper coupling block is retained in the normalization. At $z=0$ the weights can all vanish, but then $s=1$. On the prescribed sides $s=0$ and the normalization gives exactly $(u,(1-\|u\|_\infty)z)$. No oddness is required in the interior.
4. **The finite parity obstruction.** I checked the two dimension-sensitive steps against the boundary conditions of `Cube.Witness`. A degenerate interval counts twice in the boundary and three times in trisection over the field of two elements. On the prescribed sides the crossing profile for $f_k$ is needed only for cells of dimension at most $k$. If the first $k$ intervals straddle zero, the tested coordinate is a point with nonzero coordinate. For a tested $z$ direction the center has $u=0$, so the scale factor is one. On the remaining faces the alternating-sign identity counts successful single deletions modulo two. A nonalternating word admitting such a deletion has a neighboring equal pair, with either deletion giving the same result. A word with additional defects contributes nothing. The empty $u$ block leaves only the one contributing $z$ face. The interior argument uses compactness and a common subdivision to obtain a strict sign for one coordinate on each small cell, without continuous tie-breaking of sign bits. Hence `Cube.no_witness` contradicts the witness constructed for one bad pair.
5. **All-order divisibility.** For a real block with one nonreal unstable pair the determinant of its quadratic in the weights can vanish only if $b=2cx$ and $a=c(x^2+y^2)$. On $abc=0$ this forces all three to vanish. For a pair of these blocks the deformation keeps the original upper coupling at $s=0$ and scales it away before inserting the skew off-diagonal blocks. With $J=\mathrm{diag}(1,-\mathrm{sgn}(yy'))$, the two diagonal blocks obey $P_1J=JP_2^{\mathsf T}$ in the second range. Thus $WW^{\mathsf T}=((a-b)^2+(b-2c)^2+w^2)I$ there, for either choice of signs. The simultaneous zero of all three coefficients is required to be nonsingular only at $s\ge1$. A triangular quotient loses exactly two roots per peel even with repeated eigenvalues or Jordan chains. `Cube.four_dvd_badCount` first proves evenness, then excludes $2\bmod 4$ by extending the quotient in groups of two pairs. This avoids inferring diagonalizability or the principal-minor tests for a quotient. `badCount_le_rank` separately uses geometric multiplicity bounded by algebraic multiplicity. Together they prove stability when $\mathrm{rank}(A-rI)\le3$ for a real scalar $r$, without claiming the sharper rank-two angle estimate for rank three.

### Other theorem boundaries and checks

**Deletion, rows and conditional inequalities.** The cofactor identity gives a strict inner product for $iyq$ against $p$ when $y\ne0$. The missing part of $|p|^2$ is also positive by the terms selecting the index from the matrix rather than the diagonal shift. At zero the segment to $(x+1)q$ has positive constant term. The root count descends from the compact set of ordered factorizations and does not require a continuous ordering at a collision. This validates the counts in `count_delete`, `count_mix` and `count_derivative`. For `count_row` one needs $t>0$, $u\ge0$ and **either** $t\le1$ **or** $u=0$. None of these conclusions permits arbitrary repeated deletion or scaling.

In `Conditional.through_all_lt` and `Conditional.through_even_lt`, positive stability accompanies the two principal-minor premises. The first bound applies for $2\le k\le n$, the second for even $k\ge4$ with $k\le n$. The premise of stability is discharged in `through_lt_six`. I checked the recurrence for $c_2c_j-c_1c_{j+1}$ after multiplying the reversed polynomial by $1+ux+vx^2$. The odd-coefficient splice preserves the leading coefficient and can vanish on the axis only when the unchanged parity part vanishes. In the even estimate the complementary part has finitely many zeros since its leading coefficient is the positive trace. This permits the large multiplier after fixing the additive perturbation, giving the strict inequality. The identity for $e_{3,i}$ has a positive $(A^3)_{ii}$ term and gives the claimed strict trace inequality. The distinct `Conditional.rank_one_count` requires $B-A=uv^{\mathsf T}$ and $\det(AB+tI)>0$ for every $t\ge0$. The real determinant identity follows from the affine dependence on the imaginary rank-one term, even without $AB=BA$.

**Order five.** The theorem `Five.dichotomyQ` uses coefficient positivity for both powers. In the stable case $t<2/5$ together with $t^2-3t+1>0$ selects exactly the stated smaller interval. I checked by symbolic expansion the identity for $bc(ad-e)^2$ and the factor formula for the Hurwitz determinant, reducing modulo $z^2-uz+r$ and using $\bar z=u-z$. For the circulant certificate I parsed the 63 word and coefficient pairs from `circulant.tex` and checked equality with `checks/circulant.json`. Running `checks/circulant.py` verified the 126 terms against the Lean expressions and the exact zero polynomial, with the fixed words counted twice. Degree fourteen ensures that the base-fifteen exponent encoding in the alternative calculation is injective after accounting for homogeneity.

**Order seven.** The theorem `seven_constraints` would force exactly four bad eigenvalues, again four in each deletion, and failure of the square condition in each deletion. The angular sum in Lean runs over four indices and is therefore twice the two-pair sum in the text. Taking four selected reflected roots in each polynomial gives $9\pi/7<\theta_1+\theta_2<10\pi/7$. Adding the stable conjugate pair to the selection in the square gives $\phi<\theta_1+\theta_2-8\pi/7$. A real positive remaining eigenvalue has angle zero.

For `SevenGraph.impossible`, the ordered mass is $2e_2$ and its diagonal terms are zero. The bound $6d^2$ gives an anchor of cost strictly less than $d^2$ among seven rows. Diagonal changes of sign make both directions at that anchor positive. The triple determinant then rules out two nonpositive directions on one pair, including a double zero. Every nonpositive direction costs strictly more than $d^2$ in the **unordered** budget of $3d^2$. This leaves five positive rows. Their dependence after subtracting $rI$ gives a left eigenvector supported there. The outside columns force both signs. The smaller sign support has size one or two, so the singleton or pair tests give a trace of at least $r$ on those five rows. This contradicts the trace hypothesis. For `seven_repeated`, the cubic annihilator and **both trace identities** appear explicitly, with $r>0$ and $1\le u<2$. After inversion if necessary, $r\ge1$. If $r\le u$, then $2e_2\le2(u-1)(u-5)\le0$, including $u=1$. The inverse-power formula and the trace-three projection then give the diagonal and rank assumptions. The annihilator has distinct roots and excludes nontrivial Jordan blocks. These constraints do not cover all order-seven spectra or similarities.

**Coordinate symmetries and cubes.** Disjoint column supports permit transfer of the sign test to the restriction, and the intertwining equation holds for the squares as well. In `stability_commuting_involutions` the set of size at most six must meet every orbit. Inconsistent signs kill the corresponding orbit, as required. The order-twelve statement uses the specified involutions and does not apply to arbitrary matrices of that order. For the ternary obstruction, unlike the binary calculation, subdivision keeps each point interval once, and the two possible orders of distinct cuts have opposite signs. The three translates of the marked test agree in sum with the invariant alternating test on lists meeting a moved orbit, with nonzero value on the full list. The conjugating map on three copies of the nonfixed space has trivial kernel because $R^2y=Ry$ forces $y$ fixed. The nonzero vector in `opposed_cube` opposes both $Rx$ and $R^2x$ coordinatewise. The rigidity conclusion uses the sign criterion for a real $P$-matrix. The sector conclusion requires the cubic equation in addition to the two principal-minor tests.

**Complex similarity.** In `ComplexQ.P` each principal determinant must have imaginary part zero and strictly positive real part. The two matrices in the change of basis must be mutual inverses. The example has polynomial $(x^3+1)(x+1)^2$ and zero singleton minors on the three-cycle block. The complement test in the rank-two factorization forces $d_i=\bar a_i$ because $z=\omega-1$ is nonreal. Normalization at a nonzero $a_k$ is legitimate since $\sum_i a_i=z$. In the real off-diagonal branch, opposite weak-sign groups are allowed to include double zeros or be empty. Adding the two resulting bounds gives $0<2+2\Re z=-1$. In the other branch the plane $(u,\bar u)$ provides a real representation with the same subset determinants. The reconstructed rank-two perturbation would attain the forbidden sector boundary at $\omega$. This is an obstruction to similarity of a specific diagonalizable $Q$-matrix, not a counterexample to MF-31 or an assertion about all Jordan structures.

**Numerical witnesses checked exactly.** I independently evaluated the nonempty principal minors of $F,G,U,X,Y,Z,\operatorname{adj}G$ and of each ordinary square with SymPy's Berkowitz method. All were positive, and the reported minima for the displayed tables agreed. I obtained $p_U(2i)=-771+84i$ and $q(2i)=214+166i$, giving zero after the combined change with multipliers $1384/7$ and $2850/7$. For the mixed two-row change to $F$ the translated Hurwitz determinants were $-35450006945427243/16$ and $17186629190182610427/32$. I expanded the bivariate determinant for the two increases applied to $\operatorname{adj}G$ and obtained the indicated four linear coefficients. The signs of $bc-da$ at 113 and 114 were opposite, and $a>b>0$ holds at both endpoints. The reciprocal frequency is $\det G/1296=1679/216$. The reported auxiliary failures for $X,Y,Z$ gave $-2,-5,-8/3111,-12616/273375$ respectively. These failures take place **after** the auxiliary operations.

Other reviews cover the [order-four argument](fourcheck.md), [through-six proof](through-six.md) and [ternary obstruction](ternary.md). The earlier review follows for its detailed independent checks of the original modules. Its file counts and statement of scope describe that earlier version only.

---

## Earlier review of the 28-file version

**Finding on 31 December 2026.** The development proves the implication for every real matrix through order four, and for scalar matrices perturbed by rank at most two in any order. It also proves stability for P²-matrices with a zero pattern covering upper and lower Hessenberg matrices. It proves equivalent stability tests using a single principal deletion or a convex combination of deletion polynomials. Two examples rule out stronger claims about diagonal scaling and repeated deletion. **The unrestricted problem remains unresolved here.** No discrepancy surfaced between those partial claims and the theorem statements.

This is a separate Codex AI review. I examined the 28 local Lean sources identified below, inspected the pinned definitions and theorem types, wrote and checked an independent Lean translation to explicit eigenvectors, and tested the mathematical argument and examples. I reviewed the results before final typesetting. This report covers neither publication priority nor the final manuscript. It supplies no external peer review. I used the project's existing Lean environment and built modules. The project's build records and dependency audit are separate.

## Target and possible changes of meaning

I checked [MF-31](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-31/README.md) at GitHub blob `6d1e6a2c6bd2577795ca5300901965f9f5b96776` and [Hershkowitz and Keller, Question 6.2, p. 122](https://u.math.biu.ac.il/~nkeller/P-matrices.pdf#page=18). The GitHub problem specifies a real matrix. Question 6.3 in the same article asks a different question for Q².

| Lean object | Meaning and scope checked |
|---|---|
| `MF31.Conjecture` | Every positive natural order and every square real matrix of that order, with the sole premise `IsP2`. This is a definition of the target proposition. |
| `IsP` | Each nonempty finite subset of the zero-based labels, including the full set, gives a determinant strictly greater than zero. TauCeti's `Matrix.principalMinor_def` uses the same subtype inclusion for both axes. The optional empty minor is 1. There is no averaging over subsets in this premise. |
| `IsP2` | Both tests hold, the second on the ordinary product. The index contracted in each product entry ranges over all original labels. |
| `Stable` | The complex spectrum after entrywise extension of scalars lies strictly in the right half-plane. The test includes defective eigenvalues. No positive definiteness premise enters. |
| `DStable` | Positive stability after every strictly positive diagonal **left** multiplication. This is a separate strengthening. |

The following independent check was run from the project directory with Lean 4.37.0-rc1. It uses Mathlib's characteristic polynomial and singular-matrix criteria. It also gives a way to test the semantic equivalence again without changing a project source file.

```sh
lake env lean --stdin <<'EOF'
import MF31
open Matrix MF31
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
theorem direct_stability : Stable A ↔
    ∀ z : ℂ, (∃ v : Fin n → ℂ, v ≠ 0 ∧
      (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) → 0 < z.re := by
  apply forall_congr'
  intro z
  refine imp_congr ?_ Iff.rfl
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
      Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
theorem direct_powers : IsP2 A ↔
    ∀ s : Finset (Fin n), s.Nonempty →
      0 < (A.submatrix (Subtype.val : s → Fin n) Subtype.val).det ∧
      0 < (Matrix.of (fun i j : s => ∑ k : Fin n, A i k * A k j)).det := by
  constructor
  · exact fun h s hs => ⟨h.1 s hs, h.2 s hs⟩
  · exact fun h => ⟨fun s hs => (h s hs).1, fun s hs => (h s hs).2⟩
theorem direct_four (B : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ s : Finset (Fin 4), s.Nonempty →
      0 < (B.submatrix (Subtype.val : s → Fin 4) Subtype.val).det ∧
      0 < (Matrix.of (fun i j : s => ∑ k : Fin 4, B i k * B k j)).det)
    (z : ℂ) (v : Fin 4 → ℂ) (hv : v ≠ 0)
    (he : (B.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) : 0 < z.re :=
  (direct_stability B).mp (stability_four B ((direct_powers B).mpr h)) z ⟨v, hv, he⟩
#print axioms direct_four
theorem direct_conjecture : Conjecture ↔
    ∀ (m : ℕ), 0 < m → ∀ B : Matrix (Fin m) (Fin m) ℝ,
    (∀ s : Finset (Fin m), s.Nonempty →
      0 < (B.submatrix (Subtype.val : s → Fin m) Subtype.val).det ∧
      0 < (Matrix.of (fun i j : s => ∑ k : Fin m, B i k * B k j)).det) →
    ∀ (z : ℂ) (v : Fin m → ℂ), v ≠ 0 →
    (B.map (algebraMap ℝ ℂ)) *ᵥ v = z • v → 0 < z.re := by
  constructor
  · exact fun hc m hm B hp z v hv he =>
      (direct_stability B).mp (hc m hm B ((direct_powers B).mpr hp)) z ⟨v, hv, he⟩
  · intro hc m hm B hp
    apply (direct_stability B).mpr
    rintro z ⟨v, hv, he⟩
    exact hc m hm B ((direct_powers B).mp hp) z v hv he
#print axioms direct_conjecture
EOF
```

This succeeded. The first result with an explicit eigenvector proves the statement at order four. The final result proves an equivalence only. It leaves the truth value of the general statement open. Both axiom prints listed only `propext`, `Classical.choice`, and `Quot.sound`. The same list appeared in my checks of `stability_through_four`, `stable_iff_delete`, `stable_iff_mix`, `stable_iff_delete_local`, `stable_stair_aux`, `stable_stair`, `stable_hessenberg`, `sector_single`, `sector_double`, `Sharp.sharp_P`, `Sharp.sharp_P2`, `d_small`, `Examples.failure_D`, and `Examples.two_delete`. A separate source search found no proof placeholders or local axiom declarations in the 28 files. The finite case splits in the generated examples use kernel reduction and arithmetic lemmas.

## Mathematical stress tests

### Spectrum and deletion

In `Spectral.lean` the sign convention is $p(z)=\det(zI+A)$. A bad eigenvalue $\lambda$ gives a root $z=-\lambda$ with $\Re z\ge0$. Positivity of coefficients comes from the principal-minor expansion for $-A$, with both parity factors canceled and the empty determinant contributing the leading 1. Let $B$ be a single deletion and $q(z)=\det(zI+B)$. Checking the diagonal cofactor identity by multiplying shifted matrices gives

$$
\Re\{iyq(iy)\overline{p(iy)}\}
=y^2\det((y^2I+A^2)[\widehat i,\widehat i]).
$$

The adjugate formulation avoids a division by a possibly zero determinant. For $y\ne0$ the right side is positive by expansion using the principal minors of $A^2$. The same inner product against $(1+iy)q(iy)$ equals $y^2|q(iy)|^2>0$. The common separator survives affine interpolation. At zero, $\det A$ and $\det B$ are both positive by the first P condition. Monicity prevents degree loss and the uniform root bound prevents roots escaping to infinity. I checked that the Houlberg excerpt's open-and-closed argument allows repeated roots. Its test concerns existence of a root in the closed right half-plane, and the resulting `stable_iff_delete` preserves the truth value of stability for **every choice of one index**. It does not certify equality of root counts. Iterating would require verifying the hypotheses afresh. In particular the method never substitutes $B^2$ for $(A^2)[\widehat i,\widehat i]$.

### Local square condition and Hessenberg patterns

For a selected index $i$, `stable_iff_delete_local` assumes that $A$ is P and $(A^2)[\widehat i,\widehat i]$ is P. The latter condition suffices to apply positivity of the shifted determinant on the right side of the cofactor identity above. At frequency zero only $A$ and its principal deletion enter. This proves the equivalence with a weaker hypothesis on the square for that particular deletion.

I checked the index ranges in `stable_stair_aux` using zero-based labels $0,\ldots,m+1$. Let $B$ keep labels $0,\ldots,m$ and let $C$ keep labels $0,\ldots,m-1$. The inductive premise requires that $A$ is P and $A^2$ restricted to $B$'s labels is P. For $i,j<m$ the difference $(A^2)_{ij}-(B^2)_{ij}=A_{i,m+1}A_{m+1,j}$ vanishes by `Stair`, since $i+1,j+1<m+1$. Thus $B^2$ restricted to $C$'s labels is P by restriction. There is no equality being asserted on the entire label set of $B$. The zero pattern and P condition on $B$ follow by restriction. This permits induction, joined to local deletion at the last label. It includes $m=0$, where the next required restriction is empty. Order one reduces to the empty spectrum. The general `stable_stair` also handles order zero.

As a falsification test I found an upper Hessenberg matrix for which a stronger inductive premise would fail. Let

$$
A=\begin{pmatrix}2&1&3\\-2&1&2\\0&1&3\end{pmatrix}.
$$

In order of size and then lexicographic order, exact integer evaluation gives the seven principal minors $(2,1,3,4,6,1,2)$ and for the square $(2,1,11,38,56,3,4)$. Yet the leading two-by-two block $B$ has $B^2=\left(\begin{smallmatrix}2&3\\-6&-1\end{smallmatrix}\right)$. Its leading singleton passes the propagated square test despite the negative entry on the other diagonal. This illustrative computation is separate from the Lean proof.

The public import of `MF31.Hessenberg` includes `stable_hessenberg`, the upper Hessenberg case in the given order. The general zero pattern allows a different choice of vanishing row or column segment at each label. There are no Toeplitz, GKK, or spectral ordering assumptions. I also tested this interpretation independently in Lean. The following check verifies the equivalent zero pattern and the lower Hessenberg case.

```sh
lake env lean --stdin <<'EOF'
import MF31
open MF31
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
theorem stair_sides : Stair A ↔ ∀ k : Fin n,
    (∀ i, i.val+1 < k.val → A i k = 0) ∨
    (∀ j, j.val+1 < k.val → A k j = 0) := by
  constructor
  · intro h k
    by_cases hl : ∀ i : Fin n, i.val+1 < k.val → A i k = 0
    · exact Or.inl hl
    right
    push Not at hl
    obtain ⟨i,hi,hne⟩ := hl
    exact fun j hj => (mul_eq_zero.mp (h i j k hi hj)).resolve_left hne
  · intro h i j k hi hj
    rcases h k with hc | hr
    · rw [hc i hi, zero_mul]
    · rw [hr j hj, mul_zero]
theorem lower_hess (hp : IsP2 A)
    (h : ∀ i j : Fin n, i.val+1 < j.val → A i j = 0) : Stable A :=
  stable_stair A hp ((stair_sides A).mpr fun k => Or.inl fun i hi => h i k hi)
#print axioms stair_sides
#print axioms lower_hess
EOF
```

### Weighted deletion polynomials

The public import of `MF31.Mixtures` exposes `mix` and `stable_iff_mix`. I inspected both declarations through `import MF31`. For order $m=n+1$, write $q_i(z)=\det(zI+A[\widehat i,\widehat i])$ and $Q=\sum_i w_i q_i$. Lean proves $A$ is positively stable if and only if $Q$ is Hurwitz for **each fixed choice** of real weights $w_i\ge0$ with $\sum_i w_i=1$, assuming $A$ is P². This is a combination of polynomials. There is no conclusion about taking the characteristic polynomial of a combination of matrices.

I checked the cases of zero weights, one supported index, and $m=1$. The sum is monic of degree $m-1$, even for the constant polynomial in order one. At least one weight is positive. Hence $Q(0)>0$ and for $y\ne0$ the real part of $iyQ(iy)\overline{p(iy)}$ is strictly positive by linearity in the real weights. This rules out cancellation on the imaginary axis and supplies the same separator for $p$ and $(z+1)Q$ as above. The proof uses the established homotopy argument and requires no convexity assumption on the Hurwitz region.

The **derivative specialization is a conventional corollary**. By multilinearity in the columns of $zI+A$, the coefficient of $h$ in $p(z+h)$ is the sum obtained by replacing each column in turn by its coordinate vector. Expansion along that column gives the corresponding diagonal cofactor with positive sign. Thus $p'=\sum_i q_i$ and uniform weights yield $Q=p'/m$. Multiplying by $m>0$ leaves the roots unchanged. I checked the sum independently for the order-five example, obtaining $5z^4+420z^3+10041z^2+42556z+39269$. The formal theorem certifies the weighted equivalence. The derivative identity itself is outside these Lean files.

### Order four

For the independent quartic route, write $p=z^4+az^3+bz^2+cz+d$ and $q=z^3+uz^2+vz+w$. If $p$ has a closed right-half-plane root, strict coefficient positivity rules out a nonnegative real root. Factoring the conjugate pair gives $abc-c^2-a^2d\le0$ without a simplicity assumption. At $t=y^2=c/a$, the cofactor expression divided by $t$ equals $(t-v)(t^2-bt+d)>0$ with the second factor nonnegative. Hence $c>av$. Testing again at $t=v>0$ forces $w>uv$. This yields the strict triangle inequality on **each** triple. The formal proof reindexes arbitrary ordered triples by a permutation of a deletion.

I tested the orientation cases for omitted possibilities. Use a nonincreasing order of the diagonal entries to label vertices, breaking ties arbitrarily. For each of four triples one may choose a larger directed product, giving 16 combinations. The code below found ten combinations with a cyclic star and six with a shared directed edge whose endpoints have the required diagonal comparisons. The winner relation permits ties. All selected triangle products exceed the positive diagonal product, making divisions by these winners safe. In the opposite-direction test the two selected products force both directed entries of the common edge to be nonzero. Positivity of the square minor then contradicts the sign from the cross-minor factorization if their product is positive. In the shared-direction test the corrected estimate in `Edges.lean` uses both diagonal comparisons and bounds the normalized expression below by $bL+aR\ge(a+b)LR$ for $0<L,R\le1$. The argument covers vanishing reverse entries as well.

```python
from itertools import combinations, permutations, product
from collections import Counter
labels=range(4)
out=Counter()
for bits in product(range(2),repeat=4):
    W=set()
    for (i,j,k),b in zip(combinations(labels,3),bits):
        if b: j,k=k,j
        W.update([(i,j,k),(j,k,i),(k,i,j)])
    tuples=list(permutations(labels))
    neg={frozenset((i,j)) for i,j,k,l in tuples if (i,j,k) in W and (j,i,l) in W}
    star=any({(i,j,k),(i,k,l),(i,l,j)}<=W for i,j,k,l in tuples)
    same=any({(i,j,k),(i,j,l)}<=W and i<k and j<l and
        {frozenset((i,k)),frozenset((j,l))}<=neg for i,j,k,l in tuples)
    out[star,same]+=1
    assert star or same
print(out)
```

The only matrix hypothesis of `stability_four` is `IsP2`. The theorem `stability_through_four` incorporates the known smaller orders, including a harmless vacuous order zero. No prescribed spectrum, sign symmetry, or condition on normality is required.

### Scalar plus rank at most two

I checked the transition from the conditional reductions in `Rank.lean` to the unconditional sector theorems in `Obstruction.lean`. The scalar $r$ is real, and rank is ordinary matrix rank of $A-rI$. If $r\le0$, positivity of $\det(A-rI)$ forces order at most two and permits replacing $r$ by 1. With positive $r$, the rectangular factorization and Sylvester identity also accommodate smaller ranks and the empty subset. For a prospective forbidden nonreal eigenvalue $x+iy$, the compression has determinant $d=(r-x)^2+y^2>0$. The normalization $a=r(r-x)/d,\ D=r^2/d$ gives $0<a<1$, $a^2\le D\le a$ and $3(a-D)^2\ge D-a^2$. Complementation replaces $(a,D)$ by $(1-a,D+1-2a)$ while preserving the complete subset test. This justifies the restriction $a\le1/2$.

The proof of `Arc.cut_bound` discharges the auxiliary bound. Merging preserves all needed tests because every union of groups is an original subset. Minimizing the sum of norms of the negative coordinates is legitimate on a closed bounded sublevel set since each positive-coordinate norm is no larger. When a negative coordinate vanishes the other coordinate also vanishes. The zero terms are handled separately in the norm and polar estimates. The mixed moment vanishes by an explicit two-coordinate isometry. In the arc argument the pair weights use geodesic distance, covering wrapping arcs, coincident angles and the diagonal. In particular the envelope includes the case $x=1,\ v<1$ where the factor $v-x$ is negative. Nonpositive Fourier coefficients multiply sums of squares. The integrated subset inequality stays strict even when the scalar threshold is an equality.

For an extra arithmetic check put $R=2as-B$. The residual $R-a^2-3(a-R)^2$ is concave in $a$ on each constant row. The Python check below found both endpoint values nonnegative in all four rows, with equality at $a=1/2$ in the last row. The last assertion checks the constant slack needed in the variable row using the formal proof's upper bounds for $\sqrt a$ and $\pi^2$. The separate pointwise trigonometric estimates are proved in `ArcShort.lean` and `ArcLong.lean` with exact real constants.

```python
from fractions import Fraction as F
for left,right,s,B in [('0.025','0.07','0.14','0.0045'),('0.07','0.10','0.19','0.0115'),
                       ('0.1','0.28','0.32','0.037'),('0.28','0.5','0.44','8/75')]:
    left,right,s,B=map(F,[left,right,s,B])
    for a in [left,right]:
        R=2*a*s-B
        gap=R-a*a-3*(a-R)**2
        assert gap>=0
        print(s,a,gap)
assert 4*F('0.1582')+F('9.88')/27<=1
```

In `sector_single` a P-matrix in this class satisfies $3x^2<y^2$ whenever $x\le0$, equivalent to exclusion of the closed forbidden sector $|\arg z|\ge 2\pi/3$ and of zero. For P² the factorization $A^2-r^2I=(A-rI)(A+rI)$ permits a second application to $z^2$. The result `sector_double` gives $x>0$ and $y^2<3x^2$. The rank restriction remains necessary as a premise of these theorems. In `Sharp.lean` the order-three witnesses have first rows $(t,1,0)$ and $(t+2,2,-1)$. Their nonreal modes have coordinates $(t-1/2,\sqrt3/2)$ and $(t+3/2,3\sqrt3/2)$. The ratio $y^2/x^2$ approaches 3 from above and below respectively. Lean certifies the quantified $\varepsilon$ statements together with the correct power conditions and rank bounds. Sharpness here is uniform over the class by witnesses of order three.

### Scaling and exact examples

In order three write $a=\operatorname{tr}A$, $b=\operatorname{tr}\operatorname{adj}A$, $c=\det A$ and $m_i=(\operatorname{adj}A)_{ii}$. The square diagonal gives $b<a(a-A_{ii})$. The square cofactor gives $b m_i>c(a-A_{ii})$. All needed divisors are positive, so $c<a m_i$. Averaging gives $c<\sum_i A_{ii}m_i$. Both sides scale by exactly $\prod_i d_i$ under positive row scaling, yielding the strict cubic Hurwitz inequality for the scaled matrix. The proof never requires the scaled matrix to satisfy the square condition. Together with the smaller orders in `d_small`, `Examples.failure_D` gives minimal failure dimension four for the D-stability strengthening.

I parsed the literal integer matrices from `Examples.lean` and checked the squares, all 122 nonempty principal determinants and the signs of the leading Hurwitz determinants for the three stable matrices independently using SymPy's Berkowitz method. The minima listed for each power are in increasing order of minor size.

| Matrix | Minima for $A$ | Minima for $A^2$ |
|---|---|---|
| four | 27, 54, 1458, 78219 | 18, 2457, 15309, 6118211961 |
| five | 3, 12, 216, 1104, 10074 | 18, 694, 834858, 3149460, 101485476 |
| omitThird | 3, 12, 216, 2142 | 63, 3339, 1260468, 4588164 |

The polynomial $\det(zI+M)$ for the scaled order-four matrix has descending coefficients $(1,112216,3589389,117392796,3754512000)$. Its third Hurwitz determinant changes from $-7935507109846512$ to $6209748109070070084$ after replacing $M$ by $M+I$. The leading order-three block of the order-five matrix gives $(1,13,54,798)$ and the second determinant changes from $-96$ to $462$. The formal proofs use these changes to find shifts in $(0,1)$ and construct nonreal roots explicitly at the shifted imaginary frequency. Negating the original root gives an actual eigenvalue with **strictly negative** real part. The signs concern the scaled matrix and the twice-deleted block only. Both original matrices satisfy MF-31's conclusion.

The one-deletion argument proving stability of the order-five matrix uses deletion of zero-based label 2, giving `omitThird`. The unstable block keeps labels 0, 1, 2, so it comes from deleting 3 and 4. I verified that all five order-four deletions have positive Hurwitz determinants and that precisely the deletion of label 2 passes the full square test. This gives a concrete check on the obstruction to iterating deletion.

The independent arithmetic check used Python 3.15.2 with SymPy 1.14.0 from the project directory.

```python
import re,itertools,sympy as s
text=open("lean/MF31/Examples.lean").read()
def read(key):
    src=text.split("def "+key+" :")[1].split("!![")[1].split("]")[0]
    return s.Matrix([[int(x) for x in r.split(",")] for r in src.split(";")])
def minors(A,k):
    return [A.extract(J,J).det(method="berkowitz") for J in itertools.combinations(range(A.rows),k)]
def hurwitz(A):
    c=(-A).charpoly().all_coeffs()
    T=s.Matrix(A.rows,A.rows,lambda i,j:c[1+2*j-i] if 0<=1+2*j-i<len(c) else 0)
    return c,[T[:k,:k].det(method="berkowitz") for k in range(1,A.rows+1)]
four,five,omit=map(read,["four","five","omitThird"])
assert five.extract([0,1,3,4],[0,1,3,4])==omit
for key in ["four","five","omitThird"]:
    A=read(key)
    assert A*A==read(key+"Sq")
    for T in (A,A*A):
        mins=[min(minors(T,k)) for k in range(1,T.rows+1)]
        print(key,mins)
        assert min(mins)>0
    assert min(hurwitz(A)[1])>0
    print("p, Delta",hurwitz(A))
for A in [s.diag(1,4,3,4000)*four,five[:3,:3]]:
    print("target",hurwitz(A))
    print("squared diagonal",(A*A).diagonal())
    x=s.Symbol("x")
    print("shifted",hurwitz(A+s.eye(A.rows))[1][-2])
for i in range(5):
    ids=[j for j in range(5) if j!=i]
    A=five.extract(ids,ids)
    assert min(hurwitz(A)[1])>0
    print(i, [min(minors(A*A,j)) for j in range(1,5)])
```

## Source identification for the current review

SHA-256 digests below are relative to the project root. The pinned library revisions inspected were TauCeti `e0e414ce57522ba17560057ad0d7f2edab91bf0c` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Relevant definitions are in TauCeti's `LinearAlgebra/Matrix/Minor.lean` and Mathlib's `LinearAlgebra/Matrix/Charpoly/Eigs.lean` and `LinearAlgebra/Matrix/ToLinearEquiv.lean`.

```text
05e16536a5203ab33a45f2761df89061588dd849bb506f4819fdfb352032ce4b  lean/MF31/AngleGap.lean
e5585b98593247b9e3567c6e395849331dfddd603cfa80d1a23d356fb28f3ea5  lean/MF31/Angular.lean
8424ba5ffe06c62f4ffdb1458511a5c8c17a7129b122240dd3aa5c936682ed64  lean/MF31/AngularSharp.lean
be0289ed4597e49a41e226cd2cf1c3e9c43b1ec9a6268b864c4d76eb2520127f  lean/MF31/ArcBounds.lean
92a220c738e35b9990b83628290bea3f7051353a80658aca799fad470a3507a7  lean/MF31/ArcIntegral.lean
d7d1d70efde3a2580d7e4ccf73f38ba9ae357c9a38430e1b2fda63baa2eee80d  lean/MF31/ArcLong.lean
1f504b97586f1566d9b1972732a28772b7485bd4ad5a65391b457ac9e115f11a  lean/MF31/ArcShort.lean
e7ea91cae3ba9a6fbc8686c5bea2d537adc2ae3d414364a487d0f4bc45352911  lean/MF31/Balance.lean
d52bb0f32ec2c631684f39ad263010747dc5f635f7503ecf7e9f45763fffcdb1  lean/MF31/Cells.lean
5bcbf72975504667d5ec46885bbcb9b0b0347b8929da49dc71e375e3ae8bd966  lean/MF31/CircBase.lean
073a0e2644a5eb8ba2f4f964750a397c7d65cb37a59b6a15416ce236f86c965b  lean/MF31/CircCert.lean
5fb4b36674f042ebee05918d7ad2cda8698b6c660546e0bf53de5cea8c819d2e  lean/MF31/CircCheck.lean
6c11f0c0cccbefe6e20d4058508fe82bc2bf6f81b31b044eb0d0170b06da08d8  lean/MF31/CircMat.lean
146467ea71f2bca2422f4da752edae827d02e8911c6dbb5af27aa27fe6b9fe97  lean/MF31/ComplexQ.lean
7ba081cd9c4f23d42c710b8ec52368414a55a763686b3e94b95ef64abfadb259  lean/MF31/Conditional.lean
4c12d1c352187eb45159839f7b991e18f2ba3ef1b769a403175a83e5b1164295  lean/MF31/ConditionalTrace.lean
36380c065b32761f9cf662a8fb9d101b6b09cec8f72dedc9d40743cb83621228  lean/MF31/CountDelete.lean
a6826c50767ed0ad1962991665fc53b789be5d8ce8322582efe1c8f5fa091b77  lean/MF31/CountPath.lean
25f49363ce4dcab7f124df6453156276816bd03be31921cc92737f30f6ec527b  lean/MF31/CountRow.lean
a0a620ebb8305c5395f9dea52950272123a177a72c503e946049f9330a64f10f  lean/MF31/CubeRoot.lean
ff69e4c48995c6b8092bb0622b1eb5c99281df5e040cd9c8c5ed5c5b0c9df24b  lean/MF31/Cubic.lean
83c2b9135e4eed059fe41c0bff14e082a560ab67443974d4f7c9f2479cb4fe55  lean/MF31/CubicSector.lean
c982c1f0a0aa6971e3983c4d81b14fb2ba2b95fbf8c3da4bfc37d6796e343426  lean/MF31/Cycle.lean
0f6335827a4c2dc3b82dddcc9fefdb5d5af362af08723e1883f788558ab408d4  lean/MF31/Defs.lean
3b1d3ceee9376c7cb55d21964a800ff65a72b61e3d77ebcc60f1dc4c60da9323  lean/MF31/Deletion.lean
fb51408e168a91a73ef9d318bd14c53ca3dc2fd459c58e668c4b7cec5592f242  lean/MF31/Derivative.lean
3148ea3d8b03ceb1183e64f06af678934c5cb0d55ff330a9d0928ea14c50630e  lean/MF31/Domain.lean
ff73bfe9fe5b21c4234f0db839cec8449ac38c0bc9043e8e95859db956403535  lean/MF31/Double.lean
d01e88ed8bca1ab26a5dd133021ada24a79f5e88243cb5865c49c2a6ede742d2  lean/MF31/Dsmall.lean
3212e060f0a5d97197cae718e58d040ee316efbef4d98bddc2d8b38c3ff15d0a  lean/MF31/Edges.lean
1edba7d99bb209db5f85f2b30570474c6ffdd0372c22c2e278f5b71b595a3476  lean/MF31/EvenCoeff.lean
e90e850b3408bf8d668613dd6256c2ae6e19a565578b4ab6dec022e2f4f1050f  lean/MF31/EvenConditional.lean
37918a375f057987e82c31a47052139433e5bdc232f69f45fa120426239ea68a  lean/MF31/Examples.lean
7472932ccbd138ed8de9821e1a18fa24fefb095f3f45a220f0f653f9511b9244  lean/MF31/ExtDef.lean
2949411c080a3c50f6c7fcdb77f532e73cfe63a36f35a67c5b9bccaf3d480f16  lean/MF31/ExtOps.lean
cbc5cdfa5bbe9b44602d1575c67e5f3ce572e727c641a364c00fb6028ac99953  lean/MF31/Extended.lean
9687ff7f7e1e83188a14985bce857a941eb03494797f70f0a89892e0d828e226  lean/MF31/Fine.lean
850e4924568ac287019c41bbe9974930df7ca20433f341f54df588a0071a9571  lean/MF31/FiveBlock.lean
05c0d84d63bcc51351cf45b92e8b91d30da5800dd081ee22447bb67061dfba00  lean/MF31/FiveGap.lean
c9224dc844e26f3abb266643770fb67f80465f31e5d3e082d7909987703493ab  lean/MF31/FivePairs.lean
e506c5edf02569ba6f3c7e60993c1305b34463014cf6db0a3980ae935d38d60f  lean/MF31/FiveRows.lean
2f275bb57ee13c48430ed1340ba96afc1c5b5bdd36bd09dff0086617b49e317a  lean/MF31/Flags.lean
092a47352cd407f57cae141d6ad9d8437c64e257f104318166f6ae95ac0f3d0a  lean/MF31/Form.lean
309a76436096e11672359dc91fd249b713f01fe9f9435707e8c98217b15bdb41  lean/MF31/Four.lean
615028a8cf08dcae6368ffac38ad87e64087d2cb22b254207ccf0e354c9a4369  lean/MF31/Frame.lean
346960420aa05cbf463b577ecc0f4f3ab3e3b27440a7e2ec4b5cf446b197889b  lean/MF31/GenBlock.lean
c9498b07f2da1cee5b54e7e8b1d7bf3e43bc4a3ae347b9ed934db073eb8ce910  lean/MF31/GenDomain.lean
70c7663159964f7db92a324f044f377fcaf80d3e15c76ece836bd04f6b04df6b  lean/MF31/GenReduction.lean
1865a63dcdd021e2751150e78446179bc6b3eeb7390ac0fa347d939068174602  lean/MF31/GenWeights.lean
e59f68dd3c9bba36943d7e3c880fc99165d6fac294b78c86ab7891ac2c89f3b6  lean/MF31/Grid.lean
5c765db7c626fdf7b6e5ff5982c7753cd1c805a025c066cdc303c3d022e7587e  lean/MF31/Hessenberg.lean
66a721264bdcd102a7536b90347f599b213c2450730b0f59adbbe67248a9cd4f  lean/MF31/Homotopy.lean
9a949845e2bc803ae82972627be930df9144ab5d6388e5993f37b1618df71dc0  lean/MF31/Local.lean
2c9803098010b7a9a0d365bf518bdf89d73a67ecb55f24d00c2ae722f395e5c9  lean/MF31/Median.lean
859874fa986ba5b1fa424efc89021e0887082b16a2fa482fab73c944f831393c  lean/MF31/Merge.lean
aa33c4a8996d8e452cf65f9ee272c6cc86ca8ea0bf759ca81b6824cb6bcf9b4b  lean/MF31/Mixed.lean
459bf468dd2ddac57a713984802a9d55433e4329c30b839a4f2d6e0673c0cbb7  lean/MF31/Mixtures.lean
6d50dadfffc439385cfceaf376fecf0e84a7f98f38e60e5ac2aee6c39ebcee6b  lean/MF31/Moments.lean
0123325e4cd896becd1011bc5ed205b074ac99fb15d2f24b9d8661b487a798bb  lean/MF31/Obstruction.lean
6fe1a42b658457b00d6816a6dd57fea6a3194189567e110ce002f6bfc60021ab  lean/MF31/OddCoeff.lean
918ed2fcc976307ac24d50832bef340ec140e08963e0ae1e078d64001eecce7b  lean/MF31/Orient.lean
8bba751eca5f5ac0c09e47c8e9ab7d79b132ce37465cf5f20163fc892878ef71  lean/MF31/Oriented.lean
60042a28279f59e22cbfd1dd415859a99f9ce748b359fdeb39c3e83754524512  lean/MF31/PairPeel.lean
1ba087b7aeec5c4c985f39642b6ed63ccb395abd6ba4e89510caeb94df84e868  lean/MF31/Parity.lean
6d5eff8b19bf84d84291a26fc224418523994607ecb0d42b667241b919421506  lean/MF31/Profile.lean
888d3452b86cb38f8a6f5151437ac30c3001d6117a7949d43a539d8d0306acd5  lean/MF31/Quadratic.lean
16ce6f81105fb678cbcf84db78f3086fedae7a729b74d61138fc0fa5be2d9033  lean/MF31/Quaternion.lean
5522a8c94ff387ae3a9704b1cb2dbc83e22499aa1e662ba4833f10442b500c79  lean/MF31/Rank.lean
cf4120cb8361a79e663fefd229b5ca88cd351461f236255c51509667c7c75239  lean/MF31/RankOnePair.lean
f0d2c1c3af5cfc01def3ad656b6cd7348bd6446490d757721a29322a141322e0  lean/MF31/RankThree.lean
f0a377fcb444e8a7f42360778d653cf138df8f69ab074718bf45ab78f037f51e  lean/MF31/RayBound.lean
abba60f88e13c18736f4c9e1af65f1e778a12072ebdad5fb61264c17de89166d  lean/MF31/Reduction.lean
8139f571d116449a52cf3fb77d8bfc94708d26c516d52fc7c5e8343c6b9f79f5  lean/MF31/RootCount.lean
c94853178e0acc8f1a871a1f5ba7b432981c9481e2204d1532134a4af0ffcc97  lean/MF31/Row.lean
6d60802c41e8ce8a2485205a8c70831ebe7c7eaea644106329fcaf96ff01ccdf  lean/MF31/RowExample.lean
060c72662b4c2d3b09c2c59a54b888b5dda14fdba976ebab701f7cb1a5eaf04b  lean/MF31/Scaling.lean
eaac507f1c206280bfa53d4f41dfedcf14396960676a4065d1051cfd8a3f0b89  lean/MF31/Seven.lean
60da94f24b8aa5a45e8da530b7d53db1a7efc6802e86ac6ea947d78655a27aa7  lean/MF31/SevenGraph.lean
89c558f72a4b072b52d520dc89e622965430b154e96ca1e8cc3c06dd8fd98aa3  lean/MF31/SevenRepeated.lean
100f0e3c7aefb2ad080a3da8f03a859a5ab136b403c5d72dc8c446855d5fee90  lean/MF31/Sharp.lean
d073fc1f19005cddb6316851b010a07fd5ee889f0171b7814c497b008a16d492  lean/MF31/Shift.lean
7364a9de3492879645c0ae61b2f512650081b40a3ed00a2c656f606b54ab4c8f  lean/MF31/Side.lean
2d9407efabde89e900725b631352e8ad7b21c0156533c4dcd44f04020234dbd3  lean/MF31/Signs.lean
39f56407c037bb8492d3cd41f5322625b784e6a068c4211d4c468d035843a4b2  lean/MF31/SixBlock.lean
7438d974f0b44e296ef50a1d5e93669eb9f65074e12390c92300d9b58317c21d  lean/MF31/Small.lean
354e63aed0185775d41b3038ff451e8002dd5f4bcbb6f77b710cf0fe935d10db  lean/MF31/Spectral.lean
ec382f37680f88cb532b404b0e8a510519bed84f107f2762dc2ed11d62ed90b1  lean/MF31/Symmetry.lean
237c1416295ee3c14f6578be0bb0559492851841e01ce9d31fabc804e37b2908  lean/MF31/SymmetryFamily.lean
bb606834ce2700f1891d52c0392940ca8d3648e5bff9a4150a96edbb342f2b19  lean/MF31/ThroughSix.lean
7cdb7eec95666b74d1950f68f2f53a31d1794d98b2c49e148c3c2f290647957e  lean/MF31/Transform.lean
0fc2919b94c28c91fe8a8bfb6d20577ccf3a1203dcc5f1f4e77ad8194229299e  lean/MF31/TriGrid.lean
37365ade1939fd2a399f41a20f99e0a8c85dda24afcab4bb56e95e34b0278ead  lean/MF31/TriHomotopy.lean
ddb2af50f7aed4e5c509f2fe36f4e34b70049795137bb4294a04723d01739227  lean/MF31/TriId.lean
0b02ec3b8b650c9c1aa04c56c817bb51ee97be034dc8b473fc11bd3791048132  lean/MF31/TriPerm.lean
27ff0d573ba7c0358a02aa2eb67275fe7e2da7b16c27783b657b6747f4c62a10  lean/MF31/TriWeight.lean
18521a8822150228f2d57874d96bebac2dee496a09609eaf7ee8dc20a197b809  lean/MF31/Triple.lean
336596766eea5b7d39dcec2de1bbf80cacb921cd5a11706426125a3069979c82  lean/MF31/TwoDelete.lean
6204f086be5333191006ef1a060c1c3c9b0d7ca386895de67d17c01864dd43ac  lean/MF31/TwoIncreasing.lean
5f60aee167c1309b524de665f5d426528864e84663cfd729a9b37b6ed94309e3  lean/MF31/TwoRows.lean
601dd6046037eb9eaed830983433593dc1d519b90a4f8accfbd8030bd4d9a6da  lean/MF31/Weights.lean
c8979e2528e1de2b8879be4689123f0a9d2386e8bd9114173b5a7deb1094a29b  lean/MF31.lean
```

## Packaging addendum from the lead agent

The independent review above covers the 101-module snapshot, including the entire through-six argument. The following later modules received build and axiom checks. These additional hashes document the delivered sources and do not extend the independent review. The final root module adds imports and leaves the main theorem intact.

```
6cdfe2c91ed8825f8cea5f7580e0bc672d62d04ac4d5c30b8e547b4c1e6a11b1  lean/MF31/AffineMedian.lean
9ad07036af1e28c01ff23635e0039f1d45670f80b75932c294847ca341f0c771  lean/MF31/Correction.lean
fe44c952c479d3730d87c1b1c2f550030646cbf223571882cbb6e74ce4a28f7e  lean/MF31/EightAlgebra.lean
bdf32e005762f0098e666cdbe1d24e1fa19f1c571e36a7bdb96dcc56c14712b5  lean/MF31/Phase.lean
a75c3b0ea9a3b654eb09280d6e07bd64ccc5c233db4e56df6e67dd05e1fcd0c9  lean/MF31/RouthStep.lean
2be7fcc32bc81f698a47d59b83158e2d8ed1e1cd79e2655f6ab3e336902e8286  lean/MF31/Septic.lean
af2df2982931874246d7c51ce97128438d465154485d7a8e549542666e723694  lean/MF31/SevenAllPairs.lean
f025637800cdb80196bcc9b8bb8c3a12876d85f5030245c1a33d543fd7704696  lean/MF31/SevenBalance.lean
d923046794e38669c2e93b2059a5490fe5ea1fa9fe935f8cea37834e80881d98  lean/MF31/SevenBudget.lean
9815b4b499a2a33f0c08c05cef1f10decba8cebc95d3a3001ae26981c811084d  lean/MF31/SevenCharge.lean
311d0291c609ed007adf091740141b6867683e8ec026662f49bfdec57654f650  lean/MF31/SevenCoeffs.lean
22abf7225a2cec25239019fe20299a15c5edf57c9eefd13ffb14b6f50f067708  lean/MF31/SevenCover.lean
010a277b526c8cdab0dc7dd041afaa98e6d9be5f2aec760ca42fcd04b84d7e11  lean/MF31/SevenCriterion.lean
44eb6024290f97a82a6f128bd802812f7c191aec68ec6c3e39c58b724f392552  lean/MF31/SevenCubic.lean
278e60e887c3c4b9e87b944f7561ee3f38774dfdb3acee97f688a6bc5e3a614c  lean/MF31/SevenFive.lean
f79bfb124f7a641a2e76316bc1990614fcdadd0b76705eb66c7359b63a78cdc1  lean/MF31/SevenParameters.lean
19a26583ac98d750cf03366f03111601b6b758f842148e70ab205ffd25cb1351  lean/MF31/SevenRatio.lean
c62b3893cd9fb196435113e19009da15a8635fdd8a59bba7ea8dfa25e8b77c23  lean/MF31/SevenSquare.lean
a39b95a7759aed7b414d1bc70dca63c4399b2692adeb524c9c7089e43ee17d4d  lean/MF31/SevenSwitch.lean
cb8bcbafe702236ba9d5ba4d0ba4f88aa8bf72b75f1f77eadfe1a4944518bf5c  lean/MF31/SevenTrace.lean
146486c921c237bcc47d14d21e426dfecfcfe144951767bd607721171aaa78f8  lean/MF31/Support.lean
6b4ebb7b811b4a4b35da0f9079f206b657c766ffb5187d2baab94825661818d3  lean/MF31.lean
```
