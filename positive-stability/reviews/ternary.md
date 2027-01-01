# Independent semantic review of the obstruction modulo three

Reviewed 31 December 2026 by a separate Codex AI agent. I wrote some other modules in this project, including the converse sign test in `Symmetry`. I did not write the mod-three argument or its formalization. This is an internal review. It does not establish priority.

**Finding.** I found no mathematical gap in `ternary.tex` or material weakening in the corresponding Lean theorems. The simultaneous conclusion really uses one nonzero real vector, with both inequalities at every coordinate. The assertion for a cubic polynomial concerns a matrix identity. An assertion only about a list of eigenvalues would need to account for Jordan blocks. The result does not settle the unrestricted MF-31.

## Checks of the signed degree argument

1. In `Oriented`, the sign convention is upper minus lower. The insertion operation sends a test on lists to its value on a list with one new first letter. Successive insertions reverse the apparent order of the insertion operators, as required for the formula evaluated on the descending list. Equal cuts contribute zero. Distinct cuts commute on the cell and anticommute on alternating tests. Summing gives a value equal to its own negative, hence zero since 2 is a unit in the field of three elements. The additive test functionals are linear over this prime field. Inserting a fixed initial letter preserves alternation.
2. `TriGrid` has a crucial difference from the parity construction. A zero-width interval is left intact. Counting it three times would lose both endpoint terms in the telescoping calculation. The estimates for small cells include such intervals. For `TriId` the grid and all of its faces have no endpoint at zero. Among three children of a straddling interval only the central child straddles. The induction with a prefix of length k correctly gives zero from earlier cuts and cancellation from later cuts. The positive endpoint in the new direction supplies the positive sign. The list at full dimension has every letter exactly once.
3. In `Oriented.identity` the negative boundary term in the gap disappears on applying the boundary again. In `Oriented.flat` equality to a common bit at the center and the faces suffices at the first step. Higher steps require the cell and its faces. The compact set used by `TriHomotopy` is the product of the time interval and the box, restricted to points with sup norm at least one for the minimum calculation. This is exactly the required boundary. The code uses a coordinate with absolute value at least the positive minimum, sufficient for the common strict sign by the strict continuity estimate. The grid depth is independent of time and of the test. The discrete-valued degree is locally constant and the parameter interval is connected.
4. In `TriPerm` an input cell becomes $c\circ\tau$, a test becomes $l\mapsto w(\tau l)$, and a cut at $i$ on the new cell corresponds to a cut at $\tau(i)$ on the original cell. No permutation of output coordinates is allowed or used. Equivariance of the endpoint would be a different condition. Invariance gives the degree identity for **all** tests. This matters because the summand called `part` in `TriWeight` need not alternate. Only the sum of its three translates needs to alternate. A moved letter has orbit size exactly three. The first hit of the orbit occurs at the same position in the three translates, and exactly one translate marks that position. The orientation product vanishes for repeated letters and is nonzero on a full list. The endpoint degree of the resulting test is three times a single value, zero modulo three, contradicting the initial value.
5. The manuscript uses the interval for the domain of time. The Lean lemma `no_cycle` takes a function continuous for all real times and tests nonvanishing only on the interval. Precomposing with the continuous map $t\mapsto\max(0,\min(t,1))$ identifies the formulations. I checked this extension independently in `perm_interval` below. Writing the dimension as $m+2$ loses no case, since a nonidentity permutation needs at least two coordinates.

## Checks of the matrix argument

* `Triple` uses the range and kernel of $I+R+R^2$, unchanged by dividing by three. The fixed subspace is indeed its range, since every fixed vector is one third of its own image. The cyclic coordinate transform sends $(y,z,x)$ to the original first output acted on by $R$, the second acted on by $R^2$, and the original third output. The sum of the three outputs on the kernel factors gives $3x$. Vanishing then implies $z=-y$ and $R^2y=Ry$, so $y$ is fixed and belongs to the kernel, hence vanishes. Finite dimension gives bijectivity. A trivial coordinate permutation would force $R=I$ by surjectivity. No assumptions of orthogonality, normality or a positive spectrum occur here.
* `CubeRoot` conjugates **both** sides of the homotopy by this linear equivalence. Nonvanishing in the triple follows by taking any nonzero factor. The coordinatewise median stays in the original matrix basis. The negation of the simultaneous conclusion gives a strict matching product with at least one of the two powers, at an index depending on the vector. The median then has the strict sign of the first entry. This rules out a zero for the entire straight-line segment, endpoints included. A witness from the topological contradiction rules out $P$ by its first inequality. Neither assumption of $P$ for the square nor an eigenvalue count is needed.
* `Cubic` uses nonnegative coefficients with positive sum on **each** side, which permits a pure multiple of the identity or of $A$. Sign agreement of $y,Ay$ implies sign agreement of $By,Cy$. Setting $x=Cy$ gives the test for $BC^{-1}$. Commutation is needed for the cube identity. The injectivity concerns the two matrices and does not assert uniqueness of coefficient pairs. At $c=1$ the inverse of $(A+I)^2$ is available. For $0\le c<1$ the polynomial $3t-c(1+t+t^2)$ has value $-c$ at zero and $3(1-c)>0$ at one, giving a root strictly below one. The product used for negative $c$ expands to $A^6-I-(c^2+2c)(A^4-A^2)$, with parameter in $[0,1]$ including both endpoints of $[-2,0]$.
* `CubicSector` tests the spectrum of the complex scalar extension of $A$, with the original sign of the eigenvalue. Real eigenvalues are positive by invertibility of the nonnegative blends. For nonreal $z$, the quadratic gives $|z|=1$ and $2\Re z+c+1=0$. Thus $c<1$. The identity conclusion would exclude the nonreal eigenvalue if $c\ge-2$, so $\Re z>1/2$. The conclusion $\Re z>0$ and $(\Im z)^2<3(\Re z)^2$ is exactly the open sector in the text. No diagonalizability is used.

## Context and scope of the order-three result

[Hershkowitz and Johnson (1986), Section 3 and Remarks 1–2](https://doi.org/10.1016/0024-3795(86)90283-1) singled out the spectrum $1,1,1,\omega,\omega^2$ with $\omega$ a primitive cube root of unity. I checked the closing discussion against [the available author copy](https://www.academia.edu/126708407/Spectra_of_matrices_with_P_matrix_powers). In the real diagonalizable case this spectrum implies $R^3=I$, so `cube_rigidity` immediately excludes $P$. Even without diagonalizability a real matrix with this spectrum whose every positive integer power is $P$ would contradict the order-five result already in this project. To see the role of the Jordan form, the real permutation consisting of a three-cycle and two fixed points has reflected characteristic polynomial $(x^3+1)(x+1)^2$, with all coefficients positive. No real similarity can turn that particular matrix into a $P$-matrix. This argument concerns a similarity class, not just a spectrum.

The order-three conclusion also follows conditionally from the broader PM spectral claim in [Mondal, Sivakumar and Tsatsomeros (2024)](https://doi.org/10.1016/j.laa.2024.07.002). Indeed $R^2=R^{-1}$ would have positive principal minors by Jacobi, and powers repeat. But the fractional-power premise supporting the published chain fails by [Xie (2026), Proposition 3.2 and discussion on p. 7](https://arxiv.org/pdf/2611.00096#page=7). The code here uses no fractional-power assertion. The explicit simultaneous sign witness is stronger than exclusion of $P$. Searches for cube roots, finite order, PM powers, diagonalizable Q-matrices and principal-minor similarity located no earlier direct proof of the full simultaneous statement in the material checked. This is a search result, not a priority certificate.

The real sign argument does not on its own exclude complex similarities to complex $P$-matrices. Nor does it imply that no individual order-three eigenvalue can occur in an arbitrary $P$-matrix. It applies when the entire third power equals the identity. Replacing strict positivity by nonnegativity fails already for the permutation of a three-cycle, all of whose proper nonempty principal minors are zero.

## Independent Lean check

I ran `lake build MF31.CubicSector`. I then checked the source below as a separate file in the project's Lean environment. To reproduce, save this code to a temporary Lean file and run `lake env lean` on that file from the project root. All printed axiom lists contained only `propext`, `Classical.choice` and `Quot.sound`. The unrestricted summation index in the square ensures that it is computed before restricting to a principal set.

```lean
import MF31.CubicSector
open Matrix

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℝ

theorem simultaneous (A : M) (hc : A * A * A = 1) (hn : A ≠ 1) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i,
      x i * (∑ j, A i j * x j) ≤ 0 ∧
      x i * (∑ j, (∑ k, A i k * A k j) * x j) ≤ 0 := by
  exact MF31.opposed_cube A (by rw [pow_succ,sq,hc]) hn

theorem cubic (A : M)
    (h : ∀ s : Finset (Fin n), s.Nonempty →
      0 < (Matrix.of fun i j : s => A i j).det ∧
      0 < (Matrix.of fun i j : s => ∑ k : Fin n, A i k * A k j).det)
    (c : ℝ) (he : A * A * A - 1 + c • (A * A - A) = 0)
    (z : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0)
    (hev : ∀ i, ∑ j : Fin n, (A i j : ℂ) * v j = z * v i) :
    0 < z.re ∧ z.im^2 < 3*z.re^2 := by
  have both : MF31.IsP2 A := ⟨fun s hs => (h s hs).1, fun s hs => (h s hs).2⟩
  have law : MF31.CubicLaw A c := by unfold MF31.CubicLaw; rw [pow_succ,sq,he]
  apply MF31.cubic_sector A both law z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
      Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  exact funext fun i => (hev i).symm

#print axioms simultaneous
#print axioms cubic
#print axioms MF31.Cube.Ternary.no_cycle
#print axioms MF31.cyclic_model
#print axioms MF31.no_invariant_map
#print axioms MF31.cube_rigidity
#print axioms MF31.blend_cube_injective
#print axioms MF31.cubic_rigidity
#print axioms MF31.cubic_rigidity_sq
#print axioms MF31.stable_cubic
theorem perm_interval {d : ℕ} (τ : Equiv.Perm (Fin d)) (hτ : τ^3 = 1) (hn : τ ≠ 1)
    (H : ℝ × (Fin d → ℝ) → (Fin d → ℝ))
    (hc : ContinuousOn H (Set.Icc 0 1 ×ˢ Set.univ))
    (hid : ∀ x, H (0,x) = x) (hs : ∀ x, H (1,x ∘ τ) = H (1,x)) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ x, x ≠ 0 ∧ H (t,x) = 0 := by
  have hd : 2 ≤ d := by
    by_contra! h
    apply hn
    exact Equiv.ext fun i => Fin.ext (by simp; omega)
  obtain ⟨m,rfl⟩ : ∃ m, d = m + 2 := ⟨d-2,by omega⟩
  let f (q : ℝ × (Fin (m+2) → ℝ)) := (max 0 (min q.1 1), q.2)
  have hf : Continuous (H ∘ f) := by
    apply hc.comp_continuous (by unfold f; fun_prop)
    intro x
    exact ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ 1)⟩, Set.mem_univ _⟩
  by_contra! hh
  apply MF31.Cube.Ternary.no_cycle τ hτ hn (H ∘ f) hf
  · intro t ht x hx
    exact hh _ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ 1)⟩ x hx
  · simpa [f] using hid
  · simpa [f] using hs

#print axioms perm_interval
```
