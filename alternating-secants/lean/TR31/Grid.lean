module

public import TR31.Propagation
public import Mathlib.Combinatorics.Nullstellensatz

/-!
# Generic secant rank on a finite grid

For each parameter, only tangent columns from the same frame and with
different row and column indices can involve that parameter. Each involves it
at most linearly. Thus the degree of every Jacobian minor in a single parameter
is at most (N - 1) (p - 1), independently of the number of frames.
-/

@[expose] public section
noncomputable section
namespace TR31
open MvPolynomial

section PolynomialMatrix

variable {ι σ τ K : Type} [Field K]

/-- A bound for each nonzero term in the Leibniz expansion gives the same
bound for the determinant. -/
theorem degreeOf_det_of_terms [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial τ K)) (t : τ) (d : ℕ)
    (h : ∀ π : Equiv.Perm ι, (∏ j, M (π j) j) ≠ 0 →
      ∑ j, degreeOf t (M (π j) j) ≤ d) : degreeOf t M.det ≤ d := by
  rw [Matrix.det_apply']
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun π _ => ?_)
  rw [← map_intCast (C : K →+* MvPolynomial τ K)]
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  by_cases hz : (∏ j, M (π j) j) = 0
  · simp [hz]
  exact (degreeOf_prod_le _ _ _).trans (h π hz)

/-- Summing degrees over distinct selected columns bounds the degree of any
minor. A repeated column gives a zero determinant. -/
theorem degreeOf_minor_le [Fintype σ] (M : Matrix ι σ (MvPolynomial τ K))
    (t : τ) (b : σ → ℕ) (h : ∀ i j, degreeOf t (M i j) ≤ b j)
    {r : ℕ} (a : Fin r → ι) (c : Fin r → σ) :
    degreeOf t (M.submatrix a c).det ≤ ∑ j, b j := by
  classical
  by_cases hc : Function.Injective c
  · apply degreeOf_det_of_terms
    intro π _
    refine (Finset.sum_le_sum (fun j _ => h (a (π j)) (c j))).trans ?_
    rw [← Finset.sum_image (f := b) hc.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
  · unfold Function.Injective at hc
    push Not at hc
    obtain ⟨u, v, huv, hne⟩ := hc
    rw [Matrix.det_zero_of_column_eq hne (by simp [huv]), degreeOf_zero]
    omega

/-- The generic rank of a polynomial matrix is attained on any product of
finite sets exceeding the respective column degree sums. -/
theorem exists_rank_grid_eq [Fintype ι] [Fintype σ] [Finite τ]
    (M : Matrix ι σ (MvPolynomial τ K))
    (b : τ → σ → ℕ) (h : ∀ t i j, degreeOf t (M i j) ≤ b t j)
    (S : τ → Finset K) (hS : ∀ t, ∑ j, b t j < (S t).card) :
    ∃ x : τ → K, (∀ t, x t ∈ S t) ∧ (M.map (eval x)).rank =
      (M.map (algebraMap _ (FractionRing (MvPolynomial τ K)))).rank := by
  classical
  let g := algebraMap (MvPolynomial τ K) (FractionRing (MvPolynomial τ K))
  obtain ⟨a, c, hdet⟩ := exists_minor_of_rank (M.map g)
  rw [← g.map_det_submatrix] at hdet
  have hx : ∃ x : τ → K, (∀ t, x t ∈ S t) ∧ eval x (M.submatrix a c).det ≠ 0 := by
    by_contra! he
    have hd := fun t => (degreeOf_minor_le M t (b t) (h t) a c).trans_lt (hS t)
    have hz := eq_zero_of_eval_zero_at_prod_finset _ S hd he
    exact hdet (by rw [hz, map_zero])
  obtain ⟨x, hmem, hx⟩ := hx
  rw [(eval x).map_det_submatrix] at hx
  refine ⟨x, hmem, le_antisymm
    (rank_map_le_of_injective M _ g (IsFractionRing.injective _ _)) ?_⟩
  simpa only [Matrix.rank_of_det_ne_zero hx, Fintype.card_fin] using
    (M.map (eval x)).rank_submatrix_le a c

end PolynomialMatrix

variable {p N s : ℕ}

/-- Indicator of replacement columns in which the variable t can occur. -/
def gridWeight (t c : Param p N s) : ℕ :=
  if c.1 = t.1 then
    if c.2.1 ≠ t.2.1 then
      if c.2.2 ≠ t.2.2 then 1 else 0
    else 0
  else 0

theorem gridWeight_sum (t : Param p N s) :
    ∑ c, gridWeight t c = (N - 1) * (p - 1) := by
  simp only [Param, Fintype.sum_prod_type, gridWeight, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Fintype.sum_ite_eq']
  simp only [← Finset.sum_filter, Finset.filter_ne', Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, mul_one]

/-- A variable occurs only in its original slot. Moreover a nonzero Leibniz
term must use the replacement row in the replacement slot. -/
theorem degreeOf_jacobian_pluckerSum (t : Param p N s) (I : Rows p N)
    (c : Param p N s) :
    degreeOf t (jacobian (pluckerSum p N s) I c) ≤ gridWeight t c := by
  rcases c with ⟨j,k,l⟩
  rw [jacobian_pluckerSum, tangentMatrix, Matrix.of_apply]
  let e := Set.powersetCard.ofFinEmbEquiv.symm I
  let A := (minorMatrix (X : Param p N s → MvPolynomial (Param p N s) ℂ) j I).updateCol l
    (fun a => if e a = k then 1 else 0)
  change degreeOf t A.det ≤ _
  apply degreeOf_det_of_terms
  intro π hπ
  have he : e (π l) = k := by
    have h := Finset.prod_ne_zero_iff.mp hπ l (Finset.mem_univ _)
    by_contra hne
    exact h (by simp [A, hne])
  calc
    ∑ b, degreeOf t (A (π b) b) ≤ ∑ b : Fin p,
        if b = t.2.2 then gridWeight t (j,k,l) else 0 := by
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : b = l
      · simp [A, hb, he]
      have hk : k ≠ e (π b) := fun h => hb (π.injective (e.injective (h.symm.trans he.symm)))
      rw [show A (π b) b = X (j,e (π b),b) from Matrix.updateCol_ne hb, degreeOf_X]
      split
      · next ht =>
          subst t
          simp [gridWeight, Ne.symm hb, hk]
      · exact Nat.zero_le _
    _ = _ := by simp

/-- Uniform individual degree bound for every polynomial Jacobian minor. -/
theorem degreeOf_jacobian_minor (t : Param p N s) {r : ℕ}
    (a : Fin r → Rows p N) (c : Fin r → Param p N s) :
    degreeOf t ((jacobian (pluckerSum p N s)).submatrix a c).det ≤
      (N - 1) * (p - 1) := by
  rw [← gridWeight_sum t]
  exact degreeOf_minor_le _ t _ (degreeOf_jacobian_pluckerSum t) a c

/-- Every product grid with at least (N - 1)(p - 1) + 1 distinct complex
values per variable contains a specialization attaining the generic rank. -/
theorem exists_tangentMatrix_grid_rank_eq (S : Param p N s → Finset ℂ)
    (hS : ∀ t, (N - 1) * (p - 1) < (S t).card) :
    ∃ x : Param p N s → ℂ, (∀ t, x t ∈ S t) ∧
      (tangentMatrix x).rank = secRank p N s := by
  obtain ⟨x, hx, heq⟩ := exists_rank_grid_eq (jacobian (pluckerSum p N s))
    gridWeight degreeOf_jacobian_pluckerSum S (fun t => by rw [gridWeight_sum]; exact hS t)
  refine ⟨x, hx, ?_⟩
  rw [← jacobianAt_pluckerSum]
  exact heq

/-- Coordinates in the integer grid from zero through (N - 1)(p - 1). -/
abbrev GridPoint (p N s : ℕ) :=
  Param p N s → Fin ((N - 1) * (p - 1) + 1)

/-- Natural coordinates suffice, with a uniform bound independent of s. -/
theorem exists_grid_rank_eq (p N s : ℕ) :
    ∃ x : GridPoint p N s, (tangentMatrix (fun t => ((x t).val : ℂ))).rank =
      secRank p N s := by
  let e : Fin ((N - 1) * (p - 1) + 1) ↪ ℂ :=
    ⟨fun i => (i.val : ℂ), Nat.cast_injective.comp Fin.val_injective⟩
  obtain ⟨y, hy, heq⟩ := exists_tangentMatrix_grid_rank_eq
    (fun _ : Param p N s => Finset.univ.map e) (by simp)
  choose x hx using fun t => (Finset.mem_map.mp (hy t)).imp fun _ h => h.2
  have hxy : (fun t => ((x t).val : ℂ)) = y := funext hx
  exact ⟨x, by rw [hxy]; exact heq⟩

/-- Exact finite maximum for every secant rank. The function space in the
supremum has ((N - 1)(p - 1) + 1)^(s N p) elements. -/
theorem secRank_eq_grid_max (p N s : ℕ) :
    secRank p N s = Finset.univ.sup (fun x : GridPoint p N s =>
      (tangentMatrix (fun t => ((x t).val : ℂ))).rank) := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := exists_grid_rank_eq p N s
    exact hx.ge.trans (Finset.le_sup (f := fun y : GridPoint p N s =>
      (tangentMatrix (fun t => ((y t).val : ℂ))).rank) (Finset.mem_univ x))
  · apply Finset.sup_le
    intro x _
    rw [← jacobianAt_pluckerSum]
    exact rank_jacobianAt_le _ _

/-- The finite maximum computes the Krull dimension in the original problem. -/
theorem secantDim_eq_grid_max (p N s : ℕ) :
    secantDim p N s = Finset.univ.sup (fun x : GridPoint p N s =>
      (tangentMatrix (fun t => ((x t).val : ℂ))).rank) := by
  rw [secantDim_eq_secRank, secRank_eq_grid_max]

end TR31
