module
public import RA17.Clifford.Design
public import TauCeti.LinearAlgebra.Matrix.Compound
import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Group.Matrix

/-! Unordered sums of squared minors and the exact radial identity
for all square orthogonal designs, by Cauchy–Binet. -/

@[expose] public section
noncomputable section
namespace RA17.Minors

open Matrix Set.powersetCard

variable {d k p : ℕ}

abbrev Rows (d p : ℕ) := Set.powersetCard (Fin d) p

theorem card_rows : Fintype.card (Rows d p) = d.choose p := by
  simpa [Rows, Nat.card_eq_fintype_card] using Set.powersetCard.card (Fin d) p

/-- Each size-p subset occurs once, in increasing order. -/
def F (p : ℕ) (X : Mat d) : ℝ :=
  ∑ I : Rows d p, ∑ J : Rows d p, (X.compound p I J)^2

private def order (a : Equiv.Perm (Fin p) × Rows d p) : Fin p ↪ Fin d :=
  a.1.toEmbedding.trans (ofFinEmbEquiv.symm a.2).toEmbedding

private theorem order_injective : Function.Injective (order (p := p) (d := d)) := by
  rintro ⟨σ,S⟩ ⟨τ,T⟩ h
  have h' : (ofFinEmbEquiv.symm S) ∘ σ = (ofFinEmbEquiv.symm T) ∘ τ :=
    congrArg (fun f : Fin p ↪ Fin d => (f : Fin p → Fin d)) h
  have he : S = T := by
    have hr := congrArg Set.range h'
    rw [σ.surjective.range_comp, τ.surjective.range_comp] at hr
    apply Subtype.ext
    ext i
    exact (mem_range_ofFinEmbEquiv_symm_iff_mem S i).symm.trans
      ((Set.ext_iff.mp hr i).trans (mem_range_ofFinEmbEquiv_symm_iff_mem T i))
  subst T
  have hστ : σ = τ := by
    apply Equiv.ext; intro i
    exact (ofFinEmbEquiv.symm S).injective (congrFun h' i)
  rw [hστ]

private def orders (d p : ℕ) : Equiv.Perm (Fin p) × Rows d p ≃ (Fin p ↪ Fin d) :=
  Equiv.ofBijective order ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨order_injective, by
      rw [Fintype.card_prod,Fintype.card_perm,card_rows,Fintype.card_embedding_eq,
        Fintype.card_fin,Fintype.card_fin,Nat.descFactorial_eq_factorial_mul_choose]⟩)

private theorem square (X : Mat d) (σ τ : Equiv.Perm (Fin p)) (I J : Rows d p) :
    (X.submatrix (orders d p (σ,I)) (orders d p (τ,J))).det ^ 2 =
    (X.compound p I J)^2 := by
  let Y := X.submatrix (ofFinEmbEquiv.symm I) (ofFinEmbEquiv.symm J)
  rw [Matrix.compound_apply]
  change ((Y.submatrix σ id).submatrix id τ).det ^ 2 = Y.det ^ 2
  rw [Matrix.det_permute', Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h'|h' <;> simp [h,h']

/-- Reordering both rows and columns accounts for a factor of (p!)². -/
theorem multiplicity (X : Mat d) (p : ℕ) :
    minorPower p X = (p.factorial:ℝ)^2 * F p X := by
  unfold minorPower
  rw [← (orders d p).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (orders d p).sum_comp (fun J => (X.submatrix _ J).det ^ 2),
    Fintype.sum_prod_type, square]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  rw [sq, mul_assoc]
  rfl

theorem pos (X : Mat d) : 0 < F (p+1) X ↔ p < X.rank := by
  rw [← minorPower_pos, multiplicity]
  exact (mul_pos_iff_of_pos_left (by positivity : (0:ℝ) < ((p+1).factorial:ℝ)^2)).symm

theorem pencil {ι : Type} (P : (ι → ℝ) →ₗ[ℝ] Mat d) :
    (∀ x, x ≠ 0 → 0 < F (p+1) (P x)) ↔ Function.Injective P ∧
      ∀ X ∈ P.range, X ≠ 0 → p < X.rank := by
  rw [← minorPower_pencil]
  simp only [minorPower_pos,pos]

/-- An exact rational coercivity constant for each orthogonal design. -/
theorem radial (A : Clifford.Design k d) (p : ℕ) (x : Fin k → ℝ) :
    F p (A.pencil x) = (d.choose p : ℝ) * (∑ i, x i^2)^p := by
  have hg := congrArg (fun M : Mat d => M.compound p) (A.gram x)
  rw [Matrix.compound_mul, ← Matrix.compound_transpose, Matrix.compound_smul,
    Matrix.compound_one] at hg
  have hs (J : Rows d p) : (∑ I : Rows d p, ((A.pencil x).compound p I J)^2) =
      (∑ i, x i^2)^p := by
    have he := congrArg (fun M => M J J) hg
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul,mul_one] using he
  unfold F
  rw [Finset.sum_comm]
  simp_rw [hs]
  rw [Finset.sum_const, Finset.card_univ,card_rows,nsmul_eq_mul]

#print axioms multiplicity
#print axioms pos
#print axioms pencil
#print axioms radial


theorem continuous_F (d p : ℕ) : Continuous (F p : Mat d → ℝ) := by
  change Continuous (fun X : Mat d => F p X)
  simp only [F, Matrix.compound_apply]
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    ((continuous_id.matrix_submatrix _ _).matrix_det).pow _

theorem homogeneous (X : Mat d) (p : ℕ) (t : ℝ) :
    F p (t • X) = (t^2)^p * F p X := by
  simp only [F, Matrix.compound_smul,Matrix.smul_apply, smul_eq_mul,mul_pow,
    ← pow_mul,Nat.mul_comm p 2, Finset.mul_sum]

/-- Even for a prescribed real pencil, strict positivity gives a positive
rational margin, and conversely. -/
theorem rational_margin {ι : Type} [Fintype ι] (P : (ι → ℝ) →ₗ[ℝ] Mat d) :
    (∀ x, x ≠ 0 → 0 < F (p+1) (P x)) ↔
    ∃ ε : ℚ, 0 < ε ∧ ∀ x : ι → ℝ, (ε:ℝ) * (∑ i, x i^2)^(p+1) ≤ F (p+1) (P x) := by
  constructor
  · intro h
    let S := {x : ι → ℝ | Box x} ∩ {x | (∑ i, x i^2) = 1}
    have hc : IsCompact S := by
      have hb : IsCompact {x : ι → ℝ | Box x} := by
        simpa [Box,abs_le] using isCompact_pi_infinite
          (s := fun _ : ι => Set.Icc (-1:ℝ) 1) (fun _ => isCompact_Icc)
      exact hb.inter_right (isClosed_eq (by fun_prop) continuous_const)
    have hf : Continuous (fun x => F (p+1) (P x)) :=
      (continuous_F _ _).comp P.continuous_of_finiteDimensional
    have hs : ∀ x ∈ S, 0 < F (p+1) (P x) := by
      rintro x ⟨_,hx⟩
      exact h x (by rintro rfl; simp at hx)
    obtain ⟨b,hb,hl⟩ := hc.exists_forall_le' hf.continuousOn hs
    obtain ⟨ε,hε,hεb⟩ := exists_rat_btwn hb
    refine ⟨ε,Rat.cast_pos.mp hε,fun x => ?_⟩
    by_cases hx : x = 0
    · rw [hx]
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,zero_pow,
        Finset.sum_const_zero, Nat.succ_ne_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨s,hs',hbx,hn⟩ := normalize_to_box x hx
    have hv := hεb.le.trans (hl (s • x) ⟨hbx,hn⟩)
    rw [map_smul, homogeneous] at hv
    have ht := mul_le_mul_of_nonneg_right hv (pow_nonneg (sumSquares_pos _ hx).le (p+1))
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum] at hn
    rw [mul_right_comm _ (F _ _), ← mul_pow, hn,one_pow,one_mul] at ht
    exact ht
  · rintro ⟨ε,hε,h⟩ x hx
    exact lt_of_lt_of_le (mul_pos (Rat.cast_pos.mpr hε) (pow_pos (sumSquares_pos _ hx) _)) (h x)

#print axioms continuous_F
#print axioms homogeneous
#print axioms rational_margin

end RA17.Minors
