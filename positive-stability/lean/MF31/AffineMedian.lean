module

public import MF31.Parity
public import MF31.Median
import all MF31.Median

/-! # Three pairwise sign constraints with affine offsets -/
@[expose] public section
namespace MF31
open Matrix Median Cube
noncomputable section
variable {n : ℕ}
local notation "V" => Fin n → ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ

namespace Affine
private def vec (p : Point n) : V := p ∘ Fin.castAdd 2
private def tail (p : Point n) : Fin 2 → ℝ := p ∘ Fin.natAdd n

private def mid (A B : M) (p q : V) (z : Point n) (i : Fin n) : ℝ :=
  med (vec z i) ((A *ᵥ vec z) i - height z * p i) ((B *ᵥ vec z) i - height z * q i)

private def output (A B : M) (p q : V) (z : Point n) : Point n :=
  Fin.append ((1-‖tail z‖) • mid A B p q z + ‖tail z‖ • vec z) (height z • tail z)

private theorem cont (A B : M) (p q : V) : Continuous (output A B p q) := by
  have hc : Continuous (height (m:=n)) := continuous_height
  have ht : Continuous (tail (n:=n)) := by unfold tail; fun_prop
  have hv : Continuous (vec (n:=n)) := by unfold vec; fun_prop
  have hm : Continuous (mid A B p q) := by
    apply continuous_pi
    intro i
    simp only [mid,med,Matrix.mulVec,dotProduct]
    fun_prop
  apply continuous_pi
  intro i
  induction i using Fin.addCases <;> simp only [output, Fin.append_left, Fin.append_right] <;> fun_prop

private theorem front (A B : M) (p q : V) (z : Point n) (h : height z = 0) :
    output A B p q (rev z) = -output A B p q z := by
  have hv : vec (rev z) = -vec z := by
    funext i
    simp [vec,rev]
  have ht : tail (rev z) = tail z := by
    funext i
    simp [tail,rev]
  have hn (u v w : ℝ) : med (-u) (-v) (-w) = -med u v w := by
    unfold med
    simp only [min_def,max_def]
    grind
  have hm : mid A B p q (rev z) = -mid A B p q z := by
    funext i
    simp [mid,hv,height_rev,h,Matrix.mulVec_neg,hn]
  funext i
  induction i using Fin.addCases <;> simp [output,ht,hv,height_rev,h,hm,add_comm]

private theorem side (A B : M) (p q : V) (z : Point n) (hz : z ∈ box)
    (hh : ∃ i : Fin (n+2), n ≤ i.val ∧ |z i| = 1) (i : Fin (n+2)) :
    output A B p q z i = if i.val < n then z i else height z * z i := by
  have ht : ‖tail z‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨hz.1 _,hz.2 _⟩
    · obtain ⟨j,hj,he⟩ := hh
      induction j using Fin.addCases with
      | left j => simp at hj; omega
      | right j =>
        rw [←he,← Real.norm_eq_abs]
        exact norm_le_pi_norm (tail z) j
  induction i using Fin.addCases <;> simp only [output,ht] <;> simp [vec,tail]


private theorem point (A B : M) (h : IsP A) (p q : V) :
    ∃ z : Point n, height z ≠ 0 ∧ mid A B p q z = 0 := by
  obtain ⟨z,hz,he⟩ : ∃ z ∈ box, output A B p q z = 0 := by
    by_contra! he
    exact no_witness (F := output A B p q)
      ⟨(cont A B p q).continuousOn,he,
        fun z hz hb => front A B p q z (height_eq_zero z hz hb),side A B p q⟩
  have he₁ (i : Fin n) :
      (1-‖tail z‖) * mid A B p q z i + ‖tail z‖ * vec z i = 0 := by
    simpa [output] using congrFun he (Fin.castAdd 2 i)
  have hh : height z ≠ 0 := by
    intro hh
    have hv : vec z ≠ 0 := by
      intro hv
      have h1 := height_eq_one z fun i hi => congrFun hv ⟨i.val,hi⟩
      linarith
    obtain ⟨i,hi⟩ := h.sign _ hv
    have hu : ‖tail z‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨hz.1 _,hz.2 _⟩
    apply Median.edge_ne (a:=1) (b:=0) (w:=(B *ᵥ vec z) i)
      zero_le_one le_rfl (by norm_num)
      (show 1-‖tail z‖ ∈ Set.Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr hu,sub_le_self _ (norm_nonneg _)⟩) hi
    simpa [mid,hh,add_comm] using he₁ i
  have ht : tail z = 0 := by
    funext j
    have h0 : height z * tail z j = 0 := by simpa [output] using congrFun he (Fin.natAdd n j)
    exact (mul_eq_zero.mp h0).resolve_left hh
  exact ⟨z,hh,funext fun i => by simpa [ht] using he₁ i⟩

private theorem opposite {a b c : ℝ} (e : med a b c = 0) :
    a*b ≤ 0 ∧ b*c ≤ 0 ∧ a*c ≤ 0 := by
  unfold med at e
  have f (x y : ℝ) (h : ¬ 0 < x*y) := le_of_not_gt h
  refine ⟨f _ _ ?_,f _ _ ?_,f _ _ ?_⟩ <;> intro h <;>
    rcases mul_pos_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    simp only [min_def,max_def] at e <;> grind


theorem signs (A B : M) (h : IsP A) (p q : V) :
    ∃ x : V, let y := A *ᵥ x - p
             let z := B *ᵥ x - q
             ∀ i, x i * y i ≤ 0 ∧ y i * z i ≤ 0 ∧ x i * z i ≤ 0 := by
  obtain ⟨z,hh,he⟩ := point A B h p q
  refine ⟨(height z)⁻¹ • vec z, fun i => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := opposite (show med (vec z i) ((A *ᵥ vec z) i - height z * p i)
    ((B *ᵥ vec z) i - height z * q i) = 0 from congrFun he i)
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Matrix.mulVec_smul]
  have scale (a b : ℝ) : (height z)⁻¹ * a - b = (height z)⁻¹ * (a-height z*b) := by
    field_simp
  have ok (a b : ℝ) (hab : a*b ≤ 0) : (height z)⁻¹*a*((height z)⁻¹*b) ≤ 0 := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (height z)⁻¹) hab]
  rw [scale _ (p i),scale _ (q i)]
  exact ⟨ok _ _ h₁,ok _ _ h₂,ok _ _ h₃⟩

end Affine

theorem median_path (A B : M) (h : IsP A) (p q : V) :
    ∃ x : V, let y := A *ᵥ x - p
             let z := B *ᵥ y - q
             ∀ i, x i * y i ≤ 0 ∧ y i * z i ≤ 0 ∧ x i * z i ≤ 0 := by
  simpa only [Matrix.mulVec_sub, sub_sub, Matrix.mulVec_mulVec] using
    Affine.signs A (B*A) h p (B *ᵥ p + q)
end
end MF31
#print axioms MF31.median_path

