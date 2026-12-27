module
public import RA18.RadialCount
@[expose] public section
/-! Rigidity of the radial determinant profile around any nonsingular basis. -/
open Matrix Finset
noncomputable section
namespace RA18.Radial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n r : ℕ}

theorem generating (A : Frame ι r) (B : Finset ι) (hB : Volume.realGram A B = 1)
    (z : ℝ) :
    (1 + z • Volume.realGram A (univ \ B)).det =
      ∑ S ∈ powersetCard r univ, z ^ (S \ B).card * weight A S := by
  let d (i : ι) := if i ∈ univ \ B then z else 1
  have he : 1 + z • Volume.realGram A (univ \ B) =
      ∑ i ∈ univ, d i • vecMulVec (A i) (A i) := by
    rw [← sum_sdiff (subset_univ B),← hB,add_comm,Volume.realGram,
      Volume.realGram,Finset.smul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i hi =>
        by rw [show d i = z from ite_eq_left hi]
    · exact Finset.sum_congr rfl fun i hi =>
        by rw [show d i = 1 from ite_eq_right (by simp [hi]),one_smul]
  rw [he,Volume.det_gram_sum]
  apply sum_congr rfl
  intro S hS
  have hd : ∏ i ∈ S, d i = z ^ (S \ B).card := by
    have hset : S ∩ (univ \ B) = S \ B := by ext i; simp
    unfold d
    rw [prod_ite_mem S (univ \ B) (fun _ => z),hset,prod_const]
  rw [hd,weight,Volume.gram_det_eq A S (mem_powersetCard.mp hS).2]

lemma coefficient (A : Frame ι r) (B : Finset ι) (hB : Volume.realGram A B = 1)
    (z : ℝ) (hz : 0 ≤ z) (j : ℕ) :
    mass A B j * z^j ≤ (1 + z • Volume.realGram A (univ \ B)).det := by
  rw [generating A B hB,mass,Finset.sum_mul]
  apply sum_le_sum
  intro S _
  by_cases h : (S \ B).card = j
  · simp [shell,h,mul_comm]
  simp only [shell,h,ite_false,zero_mul]
  exact mul_nonneg (pow_nonneg hz _) (weight_nn _ _)

def outsideGram (U : Frame (Fin n) r) (e : Fin r ↪ Fin n) :=
  Volume.realGram (U * (rows U e)⁻¹) (univ \ univ.map e)

lemma outsideGram_psd (U : Frame (Fin n) r) (e : Fin r ↪ Fin n) :
    (outsideGram U e).PosSemidef := Volume.gram_psd _ _

private lemma convert_loss (U : Frame (Fin n) r) (ho : ortho U)
    (e : Fin r ↪ Fin n) (D : ℝ)
    (hbad : ∀ f : Fin r ↪ Fin n, (rows U f).det ≠ 0 →
      ∃ y, y ≠ 0 ∧ (D+1) * (y ⬝ᵥ y) ≤
        ((rows U f)⁻¹ *ᵥ y) ⬝ᵥ ((rows U f)⁻¹ *ᵥ y)) :
    Loss (U * (rows U e)⁻¹) D := by
  let A := U * (rows U e)⁻¹
  intro f hf
  have he : rows A f = rows U f * (rows U e)⁻¹ := rfl
  have hu : (rows U f).det ≠ 0 := by
    intro h
    apply hf
    change (rows A f).det = 0
    rw [he,det_mul,h,zero_mul]
  have h1 : U * (rows U f)⁻¹ * rows A f = A := by
    rw [he,Matrix.mul_assoc,← Matrix.mul_assoc (rows U f)⁻¹,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu),Matrix.one_mul]
  have h2 : A * (rows A f)⁻¹ = U * (rows U f)⁻¹ := by
    calc
      _ = (U * (rows U f)⁻¹ * rows A f) * (rows A f)⁻¹ := by rw [h1]
      _ = _ := by
        rw [Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hf),Matrix.mul_one]
  obtain ⟨y,hy,h⟩ := hbad f hu
  refine ⟨y,hy,?_⟩
  change _ ≤ (A *ᵥ ((rows A f)⁻¹ *ᵥ y)) ⬝ᵥ (A *ᵥ ((rows A f)⁻¹ *ᵥ y))
  rw [mulVec_mulVec,h2,← mulVec_mulVec,norm_eq ho]
  exact h

/-- A lower bound on every squared inverse norm forces the determinant of
the regularized interpolation Gram matrix to be large at every scale. -/
theorem radial (U : Frame (Fin n) r) (ho : ortho U) (e : Fin r ↪ Fin n)
    (he : (rows U e).det ≠ 0) (D : ℝ) (hD : 0 < D)
    (hbad : ∀ f : Fin r ↪ Fin n, (rows U f).det ≠ 0 →
      ∃ y, y ≠ 0 ∧ (D+1) * (y ⬝ᵥ y) ≤
        ((rows U f)⁻¹ *ᵥ y) ⬝ᵥ ((rows U f)⁻¹ *ᵥ y))
    (L : ℕ) (hL : 3 * (n:ℝ) * ((L-1:ℕ):ℝ) ≤ D) :
    ∀ j : ℕ, j ≤ L → ∀ t : ℝ, 0 ≤ t →
      (D/2)^j * (t^2)^j ≤ ((Nat.factorial j:ℝ)^2) * (1 + (t^2) • outsideGram U e).det := by
  let A := U * (rows U e)⁻¹
  let B := univ.map e
  have hc : B.card = r := by simp [B]
  have ha : rows A e = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr he)
  have hg : Volume.realGram A B = 1 := by rw [gram_map,ha,transpose_one,Matrix.one_mul]
  have hw : weight A B = 1 := by rw [weight,hg,det_one]
  have hl : 3*(Fintype.card (Fin n):ℝ)*((L-1:ℕ):ℝ) ≤ D := by simpa using hL
  intro j hj t _
  have hm := mass_lower A D hD (convert_loss U ho e D hbad) B hc hw L hl j hj
  refine (mul_le_mul_of_nonneg_right hm (pow_nonneg (sq_nonneg t) j)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (coefficient A B hg (t^2) (sq_nonneg _) j) (sq_nonneg _)

#print axioms generating
#print axioms radial
end RA18.Radial
