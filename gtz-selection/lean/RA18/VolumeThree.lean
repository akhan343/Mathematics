module
public import RA18.Mixed
@[expose] public section

/-! The stable measure used for the rank-three selection is a projection
determinantal measure, without its common normalization constant. -/
open Matrix Finset Complex
noncomputable section
namespace RA18.Volume
open RA18.Cubic
variable {ι : Type}

def mass (A : Frame ι 3) (d : ι → ℝ) (S : Finset ι) : ℝ :=
  (∏ i ∈ S, d i) * (realGram A S).det

lemma mass_nn (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (S : Finset ι) :
    0 ≤ mass A d S :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => hd _) (gram_psd A S).det_nonneg

lemma gram_cast (A : Frame ι 3) (S : Finset ι) :
    (gram A S).det = ((realGram A S).det:ℂ) := by
  simpa [sample] using sample_real A S 0

variable [DecidableEq ι]

lemma binet (A : Frame ι 3) (d : ι → ℝ) (s : Finset ι) (y : ι → ℂ) :
    (∑ i ∈ s, ((d i:ℂ) * y i) • rankOne A i).det =
      ∑ S ∈ powersetCard 3 s, (mass A d S:ℂ) * ∏ i ∈ S, y i := by
  apply mul_left_cancel₀ (show (6:ℂ) ≠ 0 by norm_num)
  rw [mixSum3]
  apply triple_count
  · intro i j k; rw [Cubic.swap]; ring
  · intro i j k; rw [Cubic.last]; ring
  · intro i k
    unfold rankOne
    change _ * mix (point _) (point _) (point _) = _
    rw [repeated,mul_zero]
  intro i _ j _ k _ hij hik hjk
  rw [mass,ofReal_mul,← gram_cast]
  simp [gram,hij,hik,hjk]
  change _ * (point (row A i) + (point (row A j) + point (row A k))).det * _ = _
  rw [← add_assoc,three_points]
  unfold point rankOne
  ring

lemma hereditary (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    Hereditary 3 (mass A d) := by
  intro s hs y hy
  obtain ⟨S,hS,hpos⟩ := hs
  rw [← binet]
  intro h
  obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr h
  have hzero : (star v ⬝ᵥ ((∑ i ∈ s, ((d i:ℂ)*y i) • rankOne A i) *ᵥ v)).im = 0 := by
    rw [he]; simp
  simp only [sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,rank_eval,
    smul_eq_mul,im_sum,mul_im,ofReal_re,ofReal_im,mul_zero,zero_mul,add_zero,zero_add] at hzero
  have hnone := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ s) => mul_nonneg (mul_pos (hd i) (show 0 < (y i).im from hy i)).le
      (normSq_nonneg (row A i ⬝ᵥ v)))).mp hzero
  have heq : (gram A S) *ᵥ v = 0 := by
    rw [gram,sum_mulVec]
    apply Finset.sum_eq_zero
    intro i hi
    have hi0 := hnone i ((mem_powersetCard.mp hS).1 hi)
    have hne := (mul_pos (hd i) (show 0 < (y i).im from hy i)).ne'
    have hh := normSq_eq_zero.mp ((mul_eq_zero.mp hi0).resolve_left hne)
    rw [rankOne,vecMulVec_mulVec,hh]
    simp
  have hz := exists_mulVec_eq_zero_iff.mp (show ∃ v, v ≠ 0 ∧ (gram A S) *ᵥ v = 0 from ⟨v,hv,heq⟩)
  rw [gram_cast,ofReal_eq_zero] at hz
  simp [mass,hz] at hpos

#print axioms hereditary
end RA18.Volume
