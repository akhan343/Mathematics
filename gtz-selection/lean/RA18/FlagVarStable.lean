module
public import RA18.FlagVarRoots
@[expose] public section
/-! Stability of a fixed-cardinality determinantal measure. -/
noncomputable section
open Matrix Finset Polynomial Complex
namespace RA18.Volume.FlagVar
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- The generating polynomial evaluated along a complex direction. -/
def gen (A : Frame ι r) (y : ι → ℂ) : ℂ[X] :=
  (1 + (X : ℂ[X]) • (∑ i, y i • rankOne A i).map (C : ℂ →+* ℂ[X])).det

theorem gram_coeff (A : Frame ι r) (y : ι → ℂ) (k : ℕ) :
    (gen A y).coeff k = ∑ S ∈ powersetCard k (univ : Finset ι),
        ((rowGram A S).det : ℂ) * ∏ i ∈ S, y i := by
  classical
  rw [gen]
  have hh := minors_gram_sum (A.map ofRealHom) y univ k
  simp only [rowGram_map,Complex.ofRealHom_eq_coe] at hh
  refine hh.trans ?_
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

omit [DecidableEq ι] in
theorem gram_eval (A : Frame ι r) (y : ι → ℂ) (z : ℂ) :
    (gen A y).eval z = (1 + z • ∑ i, y i • rankOne A i).det := by
  rw [gen,← coe_evalRingHom, RingHom.map_det]
  apply congrArg Matrix.det
  ext i j : 1
  simp [Matrix.one_apply, apply_ite]
  left
  rw [← coe_evalRingHom,map_sum]
  simp

omit [DecidableEq ι] in
theorem gram_roots (A : Frame ι r) (y : ι → ℂ) (hy : ∀ i, Upper (y i))
    (z : ℂ) (hz : z.im ≤ 0) : (gen A y).eval z ≠ 0 := by
  rw [gram_eval]
  intro he
  obtain ⟨v,hv,ha⟩ := exists_mulVec_eq_zero_iff.mpr he
  let M := ∑ i, y i • rankOne A i
  have hm : 0 < (star v ⬝ᵥ (M *ᵥ v)).im := by
    by_contra! bad
    simp only [M,sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,rank_eval,
      smul_eq_mul,im_sum,mul_im,ofReal_im,ofReal_re,mul_zero,zero_add] at bad
    have hj := fun i (_ : i ∈ (univ : Finset ι)) =>
      mul_nonneg (show 0 ≤ (y i).im from (hy i).le) (normSq_nonneg (row A i ⬝ᵥ v))
    have hh := (sum_eq_zero_iff_of_nonneg hj).mp (le_antisymm bad (sum_nonneg hj))
    have hb : M *ᵥ v = 0 := by
      simp only [M,sum_mulVec,smul_mulVec]
      refine sum_eq_zero fun i hi => ?_
      have hw := normSq_eq_zero.mp ((mul_eq_zero.mp (hh i hi)).resolve_left (hy i).ne')
      rw [rankOne,vecMulVec_mulVec,hw]
      simp
    rw [add_mulVec,one_mulVec,smul_mulVec,hb,smul_zero,add_zero] at ha
    exact hv ha
  have hc : star v ⬝ᵥ ((1 + z • M) *ᵥ v) = 0 := by rw [ha,dotProduct_zero]
  rw [add_mulVec,one_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
    self_complex] at hc
  have hp : 0 < ∑ j, normSq (v j) := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    exact sum_pos' (fun i _ => normSq_nonneg _) ⟨j,mem_univ _,normSq_pos.mpr hj⟩
  let b := star v ⬝ᵥ (M *ᵥ v)
  have hne : b ≠ 0 := fun e => hm.ne (by change 0 = b.im; rw [e,zero_im])
  have heq : z = -(↑(∑ j, normSq (v j)) : ℂ) / b := by
    apply (eq_div_iff hne).mpr
    exact eq_neg_of_add_eq_zero_right hc
  rw [heq,div_im,neg_re,neg_im,ofReal_im,ofReal_re,neg_zero,zero_mul,zero_div,zero_sub,neg_mul,neg_div,
    neg_neg] at hz
  exact (div_pos (mul_pos hp hm) (normSq_pos.mpr hne)).not_ge hz

theorem gram_stable (A : Frame ι r)
    (hfull : ∃ S ∈ powersetCard r univ, 0 < (rowGram A S).det)
    {k : ℕ} (hk : k ≤ r) :
    Stable (powersetCard k univ) (fun S => (rowGram A S).det) := by
  intro y hy
  have hg := pmass_hereditary A (fun _ => 1) (fun _ => by norm_num) univ
  have hpos : ∃ S ∈ powersetCard r univ, 0 < pmass A (fun _ => 1) S := by
    obtain ⟨S,hS,hd⟩ := hfull
    exact ⟨S,hS,by simpa [pmass,gram_det_eq A S (mem_powersetCard.mp hS).2]⟩
  have htop : (gen A y).coeff r ≠ 0 := by
    rw [gram_coeff]
    convert hg hpos y hy using 1
    refine sum_congr rfl fun S hS => ?_
    simp [pmass,gram_det_eq A S (mem_powersetCard.mp hS).2]
  rw [← gram_coeff]
  exact rooted_coeff _ _ (hk.trans (le_natDegree_of_ne_zero htop)) (gram_roots A y hy)

#print axioms gram_stable
end RA18.Volume.FlagVar
