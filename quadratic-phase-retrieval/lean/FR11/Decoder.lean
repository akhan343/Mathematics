module
public import FR11.Seven
public import Mathlib

/-!
# The global least squares decoder and error control in dimension eight

The Rayleigh condition can be checked on the leading eigenpair. The proof
also works at the zero datum and in the presence of eigenvalue ties.
-/

@[expose] public section
noncomputable section
open Finset Matrix
namespace FR11.Eight
open Certificate

set_option maxHeartbeats 10000000 in
theorem gram (a b : Fin 12) :
    (w a : ℝ) * (∑ i, ∑ j, family a i j * family b i j) = if a=b then 240 else 0 := by
  have h : ∀ k l : Fin 12, w k * (∑ i, ∑ j, tensor k i j * tensor l i j) =
      if k=l then 240 else 0 := by
    simp only [Fin.sum_univ_def]
    decide +kernel
  change (w a : ℝ) * (∑ i, ∑ j, (tensor a i j : ℝ) * (tensor b i j : ℝ)) = _
  exact_mod_cast h a b

theorem cost (z : Vec 12) (x : Vec 8) :
    size (z - quad family x) = size z + 72*(energy x)^2 - 2 * (x ⬝ᵥ (decoder z *ᵥ x)) := by
  rw [← radius, decoder, back_dot, forms_self, size, size, size, ← sum_add_distrib,
    mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; ring

/-- A leading unit eigenvector, specified by its Rayleigh quotient. -/
def Leading (z : Vec 12) (v : Vec 8) (l : ℝ) : Prop :=
  energy v = 1 ∧ v ⬝ᵥ (decoder z *ᵥ v) = l ∧
    ∀ x, x ⬝ᵥ (decoder z *ᵥ x) ≤ l * energy x

def reconstruct (v : Vec 8) (l : ℝ) : Vec 8 := Real.sqrt (max 0 l / 72) • v

theorem nearest {z : Vec 12} {v : Vec 8} {l : ℝ} (h : Leading z v l) (x : Vec 8) :
    size (z - quad family (reconstruct v l)) ≤ size (z - quad family x) := by
  rw [cost, cost, ← dot_self (reconstruct v l), reconstruct, mulVec_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, dot_self, h.1, h.2.1]
  simp only [smul_eq_mul, mul_one, ← mul_assoc, ← sq]
  rw [Real.sq_sqrt (by positivity)]
  rcases le_total 0 l with hl|hl
  · rw [max_eq_right hl]
    nlinarith only [h.2.2 x, sq_nonneg (l - 72*energy x)]
  · rw [max_eq_left hl]
    nlinarith only [h.2.2 x, mul_nonpos_of_nonpos_of_nonneg hl (energy_nonneg x),
      sq_nonneg (energy x)]

theorem error (z : Vec 12) (x y : Vec 8)
    (h : size (z - quad family y) ≤ size (z - quad family x)) :
    3 * energy (x+y) * energy (x-y) ≤ size (z - quad family x) := by
  have he : forms family (x+y) (x-y) = (z - quad family y) - (z - quad family x) := by
    funext a
    rw [forms, polarization hermitian]
    simp only [Pi.sub_apply]
    ring
  have hm (v u : Vec 12) : size (v-u) ≤ 2*size v + 2*size u := by
    unfold size
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro a _
    simp only [Pi.sub_apply]
    have hp := mul_nonneg (show 0 ≤ (w a : ℝ) by linarith [w_min a]) (sq_nonneg (v a + u a))
    linarith
  have hb := lower (x+y) (x-y)
  rw [he] at hb
  linarith only [hb,hm (z-quad family y) (z-quad family x),h]

theorem noisy {z : Vec 12} {v : Vec 8} {l : ℝ} (h : Leading z v l) (x : Vec 8) :
    3 * energy (x + reconstruct v l) * energy (x - reconstruct v l) ≤
      size (z - quad family x) := error z x _ (nearest h x)


theorem has_leading (z : Vec 12) : ∃ v l, Leading z v l := by
  let S := {x : Vec 8 | energy x = 1}
  have hc : IsCompact S := by
    apply (isCompact_closedBall (0 : Vec 8) 1).of_isClosed_subset
      (isClosed_eq (show Continuous (@energy 8) by unfold energy; fun_prop) continuous_const)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    have ht : x i ^ 2 ≤ energy x := single_le_sum (f := fun j => x j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ _)
    rw [show energy x = 1 from hx] at ht
    constructor <;> nlinarith
  have he : S.Nonempty := ⟨Pi.single 0 1,by simp [S,energy,Pi.single_apply]⟩
  obtain ⟨v,hv,hh⟩ := hc.exists_isMaxOn he
    (show Continuous (fun x : Vec 8 => x ⬝ᵥ (decoder z *ᵥ x)) from
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn
  refine ⟨v,_,hv,rfl,?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx, energy]
  have hp := energy_pos hx
  have h : ((Real.sqrt (energy x))⁻¹ • x) ∈ S := by
    change energy _ = 1
    rw [← dot_self, smul_dotProduct, dotProduct_smul, dot_self]
    simp only [smul_eq_mul, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have he := hh h
  simp only [Set.mem_ofPred_eq] at he
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at he
  simp only [smul_eq_mul, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hp.le] at he
  exact (inv_mul_le_iff₀ hp).mp he |>.trans_eq (mul_comm _ _)

theorem exact_recovery {x v : Vec 8} {l : ℝ} (h : Leading (quad family x) v l) :
    Phase x (reconstruct v l) := by
  apply phase_real_iff.mpr
  by_contra! hn
  have h1 := energy_pos (show x+reconstruct v l ≠ 0 by
    intro he; exact hn.2 (eq_neg_of_add_eq_zero_left (by rwa [add_comm])))
  have h2 := energy_pos (show x-reconstruct v l ≠ 0 by
    intro he; exact hn.1 (sub_eq_zero.mp he).symm)
  have ht := noisy h x
  simp [size] at ht
  exact (not_lt_of_ge ht) (by positivity)

#print axioms has_leading
#print axioms exact_recovery
#print axioms lower_sharp
#print axioms gram
#print axioms noisy

end FR11.Eight
