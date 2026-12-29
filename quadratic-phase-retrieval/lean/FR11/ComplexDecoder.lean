module
public import FR11.GeneralSOS
public import Mathlib

/-!
# Spectral least squares for ten complex four-dimensional measurements

Data here are for the orthonormal rows. Normalize the Gaussian-integer
measurements by dividing by the individual Frobenius norms before decoding.
-/
@[expose] public section
noncomputable section
open Matrix Complex Finset
open scoped ComplexConjugate
namespace FR11.Stability
open Pauli

abbrev V4 := Fin 4 → ℂ
abbrev Output := Fin 10 → ℝ

def mass (x : V4) := ∑ i, normSq (x i)

def observe (x : V4) : Output := fun a => (quad normalized x a).re

def decoder (z : Output) : Mat 4 := ∑ a, z a • normalized a

def ray (z : Output) (x : V4) := (star x ⬝ᵥ (decoder z *ᵥ x)).re

def size (z : Output) := ∑ a, (z a)^2

theorem obs_real (x : V4) (a : Fin 10) : (observe x a : ℂ) = quad normalized x a :=
  Complex.conj_eq_iff_re.mp (quad_selfAdjoint normalized_hermitian _ _)

theorem mass_pos {x : V4} (h : x ≠ 0) : 0 < mass x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun _ _ => normSq_nonneg _) ⟨i,mem_univ _,normSq_pos.mpr hi⟩

theorem mass_nonneg (x : V4) : 0 ≤ mass x := sum_nonneg fun _ _ => normSq_nonneg _

theorem mass_smul (x : V4) (t : ℝ) : mass (t • x) = t^2 * mass x := by
  simp [mass,Pi.smul_apply,Complex.real_smul,normSq_mul,normSq_ofReal,mul_sum,sq]

theorem ray_smul (z : Output) (x : V4) (t : ℝ) : ray z (t • x) = t^2 * ray z x := by
  rw [ray,star_smul,star_trivial,mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp [Complex.real_smul,ray,sq,mul_assoc]

theorem ray_sum (z : Output) (x : V4) : ray z x = ∑ a, z a * observe x a := by
  simp [ray,decoder,sum_mulVec,dotProduct_sum,smul_mulVec,dotProduct_smul,
    Complex.real_smul,Complex.re_sum,observe,quad]

theorem distance (x y : V4) :
    size (observe x - observe y) = frob (lift x - lift y)/2 + normSq (skew x y) := by
  rw [← normalized_identity, energy_difference]
  apply sum_congr rfl
  intro a _
  rw [← obs_real,← obs_real,← ofReal_sub,normSq_ofReal, Pi.sub_apply,sq]

theorem sphere (x : V4) : size (observe x) = (mass x)^2/2 := by
  have h0 : observe 0 = 0 := by ext i; simp [observe,quad]
  have he := distance x 0
  rw [h0,sub_zero,lift_eq_zero.mpr rfl,sub_zero] at he
  have hf : frob (lift x) = mass x ^ 2 := by
    simp only [frob, lift_apply, mass, normSq_mul,star_def, normSq_conj,sq, sum_mul,mul_sum]
    exact sum_comm
  simpa [skew,hf] using he

theorem cost (z : Output) (x : V4) :
    size (z-observe x) = size z + (mass x)^2/2 - 2*ray z x := by
  rw [← sphere,ray_sum,size,size,size,← sum_add_distrib, mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by rw [Pi.sub_apply]; ring

def Leading (z : Output) (v : V4) (l : ℝ) : Prop :=
  mass v = 1 ∧ ray z v = l ∧ ∀ x, ray z x ≤ l * mass x

def recover (v : V4) (l : ℝ) : V4 := Real.sqrt (2 * max 0 l) • v

theorem nearest {z : Output} {v : V4} {l : ℝ} (h : Leading z v l) (x : V4) :
    size (z - observe (recover v l)) ≤ size (z - observe x) := by
  rw [cost,cost,recover,mass_smul,ray_smul,h.1,h.2.1,Real.sq_sqrt (by positivity)]
  rcases le_total 0 l with hl|hl
  · rw [max_eq_right hl]
    nlinarith only [h.2.2 x, sq_nonneg (mass x - 2*l)]
  · rw [max_eq_left hl]
    nlinarith only [h.2.2 x, mul_nonpos_of_nonpos_of_nonneg hl (mass_nonneg x), sq_nonneg (mass x)]

theorem noisy {z : Output} {v : V4} {l : ℝ} (h : Leading z v l) (x : V4) :
    frob (lift x - lift (recover v l)) ≤ 8 * size (z-observe x) := by
  have he : observe x - observe (recover v l) =
      (z - observe (recover v l)) - (z-observe x) := by abel
  have hm (v u : Output) : size (v-u) ≤ 2*size v + 2*size u := by
    unfold size
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro a _
    rw [Pi.sub_apply]
    linarith [sq_nonneg (v a + u a)]
  have ht := distance x (recover v l)
  rw [he] at ht
  linarith only [ht,hm (z-observe (recover v l)) (z-observe x),nearest h x,
    normSq_nonneg (skew x (recover v l))]

theorem has_leading (z : Output) : ∃ v l, Leading z v l := by
  let S := {x : V4 | mass x = 1}
  have hc : IsCompact S := by
    apply (isCompact_closedBall (0 : V4) 1).of_isClosed_subset
      (isClosed_eq (show Continuous mass by unfold mass; fun_prop) continuous_const)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    have ht : normSq (x i) ≤ mass x := single_le_sum (f := fun j => normSq (x j))
      (fun _ _ => normSq_nonneg _) (mem_univ _)
    rw [show mass x = 1 from hx, normSq_eq_norm_sq] at ht
    nlinarith
  have he : S.Nonempty := ⟨Pi.single 0 1,by simp [S,mass,Pi.single_apply]⟩
  have hR : Continuous (ray z) := by
    unfold ray
    exact Complex.continuous_re.comp (continuous_id.star.dotProduct
      (continuous_const.matrix_mulVec continuous_id))
  obtain ⟨v,hv,hh⟩ := hc.exists_isMaxOn he hR.continuousOn
  refine ⟨v,_,hv,rfl,?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx, mass, ray]
  have hp := mass_pos hx
  have h : ((Real.sqrt (mass x))⁻¹ • x) ∈ S := by
    change mass _ = 1
    rw [mass_smul,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have h' := hh h
  simp only [Set.mem_ofPred_eq,ray_smul,inv_pow,Real.sq_sqrt hp.le] at h'
  exact (inv_mul_le_iff₀ hp).mp h' |>.trans_eq (mul_comm _ _)

theorem exact_recovery {x v : V4} {l : ℝ} (h : Leading (observe x) v l) :
    Phase x (recover v l) := by
  have hh := noisy h x
  rw [sub_self,show size 0 = 0 by simp [size],mul_zero] at hh
  apply lift_eq_iff_phase.mp
  apply sub_eq_zero.mp
  apply frob_eq_zero.mp
  exact le_antisymm hh (sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _)

#print axioms has_leading
#print axioms nearest
#print axioms noisy
#print axioms exact_recovery

end FR11.Stability
