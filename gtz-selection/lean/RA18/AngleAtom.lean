module
public import RA18.AngleEnergy
@[expose] public section

/-! Boundary transform when half of the requested weight or more
lies at a single point of the circle. -/
noncomputable section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace RA18.Angle.Circle

variable {ι : Type*} [Fintype ι]

def mass (g : ι → ℝ) (z : ι → ℂ) (a : ℂ) :=
  ∑ i, if z i = a then g i else 0

def edge (z : ι → ℂ) (a : ℂ) (i : ι) :=
  if z i = a then a else -a

omit [Fintype ι] in
theorem edge_mob (z : ι → ℂ) (a : ℂ) (ha : normSq a = 1) (i : ι) :
    Mob a (z i) (edge z a i) := by
  have hc : a * conj a = 1 := by rw [mul_conj,ha,ofReal_one]
  unfold Mob edge
  by_cases h : z i = a
  · rw [ite_eq_left h,h]
    linear_combination -a*hc
  rw [ite_eq_right h]
  linear_combination z i*hc

theorem edge_mean (g : ι → ℝ) (z : ι → ℂ) (a : ℂ) :
    mean g (edge z a) = ((2*mass g z a-∑ i, g i:ℝ):ℂ)*a := by
  simp only [mean,mass,Finset.mul_sum,← Finset.sum_sub_distrib,ofReal_sum,
    Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : z i = a <;> simp only [edge,h,ite_true,ite_false,ofReal_mul,ofReal_sub,ofReal_ofNat,ofReal_zero] <;> ring

theorem edge_remainder {P : Matrix ι ι ℝ} {w : ι → ℝ} {z : ι → ℂ}
    (h : Angles P w z) (a : ℂ) :
    remainder w z (edge z a) a = ((4*mass w z a - 1:ℝ):ℂ)*a^2 := by
  have he : mean w (fun i => z i*edge z a i) =
      ((2*mass w z a:ℝ):ℂ)*a^2 - a * mean w z := by
    simp only [mean,mass,Finset.mul_sum,ofReal_sum,Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hz : z i = a <;> simp [hz,edge] <;> ring
  rw [remainder,he,h.centre,edge_mean,h.total]
  push_cast
  ring

theorem edge_energy {P : Matrix ι ι ℝ} {w g : ι → ℝ} {z : ι → ℂ}
    (h : Angles P w z) (hg : ∀ i, g i ≤ P i i)
    (hH : 1 ≤ ∑ i, g i) (a : ℂ) (ha : normSq a = 1)
    (hm : ∑ i, g i ≤ 2*mass g z a) :
    1 + normSq (mean g (edge z a)) ≤ energy P (edge z a) := by
  have hu : mass g z a ≤ 2*mass w z a := by
    rw [mass,mass,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases he : z i = a
    · rw [ite_eq_left he,ite_eq_left he,h.diag]
      exact hg _
    rw [ite_eq_right he,ite_eq_right he,mul_zero]
  rw [transformed h (edge_mob z a ha),edge_mean,edge_remainder h,map_mul,map_mul,
    map_pow,ha,normSq_ofReal,normSq_ofReal,one_pow,mul_one,mul_one]
  simp only [← sq]
  exact add_le_add (le_refl _) (pow_le_pow_left₀ (by linarith) (by linarith) 2)

#print axioms edge_energy
end RA18.Angle.Circle
