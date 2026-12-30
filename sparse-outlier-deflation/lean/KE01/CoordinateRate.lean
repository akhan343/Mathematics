import KE01.CubicRate

noncomputable section
open Matrix Finset KE01.Power
open scoped Classical
namespace KE01
variable {n k : ℕ} {κ ε ω : ℝ}

def norm₂ (x : Vec n) := Real.sqrt (∑ i, (x i)^2)

theorem residual_sq (A : Mat n) (x b : Vec n) (he : 0 < ε) :
    len2 (A *ᵥ x - b) ≤ ε^2 * len2 b ↔ norm₂ (A *ᵥ x - b) ≤ ε * norm₂ b := by
  rw [len2_sum,len2_sum,norm₂,norm₂,
    ← sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg he.le (Real.sqrt_nonneg _)),
    mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

namespace Coordinates
variable (c : Coordinates n n)

def entries := ∑ i, (c.slot i).card

theorem count (hc : ∀ i j h, c.value i j h ≠ 0) : nnz c.mat = c.entries := by
  apply sum_congr rfl
  intro i _
  have ht : univ.filter (fun j => c.mat i j ≠ 0) = c.slot i := by
    ext j
    by_cases hj : j ∈ c.slot i <;> simp [mat,hj,hc]
  exact congrArg Finset.card ht

def solve (b : Vec n) (hkn : k < n) (hA : IsUnit c.mat.det)
    (hκ : 1 ≤ κ) (ht : sv c.mat k / sv c.mat (n-1) ≤ κ)
    (he : 0 < ε) (he' : ε < 1/2) : TracePower.Metered n :=
  TracePower.hybrid b hkn hA hκ ((div_le_iff₀ (sv_pos (by omega) hA)).mp ht) he he'

open TracePower in
/-- One and the same procedure for all exponents at least three.
Each hypothesis on stored values says that the coordinate is nonzero. -/
theorem filtered (hc : ∀ i j h, c.value i j h ≠ 0) (b : Vec n)
    (hkn : k < n) (hA : IsUnit c.mat.det) (hκ : 1 ≤ κ)
    (ht : sv c.mat k / sv c.mat (n-1) ≤ κ) (he : 0 < ε) (he' : ε < 1/2)
    (hω : 3 ≤ ω) :
    let r := c.solve b hkn hA hκ ht he he'
    let P := fun x => norm₂ (c.mat *ᵥ x - b) ≤ ε * norm₂ b
    r.erase.Safe P ∧ 99/100 ≤ r.erase.mass (fun z => ∃ x, z = some x ∧ P x) ∧
      r.Within (cubicConstant *
        (1 + Real.log ((n:ℝ) * (sv c.mat 0 / sv c.mat (n-1)) / ε))^cubicExponent *
          ((c.entries:ℝ)*κ + (k:ℝ)^ω)) := by
  intro r P
  have hh : P = fun x => len2 (c.mat *ᵥ x - b) ≤ ε^2 * len2 b :=
    funext fun x => propext (residual_sq _ x b he).symm
  rw [hh,← c.count hc]
  exact sparse_filtered b hkn hA hκ ((div_le_iff₀ (sv_pos (by omega) hA)).mp ht) he he' hω

#print axioms filtered
end Coordinates
end KE01
