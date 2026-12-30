import KE01.Arithmetic
import KE01.PackedInput
import KE01.PackedTrial
import KE01.PackedOuter

/-! # Sparse bounded-tail solves with the packed filter
The only algorithm parameter of the final theorem is a square
multiplication program. All constants precede the problem data. -/
noncomputable section
namespace KE01
open Matrix TracePower TracePower.PackedOuter
variable {n k : ℕ} {ω D κ ε : ℝ}

def packedKernel (f : Fast ω D) : Pack := fun p w =>
  Radix.build f p.A p.k p.L p.l (Packing.shift p) w

theorem packed_spec (f : Fast ω D) (hω : 2 < ω) :
    Spec (packedKernel f) (Radix.coefficient ω D) (Radix.exponent ω) ω := by
  refine ⟨Radix.coefficient_lower f, by unfold Radix.exponent; omega, hω.le, ?_, ?_, ?_⟩
  · intro n p
    have hc : Packing.ApproxInput p (Radix.rounded p.l p.A) :=
      fun i j => (Radix.rounded_entry p.l p.d.norm.1 i j).2
    obtain ⟨bad,hm,hw⟩ := Packing.good_draw p hc
    refine ⟨bad,hm,?_⟩
    intro w h
    exact Packing.solve_draw p hc (hw w h)
      (Radix.build_precision f p.A p.k w p.hl (Packing.trial_index p) p.dim
        (Packing.shift_pos p) (Packing.reciprocal p) p.d.norm.1)
  · intro n p w
    exact (Radix.build_spec f p.A p.k w hω p.hl (Packing.trial_index p) p.dim
      p.positive p.hN (Packing.shift_pos p) (Packing.reciprocal p) p.d.norm.1).1
  · intro n p w x
    exact (Radix.build_spec f p.A p.k w hω p.hl (Packing.trial_index p) p.dim
      p.positive p.hN (Packing.shift_pos p) (Packing.reciprocal p) p.d.norm.1).2.1 x

def workConstant (ω D : ℝ) :=
  PackedOuter.constant (Radix.coefficient ω D) (Radix.exponent ω)

def logExponent (ω : ℝ) := Radix.exponent ω + 4

/-- The coordinate algorithm. The proofs justify recursion and the
unscaled output. They supply no singular values to the operations. -/
def solveKE01 (f : Arithmetic.Multiplication ω D) (c : Coordinates n n) (b : Vec n)
    (hkn : k < n) (hA : IsUnit c.mat.det) (hκ : 1 ≤ κ)
    (ht : sv c.mat k / sv c.mat (n-1) ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :=
  coordinateSolver (packedKernel f.fast) c b hkn hA hκ ht he he'

/-- Every successful output passes, the probability of a successful
output is at least 99%, and the budget holds on every path. The same
statement works even for the zero right hand side. -/
theorem sparse_outlier_deflation (f : Arithmetic.Multiplication ω D) (hω : 2 < ω)
    (c : Coordinates n n) (hc : ∀ i j h, c.value i j h ≠ 0) (b : Vec n)
    (hkn : k < n) (hA : IsUnit c.mat.det) (hκ : 1 ≤ κ)
    (ht : sv c.mat k / sv c.mat (n-1) ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :
    let r := solveKE01 f c b hkn hA hκ ht he he'
    let P := fun x => norm₂ (c.mat *ᵥ x - b) ≤ ε * norm₂ b
    r.erase.Safe P ∧ 99/100 ≤ r.erase.mass (fun z => ∃ x, z = some x ∧ P x) ∧
      r.Within (workConstant ω D *
        (1 + Real.log ((n:ℝ) * (sv c.mat 0 / sv c.mat (n-1)) / ε))^(logExponent ω) *
          ((c.entries:ℝ)*κ + (k:ℝ)^ω)) :=
  coordinate_packed (packed_spec f.fast hω) c hc b hkn hA hκ ht he he'

#print axioms packed_spec
#print axioms sparse_outlier_deflation
end KE01
