import KE01.QuadraticCost
import KE01.QuadraticAction
import KE01.RoundedInverse
import KE01.PackedBits

/-! # A concrete solver independent of the matrix multiplication exponent -/
noncomputable section
open Matrix Finset
namespace KE01.Quadratic
open Power Stack Radix TracePower PackedOuter
variable {n : ℕ} (p : Early.Params n) (w : FastEmbed.Ω n)

abbrev size := FastEmbed.width n p.k p.L
def roundedInput := rounded p.l p.A
def sketch := PowerApply.sketch n p.k p.L w
def filtered := PowerApply.filter (roundedInput p) (sketch p w).mat (Packing.shift p) p.L
def system := PowerApply.small (roundedInput p) (filtered p w) (Packing.shift p)

/-- The operation count of this call to core is included in assemble. -/
def moments : Mat (size p) :=
  (core p.L p.l (input p.l p.A).val.1 (sketch p w) (Packing.shift p)).val

theorem moments_eq : moments p w = system p w := by
  unfold moments
  rw [input_val]
  exact (core_positive p.A p.k w p.hl (Packing.trial_index p) p.dim (Packing.shift_pos p)).1

def inverse := invert (moments p w) (precision p.L)

def algorithm : Pack := fun t z =>
  assemble t.A t.k t.L t.l (Packing.shift t) z (inverse t z)

theorem width_small : size p ≤ 2^(2*p.L) :=
  (min_le_left _ _).trans ((FastEmbed.order_bound p.dim).trans
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem precision_large : 10 ≤ precision p.L ∧ 2*p.L ≤ precision p.L := by
  have h : p.L ≤ p.L^2 := Nat.le_self_pow (by decide) _
  have := p.hl
  unfold precision
  omega

theorem rounded_small : ∀ i j, |roundedInput p i j| ≤ 1 :=
  fun i j => (rounded_entry p.l p.d.norm.1 i j).1

theorem sketch_bound : Entry (sketch p w).mat (4*p.L) :=
  fun i j => (Walsh.sketch_fit p.dim p.k w i j).2

theorem system_bound : Entry (system p w) (precision p.L) :=
  core_entries p.hl p.dim (Packing.shift_pos p) (Packing.reciprocal p)
    (shift_upper p) (rounded_small p) (sketch_bound p w)

theorem system_lower (x : Vec (size p)) :
    (bound (precision p.L))⁻¹ * len2 x ≤ x ⬝ᵥ (system p w *ᵥ x) :=
  core_low p.hl (Packing.shift_pos p) (Packing.reciprocal p) x

theorem system_pos : (system p w).PosDef :=
  PowerApply.small_pos _ _ (Packing.shift_pos p)

theorem inverse_ok :
    ∀ i j, |(inverse p w).val i j - (system p w)⁻¹ i j| ≤ (bound (precision p.L))⁻¹ := by
  rw [inverse,moments_eq]
  have hr := (width_small p).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (precision_large p).2)
  exact (invert_spec (precision_large p).1 hr (system_pos p w)
    (system_bound p w) (system_lower p w)).2

theorem setup :
    ((algorithm p w).ops:ℝ) ≤ 10^70*(p.L:ℝ)^22*((nnz p.A:ℝ)+(p.k:ℝ)^2) := by
  have h := setup_charge p.A p.k w (Packing.shift p) (inverse p w)
    p.hl (Packing.trial_index p) p.dim p.positive p.hN
  have hd := invert_cost (precision_large p).1 (moments p w)
  have hh := absorb (r:=size p) p.hl p.d.hk (p.positive.trans p.hN) (min_le_right _ _)
  have hf := (h.trans (Nat.add_le_add_left hd _)).trans hh
  exact_mod_cast hf

theorem action (x : Vec n) :
    (((algorithm p w).val x).ops:ℝ) ≤ 10^70*(p.L:ℝ)^22*(nnz p.A:ℝ) := by
  have h := action_charge p.A p.k w (Packing.shift p) (inverse p w)
    p.hl p.l p.dim p.positive p.hN x
  have hh : 10^8*p.L^2*nnz p.A ≤ 10^70*p.L^22*nnz p.A :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right p.hl (by decide)))
  exact_mod_cast h.trans hh

theorem relative_action :
    Doubling.precise p.L (Packing.P p (roundedInput p) w)⁻¹ (algorithm p w).val := by
  intro x
  have hh := approx_action p.hl p.dim (width_small p) (Packing.shift_pos p)
    (Packing.reciprocal p) (PowerApply.sketch_valid p.k p.dim w)
    (rounded_small p) (sketch_bound p w) x (inverse_ok p w)
  have he : (algorithm p w).val = Radix.correction (2*p.L)
      (factor p.L (roundedInput p) (sketch p w) (Packing.shift p))
      (Radix.prepare (2*p.L) (inverse p w).val).val (Packing.shift p) := by
    dsimp only [algorithm,assemble]
    rw [input_val,roundedInput,sketch]
  rw [he]
  exact hh

theorem contract : Spec algorithm (10^70) 22 2 := by
  refine ⟨by norm_num, by decide, le_rfl, ?_, ?_, ?_⟩
  · intro m t
    have hc : Packing.ApproxInput t (roundedInput t) :=
      fun i j => (Radix.rounded_entry t.l t.d.norm.1 i j).2
    obtain ⟨bad,hm,hw⟩ := Packing.good_draw t hc
    refine ⟨bad,hm,?_⟩
    intro z h
    exact Packing.solve_draw t hc (hw z h) (relative_action t z)
  · intro m t z
    rw [Real.rpow_two]
    exact setup t z
  · exact fun t z x => action t z x

#print axioms contract
end KE01.Quadratic
