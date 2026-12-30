import KE01.Phase
import KE01.Envelope

/-! # Costs over every branch of the concrete random experiment -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower
open Power Stack
variable {n j : ℕ} {η Y κ ε : ℝ}

namespace Input
variable (d : Input n)

/-- Unused suffix draws cost nothing. A trial reaching the power test
reserves both the test and the final solve, even if it advances. -/
def charge (hj : Reached d.A j) (z : d.Draw hj) :=
  let D := d.trial hj
  D.downCharge D.T z.1 + if (d.bank hj).clear z.1 then (d.check hj z).ops else 0

def X := 13*Schedule.logScale d.A d.ε

theorem budget_le (hj : Reached d.A j) : (budget n j d.ε:ℝ) ≤ d.X :=
  Schedule.budget_log d.hkn d.unit d.norm d.tail hj d.lo d.hi

theorem X_one : 1 ≤ d.X := by
  refine le_trans ?_ (d.budget_le (reached_zero d.A))
  exact_mod_cast (show 1 ≤ budget n 0 d.ε by unfold budget; omega)

theorem charge_le (hj : Reached d.A j) (z : d.Draw hj) (hη : 0 < η)
    (hy : Schedule.Fits (nnz d.A) d.k d.κ η Y) :
    (d.charge hj z:ℝ) ≤ Schedule.ceilingWork d.X η Y d.k := by
  let D := d.trial hj
  have c : D.Plan j d.κ η Y := ⟨d.context hj, rfl, d.bound, hη, hy⟩
  have h0 : 0 ≤ Y :=
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans d.bound)).trans (hy.sparse d.bound)
  have he : 3*(D.L:ℝ) * D.reserve η Y ≤ Schedule.ceilingWork d.X η Y d.k :=
    Schedule.phase_ceiling c.size c.scales.budget (d.budget_le hj) h0
  have ht : (D.J:ℝ)+1+D.T+1 ≤ 3*(D.L:ℝ) := by
    have hj' := D.hJ
    have ht' := D.Tle
    have hl := D.hL
    exact_mod_cast (show D.J+1+D.T+1 ≤ 3*D.L by omega)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right ht c.nonneg).trans he)
  rw [charge, Nat.cast_add, add_mul, one_mul]
  refine add_le_add (c.down D.T le_rfl z.1) ?_
  split
  next hz => exact c.output (d.valid hj) z.1 hz (scale n j) d.ε d.b z.2
  next => simpa using c.nonneg

end Input

/-- A computation tree with a charge for each outcome of each node. -/
inductive Metered (n : ℕ) : Type 1
  | stop (result : Option (Vec n))
  | draw {Ω : Type} [Fintype Ω] (law : History Ω) (full : totalMass law = 1)
      (cost : Ω → ℕ) (next : Ω → Metered n)

namespace Metered
def erase : Metered n → Run n
  | stop y => .stop y
  | draw p h _ f => .draw p h (fun z => erase (f z))

/-- Includes outcomes of zero probability. -/
def Within : Metered n → ℝ → Prop
  | stop _, t => 0 ≤ t
  | draw _ _ c f, t => ∀ z, Within (f z) (t - c z)

theorem Within.mono {r : Metered n} {s t : ℝ} (h : r.Within s) (hst : s ≤ t) :
    r.Within t := by
  induction r generalizing s t with
  | stop => exact le_trans h hst
  | draw _ _ _ _ ih => exact fun z => ih z (h z) (sub_le_sub hst le_rfl)
end Metered

namespace Input
variable (d : Input n)

def measured (j : ℕ) (hj : Reached d.A j) : Metered n :=
  .draw (d.law hj) (d.full hj) (d.charge hj) fun z =>
    if h : d.advance hj z then measured (j+1) (d.next hj z h)
    else .stop (d.accept hj z)
termination_by d.limit - j
decreasing_by have := d.bounded (d.next hj z h); omega

theorem erase_measured (j : ℕ) (hj : Reached d.A j) : (d.measured j hj).erase = d.loop j hj := by
  rw [measured, Metered.erase, loop]
  congr 1
  funext z
  split
  next h => exact erase_measured (j+1) (d.next hj z h)
  next => rfl
termination_by d.limit - j
decreasing_by have := d.bounded (d.next hj z (by assumption)); omega

theorem all_paths (hη : 0 < η) (hy : Schedule.Fits (nnz d.A) d.k d.κ η Y)
    (j : ℕ) (hj : Reached d.A j) :
    (d.measured j hj).Within ((⌈d.X⌉₊-(j:ℝ))*Schedule.ceilingWork d.X η Y d.k) := by
  let C := Schedule.ceilingWork d.X η Y d.k
  have h0 : 0 ≤ Y :=
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans d.bound)).trans (hy.sparse d.bound)
  have hc : 0 ≤ C := Schedule.ceilingWork_nonneg (zero_le_one.trans d.X_one) h0
  have hstep : (j:ℝ)+1 ≤ ⌈d.X⌉₊ := by
    refine le_trans ?_ ((d.budget_le hj).trans (Nat.le_ceil _))
    exact_mod_cast (show j+1 ≤ budget n j d.ε by unfold budget; omega)
  rw [measured,Metered.Within]
  intro z
  have ht : (d.charge hj z:ℝ) ≤ C := d.charge_le hj z hη hy
  have hs : ((⌈d.X⌉₊:ℝ) - ((j+1:ℕ):ℝ))*C ≤ (⌈d.X⌉₊-(j:ℝ))*C - d.charge hj z := by
    push_cast
    linarith only [ht]
  split
  next h => exact (all_paths hη hy (j+1) (d.next hj z h)).mono hs
  next =>
    rw [Metered.Within]
    exact (mul_nonneg (sub_nonneg.mpr (by push_cast; exact hstep)) hc).trans hs
termination_by d.limit - j
decreasing_by have := d.bounded (d.next hj z (by assumption)); omega

def solver := d.measured 0 (reached_zero d.A)

theorem metered (hη : 0 < η) (hy : Schedule.Fits (nnz d.A) d.k d.κ η Y) :
    d.solver.erase.Safe d.Correct ∧
    99/100 ≤ d.solver.erase.mass (fun z => ∃ x, z = some x ∧ d.Correct x) ∧
    d.solver.Within (Schedule.globalWork d.X η Y d.k) := by
  have he : d.solver.erase = d.solve := d.erase_measured _ _
  rw [he]
  refine ⟨d.randomized.1,d.randomized.2,?_⟩
  have h := d.all_paths hη hy 0 (reached_zero d.A)
  rw [Nat.cast_zero,sub_zero] at h
  exact h.mono (Schedule.envelope_total d.X_one
    ((mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans d.bound)).trans (hy.sparse d.bound)))

end Input

variable {k : ℕ} {A : Mat n}

/-- The adaptive algorithm under the classical cubic terminal construction,
in the specified slot model. The same solver is used for every η and Y. -/
theorem sparse_metered (b : Vec n) (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ*sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2)
    (hη : 0 < η) (hy : Schedule.Fits (nnz A) k κ η Y) :
    let r := (prepare b hk hkn hA hκ htail he he').solver
    let P := fun x => len2 (A *ᵥ x - b) ≤ ε^2 * len2 b
    r.erase.Safe P ∧ 99/100 ≤ r.erase.mass (fun z => ∃ x, z = some x ∧ P x) ∧
      r.Within (Schedule.globalWork (13*Schedule.logScale A ε) η Y k) := by
  let d := prepare b hk hkn hA hκ htail he he'
  intro r P
  have h := normalizer_spec hkn hA htail
  have heq : d.Correct = P := funext fun x => propext (scaled_residual A b x h.1 ε)
  have hn : nnz d.A = nnz A := h.2.2.2.1
  have hs : sv d.A 0 / sv d.A (n-1) = sv A 0 / sv A (n-1) := h.2.2.2.2.2
  have hx : d.X = 13 * Schedule.logScale A ε := by
    rw [Input.X, Schedule.logScale, hs]
    rfl
  rw [← heq,← hx]
  exact d.metered hη (by rw [hn]; exact hy)

/-- Unrestricted tail bound, with an extra κ k^(7/3+η) term. -/
theorem sparse_uniform (b : Vec n) (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ*sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2)
    (hη : 0 < η) :
    let r := (prepare b hk hkn hA hκ htail he he').solver
    let P := fun x => len2 (A *ᵥ x - b) ≤ ε^2 * len2 b
    r.erase.Safe P ∧ 99/100 ≤ r.erase.mass (fun z => ∃ x, z = some x ∧ P x) ∧
      r.Within (Schedule.globalWork (13*Schedule.logScale A ε) η
        (κ * ((nnz A:ℝ)+(k:ℝ)^(7/3+η))) k) :=
  sparse_metered b hk hkn hA hκ htail he he' hη (Or.inl le_rfl)

/-- The requested rate at exponent three on this explicit regime. -/
theorem sparse_cubic (b : Vec n) (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ*sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2)
    (hη : 0 < η) (hreg : κ ≤ (k:ℝ)^(2/3-η)) :
    let r := (prepare b hk hkn hA hκ htail he he').solver
    let P := fun x => len2 (A *ᵥ x - b) ≤ ε^2 * len2 b
    r.erase.Safe P ∧ 99/100 ≤ r.erase.mass (fun z => ∃ x, z = some x ∧ P x) ∧
      r.Within (Schedule.globalWork (13*Schedule.logScale A ε) η ((nnz A:ℝ)*κ + (k:ℝ)^3) k) := by
  apply sparse_metered b hk hkn hA hκ htail he he' hη
  refine Or.inr ⟨3,?_,?_⟩
  · rwa [show (3:ℝ)-7/3-η = 2/3-η by ring]
  · norm_num

end KE01.TracePower
