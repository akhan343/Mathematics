import KE01.QuadraticSolver
import KE01.Clocks

/-! # KE-01 for arbitrary real sparse inputs, with a quadratic outlier term
The construction has no multiplication parameter. It operates on the given
nonzeros and uses finite blocks of unbiased bits at every random node.
An unsuccessful stop is interpreted as returning the zero vector. -/
noncomputable section
open Matrix
open scoped Classical
namespace KE01
open TracePower TracePower.PackedOuter
variable {n k : ℕ} {κ ε ω : ℝ}

def sparseSolve (c : Coordinates n n) (b : Vec n)
    (hkn : k < n) (hA : IsUnit c.mat.det) (hκ : 1 ≤ κ)
    (ht : sv c.mat k / sv c.mat (n-1) ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :=
  coordinateCoins Quadratic.algorithm c b hkn hA hκ ht he he'

private theorem fill_failure (r : Run n) (P : Vec n → Prop) :
    r.mass (fun z => ∃ x, z = some x ∧ P x) ≤ r.mass (fun z => P (z.getD 0)) := by
  induction r with
  | stop y =>
    cases y with
    | none => by_cases h : P 0 <;> simp [Run.mass, Run.mean, Input.flag, h]
    | some x => simp [Run.mass, Run.mean]
  | draw p _ f ih =>
    unfold Run.mass
    rw [Run.mean, Run.mean]
    exact p.mono ih

def uniformConstant : ℝ := 10^14 * 10^70 * 13^26

theorem uniformConstant_pos : 0 < uniformConstant := by
  unfold uniformConstant
  positivity

/-- The same adaptive fair-coin tree works for every exponent. The fail
marker is preserved for the additional guarantee of pathwise safety. -/
theorem quadratic_solver (c : Coordinates n n)
    (hc : ∀ i j h, c.value i j h ≠ 0) (b : Vec n)
    (hkn : k < n) (hA : IsUnit c.mat.det) (hκ : 1 ≤ κ)
    (ht : sv c.mat k / sv c.mat (n-1) ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :
    let r := sparseSolve c b hkn hA hκ ht he he'
    let P := fun x => norm₂ (c.mat *ᵥ x - b) ≤ ε * norm₂ b
    let T := uniformConstant *
      (1 + Real.log ((n:ℝ) * (sv c.mat 0 / sv c.mat (n-1)) / ε))^26 *
        ((c.entries:ℝ)*κ + (k:ℝ)^2)
    r.run.erase.Safe P ∧ 99/100 ≤ r.run.erase.mass (fun z => ∃ x, z = some x ∧ P x) ∧
      r.run.Within T ∧ r.BitsWithin T := by
  have h := coordinate_fair Quadratic.contract c hc b hkn hA hκ ht he he'
  dsimp only at h
  rw [Real.rpow_two] at h
  exact h

/-- The catalog bound. There is no hypothesis about a multiplication
routine, nor a need to supply a nonzero right hand side. -/
theorem KE_01 (hω : 2 < ω) (c : Coordinates n n)
    (hc : ∀ i j h, c.value i j h ≠ 0) (b : Vec n)
    (hkn : k < n) (hA : IsUnit c.mat.det) (hκ : 1 ≤ κ)
    (ht : sv c.mat k / sv c.mat (n-1) ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :
    let r := sparseSolve c b hkn hA hκ ht he he'
    let T := uniformConstant *
      (1 + Real.log ((n:ℝ) * (sv c.mat 0 / sv c.mat (n-1)) / ε))^26 *
        ((c.entries:ℝ)*κ + (k:ℝ)^ω)
    99/100 ≤ r.run.erase.mass
      (fun z => norm₂ (c.mat *ᵥ z.getD 0 - b) ≤ ε * norm₂ b) ∧
      r.run.Within T ∧ r.BitsWithin T := by
  intro r T
  obtain ⟨_,hp,hw,_⟩ := quadratic_solver c hc b hkn hA hκ ht he he'
  have hk : (k:ℝ)^2 ≤ (k:ℝ)^ω := by
    by_cases h : k = 0
    · subst k
      simp [Real.zero_rpow (by linarith : ω ≠ 0)]
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le h1 hω.le
  have ht' : r.run.Within T := by
    refine hw.mono (mul_le_mul_of_nonneg_left (add_le_add le_rfl hk) ?_)
    exact mul_nonneg uniformConstant_pos.le (Even.pow_nonneg (by decide : Even 26) _)
  exact ⟨hp.trans (fill_failure r.run.erase (fun x =>
    norm₂ (c.mat *ᵥ x - b) ≤ ε * norm₂ b)),ht',CoinTree.bitsWithin ht'⟩

#print axioms quadratic_solver
#print axioms KE_01
end KE01
