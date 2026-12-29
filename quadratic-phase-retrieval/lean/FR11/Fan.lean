module
public import FR11.FanMaps
public import FR11.General

/-!
# Universal real lower bounds

A combinatorial proof of the classical power-of-two lower bounds for
symmetric nonsingular bilinear maps. The bounds apply with no restrictions
on the signatures of the measurement matrices.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
open Matrix
variable {d m : ℕ}

def fromFamily (A : Family ℝ d m) (hA : ∀ j, (A j).IsHermitian)
    (h : Retrieves A) : SymmetricMap d m where
  F p j := p.1 ⬝ᵥ (A j *ᵥ p.2)
  cont := by unfold dotProduct mulVec; fun_prop
  swap x y := funext fun j => bilinear_symm (hA j) x y
  neg x y := funext fun _ => neg_dotProduct _ _
  regular x y hx hy e :=
    ((retrieves_iff_nonsingular hA).mp h x y (fun j => congrFun e j)).elim hx hy

theorem lower_power (e : ℕ) (hd : 2^(e+1) < d) :
    2*2^(e+1)+1 ≤ minimum ℝ d := by
  obtain ⟨A,hA,h⟩ := minimum_feasible (𝕜 := ℝ) (d := d)
  obtain ⟨i,hi⟩ : ∃ i : ℕ, i+1 = 2^(e+1) := ⟨2^(e+1)-1, by
    have : 0 < (2:ℕ)^(e+1) := by positivity
    omega⟩
  rw [← hi]
  obtain ⟨h₁,h₂⟩ := power_of_two e hi
  exact (fromFamily A hA h).lower (by omega) h₁ h₂

theorem lower_power_extra (e : ℕ) (hd : 2^(e+1)+1 < d) :
    2*2^(e+1)+2 ≤ minimum ℝ d := by
  obtain ⟨A,hA,h⟩ := minimum_feasible (𝕜 := ℝ) (d := d)
  obtain ⟨i,hi⟩ : ∃ i : ℕ, i+1 = 2^(e+1) := ⟨2^(e+1)-1, by
    have : 0 < (2:ℕ)^(e+1) := by positivity
    omega⟩
  rw [← hi]
  obtain ⟨h₁,h₂⟩ := power_of_two e hi
  exact (fromFamily A hA h).lower_extra (by omega) h₁ h₂

theorem seven_lower : 10 ≤ minimum ℝ 7 := lower_power_extra 1 (by decide)
theorem eight_lower : 10 ≤ minimum ℝ 8 := lower_power_extra 1 (by decide)

#print axioms SymmetricMap.lower
#print axioms SymmetricMap.lower_extra
#print axioms lower_power
#print axioms lower_power_extra
#print axioms seven_lower
#print axioms eight_lower

end FR11.Fan
