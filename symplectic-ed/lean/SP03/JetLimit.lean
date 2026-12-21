module
public import SP03.JetLimitSequence

/-! Limits of critical matrices over the Hahn field with arbitrary rational step sizes. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix Filter
set_option maxHeartbeats 2200000

variable {m : ℕ} {U A B : Mat m F} {X V Y : ℕ → Mat m F} {p q a : ℚ}

/-- No a priori pole bound or integrality assumption is needed. Both order
sequences can even be chosen independently. -/
theorem critical_limit_cofinal {b c : ℕ → ℚ}
    (i : Precision b) (j : Precision c) (k : ∀ n, critical (V n) (X n))
    (v : ∀ n : ℕ, low (b n) (V n-U)) (step : ∀ n : ℕ, low (c n) (X (n+1)-X n)) :
    ∃ Z, critical U Z ∧ ∀ n : ℕ, low (c n) (Z-X n) := by
  obtain ⟨Z,w,l⟩ := j.assemble step
  exact ⟨Z,closed (i.tends v) w k,l⟩

theorem critical_limit_of_steps (ha : 0 < a) (c : ∀ n, critical (V n) (X n))
    (v : ∀ n : ℕ, low (p+(n:ℚ)*a) (V n-U))
    (step : ∀ n : ℕ, low (q+((n:ℚ)+1)*a) (X (n+1)-X n)) :
    ∃ Z, critical U Z ∧ low (q+a) (Z-X 0) := by
  have j : Precision (fun n : ℕ => q+((n:ℚ)+1)*a) := by
    rw [show (fun n : ℕ => q+((n:ℚ)+1)*a) = (fun n : ℕ => q+a+(n:ℚ)*a) by
      funext n; ring]
    exact affine _ ha
  obtain ⟨Z,k,l⟩ := critical_limit_cofinal (affine p ha) j c v step
  exact ⟨Z,k,by simpa using l 0⟩

/-- Specialization in the form used by the pole-lifting argument. -/
theorem critical_limit (ha : 0 < a) (_hp : 0 ≤ p) (_u : low 0 U) (_x : low q (X 0))
    (c : ∀ n, critical (V n) (X n)) (v : ∀ n : ℕ, low (p+(n:ℚ)*a) (V n-U))
    (step : ∀ n : ℕ, low (q+((n:ℚ)+1)*a) (X (n+1)-X n)) :
    ∃ Z, critical U Z ∧ low (q+a) (Z-X 0) :=
  critical_limit_of_steps ha c v step

#print axioms critical_limit_cofinal
#print axioms critical_limit_of_steps
#print axioms critical_limit

end SP03.Series.Jet
end
