module
public import FR09.Contraction

/-! Square right-inverse certificates on multiplier orbits. -/
@[expose] public section
noncomputable section
namespace FR09.Orbit
variable {d k : ℕ} [NeZero d]
abbrev Group (d : ℕ) := ZMod d
abbrev Point (k : ℕ) := Fin k → ℝ
abbrev Row (d k : ℕ) := Group d → Point k

def part (im : Bool) (z : ℂ) : ℝ := if im then z.im else z.re

def step (a : Group d → ℂ) (A : Row d k) (x : Point k) (j : Group d) : ℂ :=
  a j * Cert.q (∑ l, A j l * x l)

def deriv (a : Group d → ℂ) (A : Row d k) (s : Group d) (l : Fin k) : ℂ :=
  ∑ j, (a j * star (a (j+s))) * (2 * Complex.I * (↑(A j l - A (j+s) l) : ℂ))

def Ready (a b : Group d → ℂ) (A B : Row d k) (s : Fin k → Group d) (im : Fin k → Bool) : Prop :=
  Admissible a b ∧ (∀ j l, A (-j) l = - A j l) ∧
  (∀ j l, |A j l| ≤ 100) ∧ (∀ j l, |B j l| ≤ 100) ∧
  (∀ i, |part (im i) (corr a b (s i))| ≤ 1/(10^21:ℝ)) ∧
  (∀ i l, |part (im i) (deriv a A (s i) l + deriv b B (s i) l) -
    (if i = l then 1 else 0)| ≤ 1/(10^4:ℝ))

def Covers (a b : Group d → ℂ) (A B : Row d k) (s : Fin k → Group d) (im : Fin k → Bool) : Prop :=
  ∀ x : Point k, (∀ i, part (im i) (corr (step a A x) (step b B x) (s i)) = 0) →
    ∀ t : Group d, t ≠ 0 → corr (step a A x) (step b B x) t = 0

end FR09.Orbit
