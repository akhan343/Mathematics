module
public import FR09.CrossData

@[expose] public section
namespace FR09.Cross
abbrev Dir := Idx → Fin 8 → ℝ
abbrev X := Fin 8 → ℝ
def pos (i : ℕ) : Idx := (⟨(i/3)%3, by omega⟩, ⟨i%3, by omega⟩)
def shift (p q i : ℕ) := pos (if q%4 = 3 then (if i < 2 then 1 else i/2+2)
  else if p%4 = 3 then (if i < 2 then i+1 else i/2+2) else i+1)
def imag (p q i : ℕ) := (q%4 == 3 || (p%4 == 3 && decide (2 ≤ i))) && i%2 == 1

noncomputable section
def deriv (m n : ℕ) (a : Idx → ℂ) (A : Dir) (t : Idx) (l : Fin 8) :=
  ∑ i, ∑ j, (weight m n t i j : ℂ) * (a i * star (a j) *
    (2 * Complex.I * (↑(A i l - A j l) : ℂ)))

structure Ready (m n : ℕ) (a b : Idx → ℂ) (A B : Dir) : Prop where
  good : Good m n a b
  paired : ∀ i l, A (opp m n i) l = - A i l
  boundA : ∀ i l, |A i l| ≤ 100
  boundB : ∀ i l, |B i l| ≤ 100
  res : ∀ i : Fin 8, |Orbit.part (imag m n i.val) (total m n a b (shift m n i.val))| ≤ 1/(10^21:ℝ)
  jac : ∀ i l : Fin 8, |Orbit.part (imag m n i.val)
    (deriv m n a A (shift m n i.val) l + deriv m n b B (shift m n i.val) l) -
    (if i = l then 1 else 0)| ≤ 1/(10^4:ℝ)

end
end FR09.Cross
