module
public import FR09.TwoData

@[expose] public section
namespace FR09.Two
abbrev Dir := Idx → Fin 8 → ℝ
abbrev X := Fin 8 → ℝ
def pos (i : ℕ) : Idx := (⟨(i/3)%3, by omega⟩, ⟨i%3, by omega⟩)
def shift (i : ℕ) : Idx := pos (if i < 2 then 1 else (i/2+2))
def imag (i : ℕ) := i%2 == 1

noncomputable section
def deriv (m n : ℕ) (a : Idx → ℂ) (A : Dir) (t : Idx) (l : Fin 8) :=
  ∑ i, ∑ j, (weight m n t i j : ℂ) * (a i * star (a j) *
    (2 * Complex.I * (↑(A i l - A j l) : ℂ)))

structure Ready (m n : ℕ) (a b : Idx → ℂ) (A B : Dir) : Prop where
  good : Good a b
  paired : ∀ i l, A (opp i) l = - A i l
  boundA : ∀ i l, |A i l| ≤ 100
  boundB : ∀ i l, |B i l| ≤ 100
  res : ∀ i : Fin 8, |Orbit.part (imag i.val) (total m n a b (shift i.val))| ≤ 1/(10^21:ℝ)
  jac : ∀ i l : Fin 8, |Orbit.part (imag i.val)
    (deriv m n a A (shift i.val) l + deriv m n b B (shift i.val) l) -
    (if i = l then 1 else 0)| ≤ 1/(10^4:ℝ)

end
end FR09.Two
