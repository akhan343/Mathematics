module
public import FR09.TwoData
public import FR09.Paley

/-! Intersection data for a product of odd Paley schemes of either type. -/
@[expose] public section
namespace FR09.Cross
abbrev Idx := Fin 3 × Fin 3
def rev (p : ℕ) (t : Fin 3) : Fin 3 := if p%4 = 3 then -t else t
def opp (p q : ℕ) (t : Idx) : Idx := (rev p t.1, rev q t.2)
def count (p : ℕ) (t i j : Fin 3) : ℕ :=
  if t = 0 then (if i = j then (if i = 0 then 1 else p/2) else 0)
  else if i = 0 then (if j = rev p t then 1 else 0)
  else if j = 0 then (if i = t then 1 else 0)
  else if i = rev p t ∧ j = t then
    (if p%4 = 3 then p/4+1 else p/4-1)
  else p/4

def weight (p q : ℕ) (t i j : Idx) :=
  count p t.1 i.1 j.1 * count q t.2 i.2 j.2

noncomputable section
def total (p q : ℕ) (a b : Idx → ℂ) (t : Idx) :=
  ∑ i, ∑ j, (weight p q t i j : ℂ) * (a i * star (a j) + b i * star (b j))

structure Good (p q : ℕ) (a b : Idx → ℂ) : Prop where
  zero : a 0 = 0
  reflection : ∀ i, a (opp p q i) = star (a i)
  unitA : ∀ i, i ≠ 0 → ‖a i‖ = 1
  unitB : ∀ i, ‖b i‖ = 1

end
end FR09.Cross
