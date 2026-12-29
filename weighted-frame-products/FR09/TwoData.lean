module
public import FR09.Orbit
public import FR09.SkewDouble

/-! The two nontrivial relations on each skew core are interchanged by reversal. -/
@[expose] public section
namespace FR09.Two
abbrev Idx := Fin 3 × Fin 3
def rev (t : Fin 3) : Fin 3 := -t
def opp (t : Idx) : Idx := (rev t.1, rev t.2)
def count (n : ℕ) (t i j : Fin 3) : ℕ :=
  if t = 0 then (if i = j then (if i = 0 then 1 else 2*n+1) else 0)
  else if i = 0 then (if j = rev t then 1 else 0)
  else if j = 0 then (if i = t then 1 else 0)
  else if i = rev t ∧ j = t then n+1 else n

def weight (m n : ℕ) (t i j : Idx) :=
  count m t.1 i.1 j.1 * count n t.2 i.2 j.2

noncomputable section
def total (m n : ℕ) (a b : Idx → ℂ) (t : Idx) :=
  ∑ i, ∑ j, (weight m n t i j : ℂ) * (a i * star (a j) + b i * star (b j))

structure Good (a b : Idx → ℂ) : Prop where
  zero : a 0 = 0
  reflection : ∀ i, a (opp i) = star (a i)
  unitA : ∀ i, i ≠ 0 → ‖a i‖ = 1
  unitB : ∀ i, ‖b i‖ = 1

end
end FR09.Two
