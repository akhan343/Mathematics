module
public import SP03.SymAffineHighFold
public import SP03.SymAffineHighFourCheck

/-! The ordered degree-five slots. Index zero is the homogenizer and
acts by one. Indices one through eleven are the fixed chart variables.
The plan leaves 5670 ordered slots before the next elimination. -/
@[expose] public section
namespace SP03.SymAffine.High.Quintic
open _root_.SP03.SymAffine.High.Dense
open Quartic (Actions)
open SymHidden (row)

def cut (j : ℕ) := if j=0 then 1854 else if j=1 then 1421 else if j=2 then 1042
  else if j=3 then 714 else if j=4 then 434 else if j=5 then 199 else if j=6 then 6 else 0

def start (j : ℕ) := if j=6 then 148 else 0

def plan (B : Actions) : Plan where
  width := 1854
  cut := cut
  block := fun i j =>
    (((B (i-1)).toList).drop (start j)).take (cut j - cut (j+1))

def cross (B : Actions) (i j l r : ℕ) :=
  if r = j then row (B (i-1)) l
  else if r = i then mix 1854 1008 0 (row (B (j-1)) l)
  else 0

def relation (B : Actions) (i j l : ℕ) :=
  (plan B).fold 12 (cross B i j l)

theorem size (B : Actions) : (plan B).size 12 = 5670 := by simp [Plan.size,plan,cut]
end SP03.SymAffine.High.Quintic
end
