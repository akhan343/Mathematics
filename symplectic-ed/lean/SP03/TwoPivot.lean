module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Insert

/-! Elimination of the mixed chart pivots for an arbitrary number of unused indices. -/
@[expose] public section
namespace SP03.Two
open Finset
variable {K : Type*} [Field K] [DecidableEq K]

def edge (s t : K) := -s / t
def ordinary (s t : K) := 1 + edge s t

omit [DecidableEq K] in
private theorem split_edge (s x y t : K) (hx : x ≠ t) (hy : y ≠ t) (h : x ≠ y) :
    ordinary s (x-t)*edge s (y-t) =
      edge s (y-t)*ordinary s (x-y) + edge s (x-t)*edge s (y-x) := by
  have a := sub_ne_zero.mpr hx
  have b := sub_ne_zero.mpr hy
  have c := sub_ne_zero.mpr h
  rw [← neg_sub x y]
  unfold ordinary edge
  field_simp
  ring

theorem partial_fraction (S : Finset K) (s t : K) (ht : t ∉ S) :
    (∏ l ∈ S, ordinary s (l-t)) =
      1 + ∑ l ∈ S, edge s (l-t) * ∏ j ∈ S.erase l, ordinary s (j-l) := by
  induction S using Finset.induction_on generalizing t with
  | empty => simp
  | @insert x S hx ih =>
    simp only [mem_insert, not_or] at ht
    rw [prod_insert hx, sum_insert hx, erase_insert hx, ih t ht.2, ih x hx]
    have h :
        (∑ l ∈ S, edge s (l-t) * ∏ j ∈ (insert x S).erase l, ordinary s (j-l)) =
          ordinary s (x-t) * (∑ l ∈ S, edge s (l-t) * ∏ j ∈ S.erase l, ordinary s (j-l)) -
          edge s (x-t) * (∑ l ∈ S, edge s (l-x) * ∏ j ∈ S.erase l, ordinary s (j-l)) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun l hl => ?_
      have hxl : x ≠ l := fun e => hx (e.symm ▸ hl)
      have hlt : l ≠ t := fun e => ht.2 (e ▸ hl)
      rw [erase_insert_of_ne hxl, prod_insert (fun h => hx (mem_of_mem_erase h)),
        ← mul_assoc (ordinary s (x-t)), split_edge s x l t (Ne.symm ht.1) hlt hxl]
      ring
    rw [h]
    unfold ordinary
    ring

def P (s : K) (S : Finset K) := ∏ l ∈ S, ordinary s l
def Q (s H : K) (S : Finset K) := ∏ l ∈ S, ordinary s (H-l)
def weight (s H : K) (S : Finset K) (l : K) :=
  (∏ j ∈ S.erase l, ordinary s (j-l)) * Q s H (S.erase l)

theorem pivot_first (s H : K) (S : Finset K) (hz : 0 ∉ S) :
    Q s H S + (∑ l ∈ S, weight s H S l * (edge s l * ordinary s (H-l))) =
      P s S * Q s H S := by
  have hp := partial_fraction S s 0 hz
  simp only [sub_zero] at hp
  unfold P
  rw [hp, add_mul, one_mul, sum_mul]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  unfold weight Q
  rw [← prod_erase_mul S (fun j => ordinary s (H-j)) hl]
  ring

theorem pivot_second (s H : K) (S : Finset K) (hh : H ∉ S) (hs : H-s ∉ S) :
    Q s H S + (∑ l ∈ S, weight s H S l * (s/(H-l))) = 1 := by
  have e (l : K) (hl : l ∈ S) : H-l ≠ 0 := sub_ne_zero.mpr fun he => hh (he.symm ▸ hl)
  have f (l : K) (hl : l ∈ S) : l-(H-s) ≠ 0 := sub_ne_zero.mpr fun he => hs (he ▸ hl)
  have g (l : K) (hl : l ∈ S) :
      edge s (l-(H-s))*ordinary s (H-l) = s/(H-l) := by
    have w := e l hl
    have v := f l hl
    unfold ordinary edge
    field_simp
    ring
  have q : (∏ l ∈ S, ordinary s (l-(H-s))) * Q s H S = 1 := by
    unfold Q
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro l hl
    rw [ordinary, add_mul, one_mul, g l hl]
    unfold ordinary edge
    rw [neg_div]
    ring
  rw [partial_fraction S s (H-s) hs, add_mul, one_mul, sum_mul] at q
  rw [← q]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  rw [← g l hl]
  unfold weight Q
  rw [← prod_erase_mul S (fun j => ordinary s (H-j)) hl]
  ring

theorem pivot_tie (s H : K) (S : Finset K) (hz : 0 ∉ S) (hh : H ∉ S) (hs : H-s ∉ S)
    (he : H ≠ s) :
    (∑ l ∈ S, weight s H S l * (edge s l * edge s (H-l))) =
      edge s (H-s) * (P s S * Q s H S - 1) := by
  have e := pivot_first s H S hz
  have f := pivot_second s H S hh hs
  calc
    _ = edge s (H-s) *
        ((∑ l ∈ S, weight s H S l * (edge s l * ordinary s (H-l))) -
         (∑ l ∈ S, weight s H S l * (s/(H-l)))) := by
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun l hl => ?_
      have u : l ≠ 0 := fun h => hz (h ▸ hl)
      have v : H-l ≠ 0 := sub_ne_zero.mpr fun h => hh (h.symm ▸ hl)
      have w := sub_ne_zero.mpr he
      unfold ordinary edge
      field_simp
      ring
    _ = _ := by
      rw [← e]
      congr 1
      exact (sub_eq_sub_iff_add_eq_add.mpr (by rw [← f]; ring))

omit [DecidableEq K] in
theorem pivot_split (s a u H l : K) (ha : a ≠ 0) (hu : u ≠ 0)
    (hl : l ≠ 0) (hp : a ≠ l) (hk : H ≠ l) (sum : H=a+u) :
    edge s l * edge s (a-l) * ordinary s u +
      edge s a * edge s (l-a) * ordinary s (H-l) =
    edge s a * (edge s l * ordinary s (H-l)) +
      edge s u * (edge s l * edge s (H-l)) := by
  have v := sub_ne_zero.mpr hp
  have w := sub_ne_zero.mpr hk
  rw [← neg_sub a l]
  unfold ordinary edge
  field_simp
  rw [sum]
  ring

/-- Singleton block from the zero row and both nonzero charts. Here a is the
height 2x and u is y-x, so H=a+u=x+y. The free product T is suppressed. -/
def singletonWeight (s H a u : K) (S : Finset K) :=
  edge s a * Q s H S + ∑ l ∈ S, weight s H S l *
    (edge s l * edge s (a-l) * ordinary s u +
      edge s a * edge s (l-a) * ordinary s (H-l))

theorem pivot_singleton (s H a u : K) (S : Finset K)
    (hz : 0 ∉ S) (hh : H ∉ S) (hs : H-s ∉ S) (he : H ≠ s)
    (ha : a ≠ 0) (hu : u ≠ 0) (hp : a ∉ S) (sum : H=a+u) :
    singletonWeight s H a u S = edge s a * (P s S * Q s H S) +
      edge s u * (edge s (H-s) * (P s S * Q s H S - 1)) := by
  rw [← pivot_tie s H S hz hh hs he, ← pivot_first s H S hz, mul_add, add_assoc,
    mul_sum, mul_sum, ← sum_add_distrib]
  unfold singletonWeight
  congr 1
  refine sum_congr rfl fun l hl => ?_
  rw [pivot_split s a u H l ha hu (fun e => hz (e ▸ hl))
    (fun e => hp (e.symm ▸ hl)) (fun e => hh (e.symm ▸ hl)) sum]
  ring

omit [DecidableEq K] in
theorem pivot_normalize (s H R Z : K) (hn : H ≠ 0) (he : H ≠ s) :
    R * ordinary s H * (edge s (H-s) * (Z-1)) =
    edge s H * (R*Z-R) := by
  have := sub_ne_zero.mpr he
  unfold ordinary edge
  field_simp
  ring

omit [DecidableEq K] in
/-- The two possible orders of the middle tensor cells. -/
theorem pivot_shuffle (p q A B : K) (hp : p ≠ 0) (hq : q ≠ 0) (he : p ≠ q) :
    (p*q)*(A/(p*(q-p))+B/(q*(p-q))) = (q*A-p*B)/(q-p) := by
  have := sub_ne_zero.mpr (Ne.symm he)
  rw [← neg_sub q p]
  field_simp
  ring

end SP03.Two
