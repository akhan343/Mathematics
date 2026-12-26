module
public import SP03.SymHiddenRows
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NormNum.Prime

/-! Regroup the triangular quadratic sums and recover each grade
from the two orientations of the unprojected form. -/
@[expose] public section
noncomputable section
namespace SP03.SymHidden

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option Elab.async false

abbrev Mv := Fin 21

def low (r : ℕ) : ℕ :=
  (if ((r/8%4=2) ↔ (r%4=2)) then 0 else 2) +
  (if ((r/8<4) ↔ (r%8<4)) then 8 else 0)

private theorem sparse_check : all 64 (fun r => all 21 fun a => all 21 fun b =>
    decide (a ≤ b → coeff Data.quadrics r a b ≠ 0 →
      tag a ^^^ tag b = low r ∨ tag a ^^^ tag b = low r + 16)) = true := by decide +kernel

private theorem low_lt {r : ℕ} : low r < 16 := by
  unfold low
  split_ifs <;> decide

private theorem swap_check : ∀ a b : Fin 21, (tag a.val ^^^ tag b.val < 16) ↔
    (tag a.val < 16 ↔ tag b.val < 16) := by decide +kernel

variable {E : Type} [CommRing E] [Algebra F E]
variable (y : Mv → E)

def reflected (a : Mv) := if tag a.val < 16 then y a else -y a

def summand (r : ℕ) (a b : Mv) :=
  (coeff Data.quadrics r a.val b.val : F) • (y a * y b)

def plain (r : ℕ) := ∑ a : Mv, ∑ b : Mv, if a ≤ b then summand y r a b else 0

omit [Algebra F E] in
private theorem map_flat {α β : Type} (l : List α) (u : α → List β) (f : β → E) :
    ((l.flatMap u).map f).sum = (l.map fun a => ((u a).map f).sum).sum := by
  induction l <;> simp [*]

omit [Algebra F E] in
private theorem sum_filter {α : Type} (l : List α) (p : α → Bool) (f : α → E) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [h,ih]

omit [Algebra F E] in
private theorem map_range (f : ℕ → E) :
    ((List.range 21).map f).sum = ∑ i : Mv, f i.val := by
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_range]

theorem row_sum (r t : ℕ) :
    quadraticRow (RingHom.id F) y r t =
      ∑ a : Mv, ∑ b : Mv,
        if a ≤ b ∧ tag a.val ^^^ tag b.val = t then summand y r a b else 0 := by
  rw [quadraticRow,pairs,map_flat,map_range]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [List.map_map,sum_filter,map_range]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have i : first (a.val + 32*b.val) = a.val := by unfold first; omega
  have j : second (a.val + 32*b.val) = b.val := by unfold second; omega
  have z (c : Mv) : atIndex c.val = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)
  simp only [Function.comp_apply,term,pair,twice,i,j,z,RingHom.id_apply,
    summand,decide_eq_true_eq,Fin.le_def]

theorem decompose {r : ℕ} (hr : r < 64) :
    plain y r = quadraticRow (RingHom.id F) y r (low r) +
      quadraticRow (RingHom.id F) y r (low r+16) ∧
    plain (reflected y) r = quadraticRow (RingHom.id F) y r (low r) -
      quadraticRow (RingHom.id F) y r (low r+16) := by
  have trans (a b : Mv) : summand (reflected y) r a b =
      if tag a.val ^^^ tag b.val < 16 then summand y r a b else -summand y r a b := by
    simp only [summand,reflected,swap_check]
    split_ifs <;> simp_all
    omega
  have s (a b : Mv) := of_decide_eq_true
    (each (each (each sparse_check r hr) a.val a.isLt) b.val b.isLt)
  constructor
  · rw [plain,row_sum,row_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases h : a ≤ b
    · by_cases z : coeff Data.quadrics r a.val b.val = 0
      · simp [summand,z]
      rcases s a b h z with e|e <;> simp [h,e]
    · simp [h]
  · rw [plain,row_sum,row_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases h : a ≤ b
    · by_cases z : coeff Data.quadrics r a.val b.val = 0
      · simp [summand,z]
      rcases s a b h z with e|e <;> simp [h,trans,e,low_lt]
    · simp [h]

theorem component {r : ℕ} (hr : r < 64) (S : Submodule F E)
    (h : plain y r ∈ S) (t : plain (reflected y) r ∈ S) (d : ℕ) :
    quadraticRow (RingHom.id F) y r d ∈ S := by
  obtain ⟨p,q⟩ := decompose y hr
  rw [p] at h
  rw [q] at t
  have twice (u : E) (k : u+u ∈ S) : u ∈ S := by
    have ne : (2:F) ≠ 0 := by decide +kernel
    rw [← two_smul F] at k
    simpa only [inv_smul_smul₀ ne] using S.smul_mem (2:F)⁻¹ k
  by_cases e : d=low r
  · rw [e]
    apply twice
    have a := S.add_mem h t
    convert a using 1
    abel
  by_cases f : d=low r+16
  · rw [f]
    apply twice
    have a := S.sub_mem h t
    convert a using 1
    abel
  rw [row_sum]
  apply S.sum_mem
  intro a _
  apply S.sum_mem
  intro b _
  split
  · next l =>
      have z : coeff Data.quadrics r a.val b.val = 0 := by
        by_contra k
        have u := of_decide_eq_true
          (each (each (each sparse_check r hr) a.val a.isLt) b.val b.isLt)
        exact (u l.1 k).elim (fun j => e (l.2.symm.trans j)) (fun j => f (l.2.symm.trans j))
      simp [summand,z]
  · exact S.zero_mem

#print axioms component
end SP03.SymHidden
