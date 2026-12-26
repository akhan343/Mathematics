module
public import SP03.SymAffineHighSextic

/-! Combine the commuting pairs before ordering the sextic slots.
For a fixed pair the same weights apply to the two action tables.
This avoids storing several thousand ordered commutator vectors. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.High.Sextic
open _root_.SP03.SymAffine.High.Dense
open SymHidden (row F)
open Quartic (Actions)
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

abbrev Weights := ℕ → ℕ

def joinRows (u v : Weights) (i : ℕ) :=
  if v i = 0 then u i else if u i = 0 then v i else mix 4226 1 (u i) (v i)

def times (D : Actions) (s : Section) (w i : ℕ) :=
  product 4226 w (s.rows (D i).toList)

def pair (D : Actions) (s : Section) (w i j t : ℕ) :=
  if t=j then times D s w i
  else if t=i then mix 4226 1008 0 (times D s w j)
  else 0

structure Balanced (v : Weights) : Prop where
  good : ∀ i<7, Good 4226 (v i)
  zero : (∑ i : Fin 7, x i.val * eval 4226 (v i.val) A5) = 0

variable {D : Actions} {s : Section} {w i j : ℕ} {u v : Weights}

theorem Balanced.join (hu : Balanced u) (hv : Balanced v) : Balanced (joinRows u v) := by
  have eq (i : ℕ) (hi : i<7) :
      Good 4226 (joinRows u v i) ∧ eval 4226 (joinRows u v i) A5 =
        eval 4226 (u i) A5 + eval 4226 (v i) A5 := by
    have a := hu.good i hi
    have b := hv.good i hi
    rw [joinRows]
    split
    next e => exact ⟨a,by rw [e,eval_zero,add_zero]⟩
    split
    next e => exact ⟨b,by rw [e,eval_zero,zero_add]⟩
    exact ⟨(mix_ok a b (by decide : 1 ≤ 16000)).1,
      by rw [eval_mix a b (by decide),Nat.cast_one,one_smul]⟩
  refine ⟨fun i hi => (eq i hi).1,?_⟩
  have e (i : Fin 7) := (eq i.val i.isLt).2
  simp only [e,mul_add,Finset.sum_add_distrib,hu.zero,hv.zero,add_zero]

theorem Correct.times_ok (h : Correct D) (f : s.Fits 1854) (a : s.size ≤ 16000)
    (g : Good s.size w) (hi : 0 < i) (ui : i<7) :
    Good 4226 (times D s w i) ∧
      eval 4226 (times D s w i) A5 = x i * eval s.size w (A4 ∘ s.loc) := by
  have r := h.table i hi ui
  have t := Section.table r f
  refine ⟨(Dense.product_ok t g a).1,?_⟩
  rw [times,eval_product t g a,mul_eval]
  refine eval_congr (fun _ _ => rfl) fun l hl => ?_
  rw [Section.at_row r f hl,index_toList,Function.comp_apply,
    h.action i hi ui _ (Section.limit f hl)]

theorem Correct.pair_ok (h : Correct D) (f : s.Fits 1854) (a : s.size ≤ 16000)
    (g : Good s.size w) (hj : 0 < j) (lt : j < i) (ui : i<7) :
    Balanced (pair D s w i j) := by
  have ai := h.times_ok f a g (lt_of_le_of_lt (Nat.zero_le _) lt) ui
  have aj := h.times_ok f a g hj (lt.trans ui)
  constructor
  · intro t _
    rw [pair]
    split
    · exact ai.1
    split
    · exact (mix_ok (good_zero _) aj.1 (by decide : 1008 ≤ 16000)).1
    exact good_zero _
  let u : Fin 7 := ⟨i,ui⟩
  let v : Fin 7 := ⟨j,lt.trans ui⟩
  let y := eval s.size w (A4 ∘ s.loc)
  let z := x j * (x i * y)
  have e (r : Fin 7) : x r.val * eval 4226 (pair D s w i j r.val) A5 =
      (if r=v then z else 0) + (if r=u then -z else 0) := by
    have eq1 : r=v ↔ r.val=j := Fin.val_inj.symm
    have eq2 : r=u ↔ r.val=i := Fin.val_inj.symm
    simp only [eq1,eq2,pair]
    by_cases hr : r.val = j
    · rw [ite_eq_left hr,ite_eq_left hr,ite_eq_right (by omega : ¬r.val=i),add_zero,hr,ai.2]
    rw [ite_eq_right hr,ite_eq_right hr,zero_add]
    by_cases hr' : r.val = i
    · have neg : (1008:F) = -1 := by decide +kernel
      rw [ite_eq_left hr',ite_eq_left hr',hr',eval_mix (good_zero _) aj.1 (by decide),
        eval_zero,zero_add,aj.2]
      change x i * ((1008:F) • (x j * y)) = -z
      rw [neg,neg_smul,one_smul]
      exact (mul_neg _ _).trans (congrArg Neg.neg (mul_left_comm _ _ _))
    rw [ite_eq_right hr',ite_eq_right hr',eval_zero,mul_zero]
  simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,add_neg_cancel]

#print axioms Correct.pair_ok
end SP03.SymAffine.High.Sextic
end
