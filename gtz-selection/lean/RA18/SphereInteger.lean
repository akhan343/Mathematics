module
public import RA18.SphereRules
@[expose] public section

/-! From interval wall systems to the integer subdivision checker. -/
open Matrix Finset RA18.NearTetra

namespace RA18.Sphere.Fixed
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

def signs (i j : Bool) : Idx → Bool := ![true,i,j]

def initNet (i j : Bool) (N : IM) : Upper := Matrix.of fun a b =>
  (if signs i j a = signs i j b then N a b else -(N a b)).hi

def rootsPass (W : List IM) := [false,true].all fun i => [false,true].all fun j =>
  buffered 26 ((W.map (initNet i j)).map pack)

def impossible (W : List IM) (t : IT) := W.any fun N =>
  all3 fun i => all3 fun j => decide ((pairI N (raw t i j)).hi < 0)

variable {P : Vec → Prop} {W : List IM} {v : Vec} {t : IT}

lemma root_sign (i j : Bool) (a : Idx) : root i j a = sign (signs i j a) • e a := by
  fin_cases a <;> cases i <;> cases j <;> simp [root,signs,sign]

lemma root_eval (i j : Bool) (a b : Idx) (M : Mat) :
    form M (root i j a) (root i j b) =
      if signs i j a=signs i j b then M a b else -M a b := by
  rw [root_sign,root_sign,form_scale,form_e_e]
  cases signs i j a <;> cases signs i j b <;> simp [sign]

lemma val_bound {n : ℤ} {x : ℝ} (h : x ≤ val n) : (Q:ℝ)*x ≤ n := by
  rw [val,le_div_iff₀ QR,mul_comm] at h
  exact h

theorem Rules.net (h : Rules P W) (i j : Bool) :
    Valid P (root i j) Q (W.map (initNet i j)) := by
  intro U hU
  obtain ⟨N,hN,rfl⟩ := List.mem_map.mp hU
  obtain ⟨M,hm,_,hf⟩ := h N hN
  refine ⟨M,hm,fun a b => ?_⟩
  rw [root_eval,initNet,Matrix.of_apply]
  split
  · exact val_bound (hf a b).2
  · exact val_bound (hf a b).neg.2

theorem Rules.noDirection (h : Rules P W) (he : rootsPass W=true) : NoDirection P := by
  simp only [rootsPass,List.all_eq_true,buffered_eq] at he
  intro i j
  exact ⟨26,Q,W.map (initNet i j),QR,h.net i j,
    he i (by cases i <;> simp) j (by cases j <;> simp)⟩

theorem Rules.possible (h : Rules P W) (hv : Ray (triangle t) v) (hp : P v) :
    impossible W t = false := by
  by_contra! he
  obtain ⟨N,hN,ht⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false he)
  obtain ⟨M,hm,hs,hf⟩ := h _ hN
  apply (hm _ hp).not_gt
  apply hv.negative
  simp only [all3_iff,decide_eq_true_eq] at ht
  intro i j
  have hu := (hf.pair hs (raw_ok t i j)).2
  exact hu.trans_lt (by rw [← val_zero]; exact val_lt.mpr (ht i j))

#print axioms Rules.noDirection
#print axioms Rules.possible
end RA18.Sphere.Fixed
