module
public import RA17.Seven.Defs
import Mathlib.Tactic

/-!
A finite certificate for all reversal-symmetric band sets. The number
of useful projections is counted after permuting rows and columns.
-/
@[expose] public section
namespace RA17.Seven
open Finset

def need (T : Finset (Fin 13)) := ∑ z ∈ T, quota z

def ok (U V : Perm) (T : Finset (Fin 13)) : Prop :=
  cost U V T ≤ need T + if T ⊆ {6} then 0 else 1

instance (U V : Perm) (T : Finset (Fin 13)) : Decidable (ok U V T) := by
  unfold ok
  infer_instance

def mask (a b c d e f g : Bool) : Finset (Fin 13) :=
  univ.filter (fun i => ![g,f,e,d,c,b,a,b,c,d,e,f,g] i = true)

def cert0 : Perm := Equiv.refl _

def cert1 : Perm where
  toFun := ![0, 1, 2, 3, 4, 6, 5]
  invFun := ![0, 1, 2, 3, 4, 6, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def cert2 : Perm where
  toFun := ![0, 1, 2, 4, 6, 5, 3]
  invFun := ![0, 1, 2, 6, 3, 5, 4]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def cert3 : Perm where
  toFun := ![0, 3, 6, 2, 1, 4, 5]
  invFun := ![0, 4, 3, 1, 5, 6, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def cert4 : Perm where
  toFun := ![0, 4, 5, 3, 1, 2, 6]
  invFun := ![0, 4, 5, 3, 1, 2, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def cert5 : Perm where
  toFun := ![2, 3, 4, 5, 0, 1, 6]
  invFun := ![4, 5, 0, 1, 2, 3, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def cert6 : Perm where
  toFun := ![3, 4, 5, 6, 0, 1, 2]
  invFun := ![4, 5, 6, 0, 1, 2, 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def cert7 : Perm where
  toFun := ![1, 2, 3, 4, 5, 0, 6]
  invFun := ![5, 0, 1, 2, 3, 4, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def cert8 : Perm where
  toFun := ![2, 3, 4, 5, 6, 0, 1]
  invFun := ![5, 6, 0, 1, 2, 3, 4]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def cert9 : Perm where
  toFun := ![3, 4, 5, 2, 6, 0, 1]
  invFun := ![5, 6, 3, 0, 1, 2, 4]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

set_option maxHeartbeats 0 in
private theorem masks (a b c d e f g : Bool) :
    ∃ U V, ok U V (mask a b c d e f g) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert9,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert7,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert8,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert5,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert2,cert4,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert5,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert6,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert1,cert3,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert6,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert5,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel
  · refine ⟨cert0,cert0,?_⟩
    cases f <;> cases g <;> decide +kernel

theorem table (T : Finset (Fin 13)) (h : ∀ z : Fin 13, z.rev ∈ T ↔ z ∈ T) :
    ∃ U V, cost U V T ≤ need T + if T ⊆ {6} then 0 else 1 := by
  let b (z : Fin 13) := decide (z ∈ T)
  have he : T = mask (b 6) (b 5) (b 4) (b 3) (b 2) (b 1) (b 0) := by
    ext z
    rw [mask,mem_filter]
    simp only [mem_univ,true_and]
    fin_cases z
    all_goals first | exact decide_eq_true_iff.symm
                    | apply Iff.trans _ decide_eq_true_iff.symm
    · exact h 5
    · exact h 4
    · exact h 3
    · exact h 2
    · exact h 1
    · exact h 0
  have ht := masks (b 6) (b 5) (b 4) (b 3) (b 2) (b 1) (b 0)
  rw [← he] at ht
  exact ht

#print axioms table
end RA17.Seven
