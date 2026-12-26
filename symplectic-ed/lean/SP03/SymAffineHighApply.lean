module
public import SP03.SymAffineHighOrdinary
public import SP03.SymAffineNextBeta

/-! The last 3423 ordinary slots are exactly the retained quintics and
all the shorter representatives. Reducing the remaining 803 slots modulo
the quartic sector proves the full quintic span. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.High
open _root_.SP03.SymAffine.High.Dense
open SymHidden (row)
open SymRank
open _root_.SP03.SymmetricCut.Compressed.Pencil
open Next.Beta (P)
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

theorem x_fixed (i : Fin 11) : x (i.val+1) = g i := by
  have e : Quartic.name i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [x,ite_eq_right (by omega : ¬i.val+1=0),Nat.add_sub_cancel,e]

theorem same_low (t : ℕ) (ht : t<1569) : A5 (803+t) = P t := by
  let r : Fin 3423 := ⟨t,by omega⟩
  have eq : P t = image (low r) := by simp only [P,r,Nat.mod_eq_of_lt (by omega : t<3423)]
  have e : Quintic.free (803+t) = 2247+t := by unfold Quintic.free;split_ifs <;> omega
  rw [eq,A5,Function.comp_apply,e]
  by_cases h : t<148
  · let j : Fin 1854 := ⟨894+t,by omega⟩
    have hj : j.val < Quintic.cut 2 := by change 894+t < 1042;omega
    rw [show 2247+t = Quintic.pos 2+j.val by change 2247+t=1353+(894+t);omega,
      Quintic.slot 2 (by decide) _ hj,extract1 j r h rfl]
    rfl
  let j : Fin 1854 := ⟨t-148,by omega⟩
  have hj : j.val < 1421 := by change t-148<1421;omega
  rw [show 2247+t = Quintic.pos 1+j.val by change 2247+t=2395+(t-148);omega,
    Quintic.slot 1 (by decide) _ hj,extract0 j r hj (by simp only [j,r];omega)]
  rfl

theorem same_tail (t : ℕ) (ht : t<1854) : A5 (2372+t) ∈ sector 4 := by
  rw [Quintic.A5_tail t ht]
  exact four_in ⟨t,ht⟩

def Relations (C : Array ℕ) :=
  ∀ i<803, A5 i - eval 1569 (row C i) P ∈ sector 4

theorem all_low {C : Array ℕ} (h : Relations C) (i : ℕ) (hi : i<4226) :
    A5 i ∈ lowSpace := by
  have up : sector 4 ≤ lowSpace := Next.fourth.trans
    (list_le fun j => in_list k (image ∘ low) ⟨1569+j.val,by omega⟩)
  have mem (t : ℕ) : P t ∈ lowSpace := in_list k (image ∘ low) ⟨t%3423,by omega⟩
  by_cases a : i<803
  · have e : eval 1569 (row C i) P ∈ lowSpace :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mem _)
    exact (sub_add_cancel _ _ : A5 i - eval 1569 (row C i) P + eval 1569 (row C i) P =
      A5 i) ▸ lowSpace.add_mem (up (h i a)) e
  by_cases b : i<2372
  · rw [show i = 803 + (i-803) by omega,same_low _ (by omega)]
    exact mem _
  rw [show i = 2372 + (i-2372) by omega]
  exact up (same_tail _ (by omega))

theorem apply_fifth {D : Quartic.Actions} {C : Array ℕ}
    (h : Quintic.Acting D) (r : Relations C) : U₅ ≤ lowSpace := by
  refine five_into Next.fourth le_rfl ?_
  intro i j hj
  have bound : i.val+1 < 7 := by unfold count5 at hj;split_ifs at hj <;> omega
  have e := h (i.val+1) (by omega) bound j.val j.isLt
  rw [x_fixed] at e
  change g i * A4 j.val ∈ lowSpace
  rw [e]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (all_low r _ t.isLt)

#print axioms apply_fifth
end SP03.SymAffine.High
end
