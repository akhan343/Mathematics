module
public import SP03.SymAffineHighSection
public import SP03.SymAffineHighOrdinary

/-! Sextic products are ordered into 3377 slots of degree six followed
by 4226 ordinary representatives of degree at most five. The second
invariant has a skipped interval and the third has two smaller gaps. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.High.Sextic
open _root_.SP03.SymAffine.High.Dense
open SymHidden (row)
open Quartic (Actions)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

def cut (j : ℕ) := if j=0 then 4226 else if j=1 then 2372 else if j=2 then 951
  else if j=3 then 54 else 0

def group (j : ℕ) :=
  if j=0 then Section.single 0 1854 else if j=1 then Section.single 0 1421
  else if j=2 then Section.single 145 897 else if j=3 then (⟨654,15,674,2,677,37⟩ : Section)
  else Section.single 0 0

def plan (D : Actions) : Plan where
  width := 4226
  cut := cut
  block := fun i j => (group j).rows (D i).toList

theorem size (D : Actions) : (plan D).size 7 = 7603 := by simp [Plan.size,plan,cut]

theorem limits (j : ℕ) (hj : j < 7) :
    cut (j+1) ≤ cut j ∧ (group j).Fits 1854 ∧ (group j).size = cut j - cut (j+1) := by
  interval_cases j <;> simp only [Section.Fits] <;> decide

theorem first (j : ℕ) (hj : j < 7) (t : ℕ) (ht : t < cut j - cut (j+1)) :
    A5 (cut (j+1)+t) = x j * A4 ((group j).loc t) := by
  have a : j < 4 := by interval_cases j <;> simp [cut] at ht ⊢
  have f : Quintic.free (cut (j+1)+t) = Quintic.pos j + (group j).loc t ∧
      (group j).loc t < Quintic.cut j := by
    interval_cases j <;>
      simp [cut,group,Section.single,Section.loc,Quintic.cut,Quintic.pos,Quintic.free] at ht ⊢ <;>
      split_ifs <;> omega
  rw [A5,Function.comp_apply,f.1,Quintic.slot j hj _ f.2]

structure Correct (D : Actions) : Prop where
  table : ∀ i, 0 < i → i<7 → Table 1854 4226 (D i).toList
  action : Quintic.Acting D

variable {D : Actions}

theorem Correct.sound (h : Correct D) : (plan D).Sound x A5 7 := by
  refine ⟨rfl,by change 4226 ≤ 16000; decide,fun i hi => (limits i hi).1,?_,?_⟩
  · intro i hi j hj
    change Table (cut j - cut (j+1)) 4226 ((group j).rows (D i).toList)
    rw [← (limits j (by omega)).2.2]
    exact Section.table (h.table _ (by omega) hi) (limits j (by omega)).2.1
  intro i hi j hj t ht
  change t < cut j - cut (j+1) at ht
  have hs := (limits j (by omega)).2
  have u : t < (group j).size := hs.2.symm ▸ ht
  have e := Section.at_row (h.table i (by omega) hi) hs.1 u
  change x i * A5 (cut (j+1)+t) = _
  rw [first _ (by omega) _ ht,mul_left_comm,h.action _ (by omega) hi _ (Section.limit hs.1 u)]
  exact congrArg (fun w => x j * eval 4226 w A5) (e.trans (index_toList _ _)).symm

theorem tail (D : Actions) (t : ℕ) (ht : t<4226) : (plan D).slots x A5 7 (3377+t) = A5 t := by
  simp [Plan.slots,plan,cut]
  split_ifs <;> first | omega | (simp [x]; congr 1; omega)

#print axioms Correct.sound
#print axioms tail
end SP03.SymAffine.High.Sextic
end
