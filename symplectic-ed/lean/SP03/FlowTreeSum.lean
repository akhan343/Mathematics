module
public import SP03.FlowTreeFiber

/-! The complete sum over affine vertices agrees with contraction and with the order sum in Section 22. -/
@[expose] public section
noncomputable section
namespace SP03.CaseFlow
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {α ι K : Type*} [Field K]
namespace Arrangement

variable [DecidableEq α] [DecidableEq ι] {f : Arrangement α ι K} {x y : α} {i j : ι}
    {l : List α} {P Q : α → ℚ} {t : Finset ι}

theorem terminal (z : α → K) (v : f.Valid l)
    (d : ∀ a ∈ l, ∀ b ∈ l, a=b) : f.value z l = 1 := by
  have n : f.edges = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i e
    obtain ⟨h,k,r⟩ := v i e
    exact r (d _ h _ k)
  have e : f.vertices l = {∅} := by
    ext t
    rw [mem_vertices,mem_singleton]
    constructor
    · rintro ⟨_,P,rfl⟩
      simp [tight,n]
    rintro rfl
    exact ⟨fun u _ a h b k => congrArg u (d _ h _ k),0,by simp [tight,n]⟩
  simp [value,e,term,n]

/-- The total contribution of the actual finite rigid tie sets, for arbitrary affine
offsets with independent tight equations, equals the sum at infinity over all orders. -/
theorem value_words (z : α → K) (u : Function.Injective z) (v : f.Valid l)
    (n : l.Nodup) (s : f.Simple) : f.value z l = words z l f.walls := by
  induction l generalizing f with
  | nil => rw [terminal z v (by simp)]; simp [words,orders,score]
  | cons x l ih =>
    obtain ⟨h,d⟩ := List.nodup_cons.mp n
    by_cases b : l=[]
    · subst l
      rw [terminal z v (by simp)]
      simp [words,orders,insertions,score,row,gap]
    rw [expansion z v s h b u,first_step z x _ f.walls b n u,← List.sum_toFinset _ d]
    refine sum_congr rfl ?_
    intro y w
    have m := List.mem_toFinset.mp w
    have p : x ≠ y := by rintro rfl; contradiction
    rw [← collapse z s p,sum_mul]
    refine sum_congr rfl ?_
    intro i r
    rw [ih (cut_valid v m _) d (cut_simple s p r),words_cut z v n m]

theorem value_contract (z : α → K) (u : Function.Injective z) (v : f.Valid l)
    (n : l.Nodup) (s : f.Simple) : f.value z l = contract z l f.walls :=
  (value_words z u v n s).trans (contract_eq z l f.walls n u).symm

/-- Perturbing the offsets of the walls, even across a change of the tree list,
does not change the sum at simple arrangements. -/
theorem value_shift (z : α → K) (u : Function.Injective z) (v : f.Valid l)
    (n : l.Nodup) (s : f.Simple) (c : ι → ℚ) (r : ({f with c} : Arrangement α ι K).Simple) :
    f.value z l = ({f with c} : Arrangement α ι K).value z l := by
  rw [value_words z u v n s, value_words z u (f:={f with c}) v n r]
  rfl

end Arrangement

end SP03.CaseFlow
end
