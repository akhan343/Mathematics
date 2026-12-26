module
public import SP03.SymRankEquality
public import SP03.SymAffineStep

/-! Exact sizes at the last steps. In degree six the first minor
recovers the 220 new generators. In degree seven the second minor
shows that at most nine further products can occur. Equality at
the marked prime forces both increments to be attained. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine
open Module SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber
open _root_.SP03.SymmetricCut.Compressed.Pencil
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

private theorem project_le (n : ℕ) : sector n ≤ imageSpace := by
  rintro _ ⟨a,_,rfl⟩
  exact ⟨a,rfl⟩

private theorem step6 : sector 6 = step g U₅ := recurrence 3

private theorem step7 : sector 7 = step g (sector 6) := recurrence 4

private theorem full_sixth (r : Inputs Marked.chart) :
    sector 6 = U₅ ⊔ listSpan k r.p := by
  rw [step6]
  apply le_antisymm r.cover
  refine sup_le le_sup_left (recover_list First.nonzero fun i => ?_)
  have a : g 0 * r.u i ∈ step g U₅ := step_times (r.u_mem i) 0
  exact ((step g U₅).sub_mem_iff_right a).mp (Submodule.mem_sup_left (r.left i))

def finalProducts (r : Inputs Marked.chart) (i : Fin 9) := g 0 * (g 1 * r.t i)

private theorem included (r : Inputs Marked.chart) :
    sector 6 ⊔ listSpan k (finalProducts r) ≤ sector 7 := by
  rw [step7]
  refine sup_le le_sup_left (list_le fun i => step_times ?_ 0)
  rw [step6]
  exact step_times (r.t_mem i) 1

theorem stabilized (r : Inputs Marked.chart) :
    imageSpace = sector 6 ⊔ listSpan k (finalProducts r) := by
  refine le_antisymm ?_ ((included r).trans (project_le 7))
  rw [full_sixth r]
  let V := U₅ ⊔ listSpan k r.p
  let W := V ⊔ listSpan k (finalProducts r)
  let x := g 0
  let y := g 1
  let s : Unit → Alg := fun _ => x
  have vw : V ≤ W := le_sup_left
  have f : V ≤ step s U₅ := by
    refine sup_le le_sup_left (recover_list First.nonzero fun i => ?_)
    have a : x * r.u i ∈ step s U₅ := step_times (r.u_mem i) ()
    exact ((step s U₅).sub_mem_iff_right a).mp (Submodule.mem_sup_left (r.left i))
  have low (i) : x * (y * r.v i) ∈ V := by
    rw [mul_left_comm]
    exact r.second _ (r.low i)
  have xv : V ≤ W.comap (LinearMap.mulLeft k x) := by
    have l : U₅ ≤ W.comap (LinearMap.mulLeft k x) := fun z e => vw (r.first z e)
    refine sup_le l (recover_list Last.nonzero fun i => ?_)
    have h : y * Fin.append r.v r.t i ∈ W.comap (LinearMap.mulLeft k x) := by
      change x * (y * Fin.append r.v r.t i) ∈ W
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact vw (low j)
      rw [Fin.append_right]
      exact Submodule.mem_sup_right (in_list k (finalProducts r) j)
    exact ((W.comap (LinearMap.mulLeft k x)).sub_mem_iff_right h).mp (l (r.right i))
  have yv : V ≤ W.comap (LinearMap.mulLeft k y) := by
    apply f.trans
    apply sup_le (fun z e => vw (r.second z e))
    apply iSup_le
    rintro _ _ ⟨z,e,rfl⟩
    change y * (x * z) ∈ W
    rw [mul_left_comm]
    exact xv (r.second z e)
  have small : U₅ ⊔ listSpan k (fun i => y * r.v i) ≤ V.comap (LinearMap.mulLeft k x) :=
    sup_le (fun z e => r.first z e) (list_le low)
  have stable_x : stable s W := by
    intro i
    change W ≤ W.comap (LinearMap.mulLeft k x)
    refine sup_le xv (list_le fun j => ?_)
    change x * (x * (y * r.t j)) ∈ W
    rw [mul_left_comm x y,mul_left_comm x y]
    exact yv (small (r.mid j))
  exact SymHidden.generated.trans (pencil_stop (r.cover.trans f)
    (le_sup_left.trans vw) stable_x)

theorem terminal (r : Inputs Marked.chart)
    (dim : finrank k imageSpace = 3652) (base : finrank k U₅ = 3423) :
    finrank k (sector 6) = 3643 ∧ ∀ d : ℕ, 7 ≤ d → sector d = imageSpace := by
  let := list_finite k r.p
  let := list_finite k (finalProducts r)
  have hi : finrank k (sector 6) ≤ 3423 + 220 := by
    rw [full_sixth r,← base]
    exact (Nat.le_add_right _ _).trans
      ((U₅.finrank_sup_add_finrank_inf_eq (listSpan k r.p)).le.trans
        (Nat.add_le_add_left (list_card k r.p) _))
  have lo : 3652 ≤ finrank k (sector 6) + 9 := by
    rw [← dim,stabilized r]
    exact (Nat.le_add_right _ _).trans
      (((sector 6).finrank_sup_add_finrank_inf_eq (listSpan k (finalProducts r))).le.trans
        (Nat.add_le_add_left (list_card k (finalProducts r)) _))
  refine ⟨by omega,fun d hd => le_antisymm (project_le d) ?_⟩
  rw [stabilized r]
  exact (included r).trans (piece_mono q π hd)

#print axioms terminal
end SP03.SymAffine
end
