module
public import SP03.FlowTreeResidue

/-! Evaluate all marked terms which select the same wall by a sum on the corresponding restriction. -/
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

def whenTied (f : Arrangement α ι K) (x y : α) (i j : ι) : K :=
  if f.offset x i < f.offset x j then f.side x j else f.side y j

theorem side_at_tie (z : α → K) (p : f.Parallel x y j) (n : x ≠ y)
    (r : f.offset x i ≠ f.offset x j) (w : P x-P y=f.offset x i) :
    f.factor z P j = f.whenTied x y i j := by
  have no : f.slack P j ≠ 0 := fun e => r (w.symm.trans ((p.zero n).mp e))
  rw [factor,ite_eq_right no,whenTied]
  rcases p with ⟨a,b⟩|⟨a,b⟩
  · simp only [side,offset,slack,a,b,ite_true,ite_eq_right n,w,sub_neg]
  simp only [offset,a,ite_eq_right n.symm] at r
  unfold offset at w
  simp only [side,offset,slack,a,b,ite_eq_right n.symm,ite_true]
  rcases lt_or_gt_of_ne r with u|u
  · rw [ite_eq_right (by linarith : ¬ P y-P x-f.c j<0),ite_eq_left u]
  rw [ite_eq_left (by linarith : P y-P x-f.c j<0),ite_eq_right u.not_gt]

theorem factor_cut (z : α → K) (f : Arrangement α ι K) (x y : α) (c : ℚ)
    (P : α → ℚ) (j : ι) :
    f.factor (z ∘ pinch x y) (liftP x y c P) j = (f.cut x y c).factor z P j := by
  rw [factor,factor,cut_slack]
  rfl

def coeff (f : Arrangement α ι K) (z : α → K) (x y : α) (i : ι) :=
  (f.side x i-f.side y i)/(z y-z x) *
    ∏ j ∈ (f.bunch x y).erase i, f.whenTied x y i j

theorem marked_cut (z : α → K) (v : f.Valid (x::l)) (s : f.Simple)
    (h : x ∉ l) (w : y ∈ l) (m : i ∈ f.bunch x y)
    (a : t ∈ (f.cut x y (f.offset x i)).vertices l) :
    f.marked z x (insert i t) i =
      f.coeff z x y i * (f.cut x y (f.offset x i)).term z t := by
  have n : x ≠ y := by rintro rfl; contradiction
  have b := (mem_bunch.mp m).2
  let P := (f.cut x y (f.offset x i)).point t
  let Q := liftP x y (f.offset x i) P
  have e : f.tight Q = insert i t :=
    (cut_tight s n m _).trans (congrArg (insert i) (point_spec a))
  have u := cut_vertex s h w m a
  have same : ∀ j ∈ f.edges,
      f.factor (z ∘ pinch x y) (f.point (insert i t)) j = f.factor (z ∘ pinch x y) Q j := by
    intro j tj
    rw [factor,factor,(mem_vertices.mp u).1.unique v (point_spec u) e j tj]
  have J : (f.bunch x y).erase i ⊆ f.edges.erase i := erase_subset_erase _ (filter_subset _ _)
  have D : f.edges.erase i \ (f.bunch x y).erase i = (f.cut x y (f.offset x i)).edges := by
    ext j
    change _ ↔ j ∈ f.edges \ f.bunch x y
    by_cases r : j=i <;> simp [r,m]
  rw [marked,jumpAt,b.other,coeff,← prod_sdiff J,D]
  let prodTerm := fun j => f.factor (z ∘ pinch x y) (f.point (insert i t)) j
  have A : (∏ j ∈ (f.cut x y (f.offset x i)).edges, prodTerm j) =
      (f.cut x y (f.offset x i)).term z t := by
    refine prod_congr rfl ?_
    intro j tj
    exact (same j (mem_sdiff.mp tj).1).trans (factor_cut z f x y _ _ j)
  have B : (∏ j ∈ (f.bunch x y).erase i, prodTerm j) =
      ∏ j ∈ (f.bunch x y).erase i, f.whenTied x y i j := by
    refine prod_congr rfl ?_
    intro j tj
    obtain ⟨k,b⟩ := mem_erase.mp tj
    obtain ⟨r,g⟩ := mem_bunch.mp b
    have d : f.offset x i ≠ f.offset x j := fun t => k (s.distinct n b m t.symm)
    exact (same j r).trans (side_at_tie _ g n d (lift_eq n P (f.offset x i)))
  unfold prodTerm at A B
  rw [A,B]
  ring

theorem sum_wall (z : α → K) (v : f.Valid (x::l)) (s : f.Simple)
    (h : x ∉ l) (w : y ∈ l) (m : i ∈ f.bunch x y) :
    (∑ t ∈ (f.vertices (x::l)).filter (i ∈ ·), f.marked z x t i) =
      f.coeff z x y i * (f.cut x y (f.offset x i)).value z l := by
  rw [value,mul_sum]
  symm
  refine sum_bij (fun t _ => insert i t) (fun t a =>
      mem_filter.mpr ⟨cut_vertex s h w m a,mem_insert_self _ _⟩) ?_ ?_
      (fun t a => (marked_cut z v s h w m a).symm)
  · intro a u b p e
    have r := congrArg (fun t : Finset ι => t.erase i) e
    simpa only [erase_insert (cut_avoid m u),erase_insert (cut_avoid m p)] using r
  intro t a
  obtain ⟨a,b,c⟩ := cut_surj s h w m (mem_filter.mp a).1 (mem_filter.mp a).2
  exact ⟨a,b,c⟩

end Arrangement

end SP03.CaseFlow
end
