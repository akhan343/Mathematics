module
public import SP03.FlowTreeTie

/-! Contraction of side products at infinity and comparison of total order weights. -/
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

def mass (f : Arrangement α ι K) (x y : α) : K := ∏ i ∈ f.bunch x y, f.side x i

def walls (f : Arrangement α ι K) : Walls α K where
  pair x y := [(f.mass x y, f.mass y x)]
  symm x y := by simp [front,back]

@[simp] theorem walls_wt (f : Arrangement α ι K) (x y : α) : f.walls.wt x y = f.mass x y := by
  simp [walls,Walls.wt,front]

def incline (f : Arrangement α ι K) (a b : α) (i : ι) :=
  if f.Parallel a b i then f.side a i else 1

theorem mass_eq (f : Arrangement α ι K) (a b : α) :
    f.mass a b = ∏ i ∈ f.edges, f.incline a b i := by
  rw [mass,bunch,prod_filter]
  rfl

theorem incline_cut {a b : α} (h : x ≠ y) (c : ℚ) (r : a ≠ x)
    (k : b ≠ x) (w : a ≠ b) (d : f.a i ≠ f.b i) :
    (f.cut x y c).incline a b i =
      f.incline a b i * (if a=y then f.incline x b i else 1) *
        (if b=y then f.incline a x i else 1) := by
  by_cases u : f.a i=x <;> by_cases q : f.b i=x
  · exact (d (u.trans q.symm)).elim
  · by_cases C : a=y <;> by_cases D : b=y
    · exact (w (C.trans D.symm)).elim
    · subst a; simp [incline,Parallel,side,cut,pinch,u,q,k.symm,h,Ne.symm D,D]
    · subst b; simp [incline,Parallel,side,cut,pinch,u,q,r.symm,h,Ne.symm C,C]
    simp [incline,Parallel,cut,pinch,u,q,k.symm,r.symm,Ne.symm D,Ne.symm C,D,C]
  · by_cases C : a=y <;> by_cases D : b=y
    · exact (w (C.trans D.symm)).elim
    · subst a; simp [incline,Parallel,side,cut,pinch,u,q,k.symm,h,Ne.symm D,D]
      split <;> simp_all
    · subst b; simp [incline,Parallel,side,cut,pinch,u,q,r.symm,h,Ne.symm C,C]
    simp [incline,Parallel,cut,pinch,u,q,k.symm,r.symm,Ne.symm D,Ne.symm C,D,C]
  simp [incline,Parallel,side,cut,pinch,u,q]

theorem mass_cut {a b : α} (h : x ≠ y) (c : ℚ) (r : a ≠ x) (k : b ≠ x)
    (w : a ≠ b) (v : f.Valid (x::l)) :
    (f.cut x y c).mass a b = join x y f.mass a b := by
  have removed (i : ι) (m : i ∈ f.bunch x y) : (f.cut x y c).incline a b i = 1 := by
    have u : (f.cut x y c).a i=(f.cut x y c).b i := by
      rcases (mem_bunch.mp m).2 with ⟨u,t⟩|⟨u,t⟩ <;> simp [cut,pinch,u,t,h.symm]
    have n : ¬(f.cut x y c).Parallel a b i := by unfold Parallel; grind
    simp [incline,n]
  have p : (f.cut x y c).mass a b = ∏ i ∈ f.edges, (f.cut x y c).incline a b i := by
    have d : f.bunch x y ⊆ f.edges := filter_subset _ _
    rw [mass_eq]
    conv => rhs; rw [← prod_sdiff d,prod_eq_one removed,mul_one]
    rfl
  rw [p,join,mass_eq,mass_eq,mass_eq]
  have A (u : Prop) [Decidable u] (g : ι → K) :
      (if u then ∏ i ∈ f.edges, g i else 1) =
      ∏ i ∈ f.edges, if u then g i else 1 := by split <;> simp_all
  rw [A,A,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl (fun j m => incline_cut h c r k w (v j m).2.2)

theorem score_agree (z : α → K) {g p : α → α → K} (n : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → g a b = p a b) :
    score z g l = score z p l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨d,r⟩ := List.nodup_cons.mp n
    have k : row g a l = row p a l := by
      apply congrArg List.prod
      apply List.map_congr_left
      intro b t
      exact h a (by simp) b (by simp [t]) (by rintro rfl; contradiction)
    rw [score,score,k,ih r (fun a ma b mb => h a (by simp [ma]) b (by simp [mb]))]

theorem words_cut (z : α → K) (v : f.Valid (x::l)) (n : (x::l).Nodup)
    (w : y ∈ l) (c : ℚ) : words z l (f.cut x y c).walls = words z l (f.walls.fuse x y) := by
  obtain ⟨d,r⟩ := List.nodup_cons.mp n
  have u (a : α) (p : a ∈ l) : a ≠ x := by rintro rfl; contradiction
  apply congrArg List.sum
  apply List.map_congr_left
  intro q e
  have o := order_perm e
  apply score_agree _ (o.nodup_iff.mpr r)
  intro a h b t k
  rw [walls_wt,Walls.fuse_wt,show f.walls.wt = f.mass from funext fun a =>
    funext fun b => walls_wt _ _ _]
  exact mass_cut (u y w).symm c (u a (o.mem_iff.mp h)) (u b (o.mem_iff.mp t)) k v

end Arrangement

end SP03.CaseFlow
end
