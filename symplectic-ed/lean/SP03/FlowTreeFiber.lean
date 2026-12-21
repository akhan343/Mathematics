module
public import SP03.FlowTreeWalls

/-! Grouping marked vertices by their contracted neighbor and telescoping parallel affine walls. -/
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

theorem parallel_sum (g : ι → ℚ) (r s : ι → K) (a : Finset ι) (h : Set.InjOn g a) :
    (∑ i ∈ a, (r i-s i) * ∏ j ∈ a.erase i, if g i < g j then r j else s j) =
      (∏ i ∈ a, r i) - ∏ i ∈ a, s i := by
  induction a using Finset.strongInductionOn with
  | _ a ih =>
    by_cases d : a.Nonempty
    · obtain ⟨m,e,b⟩ := exists_max_image a g d
      have t (i) (k : i ∈ a.erase m) : g i < g m := by
        obtain ⟨v,w⟩ := mem_erase.mp k
        exact lt_of_le_of_ne (b i w) (fun l => v (h w e l))
      have j := ih (a.erase m) (erase_ssubset e) (h.mono (erase_subset m a))
      have n : (∏ i ∈ a.erase m, if g m < g i then r i else s i) =
          ∏ i ∈ a.erase m, s i := by
        exact prod_congr rfl (fun i p => ite_eq_right (t i p).not_gt)
      have k : (∑ i ∈ a.erase m, (r i-s i) * ∏ l ∈ a.erase i, if g i < g l then r l else s l) =
          ((∏ i ∈ a.erase m, r i) - ∏ i ∈ a.erase m, s i) * r m := by
        rw [← j,sum_mul]
        refine sum_congr rfl ?_
        intro i p
        have u := mem_erase.mpr ⟨Ne.symm (mem_erase.mp p).1,e⟩
        rw [← prod_erase_mul _ _ u,ite_eq_left (t i p),erase_right_comm,mul_assoc]
      rw [← sum_erase_add _ _ e,k,n,← prod_erase_mul _ r e,← prod_erase_mul _ s e]
      ring
    rw [not_nonempty_iff_eq_empty.mp d]
    simp

theorem collapse (z : α → K) (s : f.Simple) (n : x ≠ y) :
    (∑ i ∈ f.bunch x y, f.coeff z x y i) = weight z f.walls x y := by
  simp only [weight,Walls.jump,walls_wt,mass,coeff,whenTied,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [parallel_sum _ _ _ _ (s.distinct n),f.symm x y]

theorem bunch_fiber (v : f.Valid (x::l)) (a : t ∈ f.vertices (x::l)) (y : α) :
    ((f.star x t).filter fun i => f.other x i=y) =
      ((f.bunch x y).filter (· ∈ t)) := by
  ext i
  rw [mem_filter,mem_filter]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨(star_bunch v a p).2.2,(mem_star.mp p).1⟩
  rintro ⟨m,p⟩
  have d := (mem_bunch.mp m).2
  refine ⟨mem_star.mpr ⟨p,?_⟩,d.other⟩
  rcases d with ⟨g,_⟩|⟨_,g⟩
  · exact Or.inl g
  exact Or.inr g

theorem expansion (z : α → K) (v : f.Valid (x::l)) (s : f.Simple) (h : x ∉ l)
    (w : l ≠ []) (u : Function.Injective z) :
    f.value z (x::l) = ∑ y ∈ l.toFinset, ∑ i ∈ f.bunch x y,
      f.coeff z x y i * (f.cut x y (f.offset x i)).value z l := by
  have e (t) (a : t ∈ f.vertices (x::l)) : f.term z t =
      ∑ y ∈ l.toFinset, ∑ i ∈ f.bunch x y, if i ∈ t then f.marked z x t i else 0 := by
    have p (i) (m : i ∈ f.star x t) : f.other x i ∈ l.toFinset :=
      List.mem_toFinset.mpr (star_bunch v a m).1
    rw [expand z s v a h w u,← sum_fiberwise_of_maps_to p]
    refine sum_congr rfl ?_
    intro y _
    rw [bunch_fiber v a,sum_filter]
  rw [value,sum_congr rfl e,sum_comm]
  refine sum_congr rfl ?_
  intro y hy
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i m
  rw [← sum_wall z v s h (List.mem_toFinset.mp hy) m,sum_filter]

end Arrangement

end SP03.CaseFlow
end
