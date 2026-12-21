module
public import SP03.FlowTreeRestrict

/-! Partial fraction expansion of the exact contribution of a single affine vertex. -/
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

def factor (f : Arrangement α ι K) (z : α → K) (P : α → ℚ) (i : ι) : K :=
  if f.slack P i=0 then (f.lo i-f.hi i)/(z (f.b i)-z (f.a i))
  else if f.slack P i<0 then f.lo i else f.hi i

def term (f : Arrangement α ι K) (z : α → K) (t : Finset ι) :=
  ∏ i ∈ f.edges, f.factor z (f.point t) i

def value (f : Arrangement α ι K) (z : α → K) (l : List α) :=
  ∑ t ∈ f.vertices l, f.term z t

theorem term_eq (z : α → K) (v : f.Valid l) (a : t ∈ f.vertices l) (p : f.tight P=t) :
    f.term z t = ∏ i ∈ f.edges, f.factor z P i := by
  refine prod_congr rfl ?_
  intro i e
  rw [factor,factor,(mem_vertices.mp a).1.unique v (point_spec a) p i e]

def star (f : Arrangement α ι K) (x : α) (t : Finset ι) :=
  t.filter fun i => f.a i=x ∨ f.b i=x

theorem mem_star : i ∈ f.star x t ↔ i ∈ t ∧ (f.a i=x ∨ f.b i=x) := mem_filter

theorem star_subset (a : t ∈ f.vertices l) (x : α) : f.star x t ⊆ f.edges := by
  intro i e
  have u := (mem_star.mp e).1
  rw [← point_spec a] at u
  exact (mem_filter.mp u).1

theorem star_nonempty (a : t ∈ f.vertices (x::l)) (h : x ∉ l) (w : l ≠ []) :
    (f.star x t).Nonempty := by
  obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil l w
  have n : y ≠ x := by rintro rfl; contradiction
  by_contra k
  have r (i : ι) (e : i ∈ t) : f.a i ≠ x ∧ f.b i ≠ x :=
    not_or.mp (fun z => k ⟨i,mem_star.mpr ⟨e,z⟩⟩)
  have b := (mem_vertices.mp a).1 (fun v => if v=x then 1 else 0)
    (fun i e => by simp [(r i e).1,(r i e).2]) x (by simp) y (by simp [m])
  simp [n] at b

theorem star_bunch (v : f.Valid (x::l)) (a : t ∈ f.vertices (x::l))
    (m : i ∈ f.star x t) :
    f.other x i ∈ l ∧ x ≠ f.other x i ∧ i ∈ f.bunch x (f.other x i) := by
  have e := star_subset a x m
  obtain ⟨r,p,d⟩ := v i e
  rcases (mem_star.mp m).2 with u|u
  · have b : f.b i ≠ x := fun k => d (u.trans k.symm)
    simp only [other,u,ite_true,mem_bunch]
    exact ⟨(List.mem_cons.mp p).resolve_left b,b.symm,e,Or.inl ⟨u,rfl⟩⟩
  have b : f.a i ≠ x := fun k => d (k.trans u.symm)
  simp only [other,ite_eq_right b,mem_bunch]
  exact ⟨(List.mem_cons.mp r).resolve_left b,b.symm,e,Or.inr ⟨rfl,u⟩⟩

theorem star_inj (s : f.Simple) (v : f.Valid (x::l)) (a : t ∈ f.vertices (x::l)) :
    Set.InjOn (f.other x) (f.star x t) := by
  intro i m j k p
  obtain ⟨_,n,e⟩ := star_bunch v a m
  have b := (star_bunch v a k).2.2
  rw [← p] at b
  have r (u : ι) (z : u ∈ f.star x t) : f.slack (f.point t) u = 0 := by
    have q := (mem_star.mp z).1
    rw [← point_spec a] at q
    exact (mem_filter.mp q).2
  exact s.distinct n e b ((((mem_bunch.mp e).2.zero n).mp
    (r i m)).symm.trans (((mem_bunch.mp b).2.zero n).mp (r j k)))

def jumpAt (f : Arrangement α ι K) (x : α) (i : ι) :=
  f.side x i - f.side (f.other x i) i

theorem star_factor (z : α → K) (v : f.Valid (x::l)) (a : t ∈ f.vertices (x::l))
    (m : i ∈ f.star x t) : f.factor z (f.point t) i = f.jumpAt x i/(z (f.other x i)-z x) := by
  obtain ⟨_,n,e⟩ := star_bunch v a m
  obtain ⟨u,r⟩ := mem_star.mp m
  rw [← point_spec a] at u
  rw [factor,ite_eq_left (mem_filter.mp u).2]
  have d := (v i (mem_bunch.mp e).1).2.2
  rcases r with b|b
  · simp [jumpAt,side,other,b,show x≠f.b i from b.symm ▸ d]
  have k : f.a i ≠ x := by simpa [b] using d
  simp only [jumpAt,side,other,ite_eq_right k,ite_true,b]
  rw [← neg_sub (f.hi i),← neg_sub (z (f.a i)),neg_div_neg_eq]

theorem outside (z : α → K) (a : t ∈ f.vertices l) (x y : α)
    (m : i ∈ f.edges \ f.star x t) :
    f.factor (z ∘ pinch x y) (f.point t) i = f.factor z (f.point t) i := by
  unfold factor
  split
  next h =>
    have p : i ∈ t := by rw [← point_spec a]; exact mem_filter.mpr ⟨(mem_sdiff.mp m).1,h⟩
    have k := not_or.mp (fun u => (mem_sdiff.mp m).2 (mem_star.mpr ⟨p,u⟩))
    simp [pinch,k]
  rfl

def marked (f : Arrangement α ι K) (z : α → K) (x : α) (t : Finset ι) (i : ι) : K :=
  f.jumpAt x i/(z (f.other x i)-z x) *
  ∏ j ∈ f.edges.erase i, f.factor (z ∘ pinch x (f.other x i)) (f.point t) j

theorem expand (z : α → K) (s : f.Simple) (v : f.Valid (x::l))
    (a : t ∈ f.vertices (x::l)) (h : x ∉ l) (w : l ≠ []) (u : Function.Injective z) :
    f.term z t = ∑ i ∈ f.star x t, f.marked z x t i := by
  let D := f.star x t
  let E := f.edges \ D
  let c := fun i => -z (f.other x i)
  have n (i) (m : i ∈ D) : x ≠ f.other x i := (star_bunch v a m).2.1
  have sep : Set.InjOn c D := by
    intro i p j q k
    exact star_inj s v a p q (u (neg_injective k))
  have reg (i) (m : i ∈ D) : -z x ≠ c i :=
    fun r => n i m (u (neg_injective r))
  have fracs := Merge.crossings sep (star_nonempty a h w) reg
  simp only [c,neg_sub_neg] at fracs
  have eq : f.term z t =
      (∏ i ∈ E, f.factor z (f.point t) i) * (∏ i ∈ D, f.jumpAt x i) *
      (∏ i ∈ D, (z (f.other x i)-z x))⁻¹ := by
    rw [term,← prod_sdiff (star_subset a x),mul_assoc,← div_eq_mul_inv,← prod_div_distrib]
    exact congrArg (_ * ·) (prod_congr rfl (fun i m => star_factor z v a m))
  rw [eq,fracs,mul_sum]
  refine sum_congr rfl ?_
  intro i m
  change i ∈ D at m
  have B := prod_erase_mul D (f.jumpAt x) m
  have H : f.edges.erase i \ D.erase i = E := by
    ext j
    by_cases k : j=i <;> simp [k,E,m]
  have J : D.erase i ⊆ f.edges.erase i := erase_subset_erase _ (star_subset a x)
  rw [← B,marked,← prod_sdiff J,H]
  have k : (∏ j ∈ E, f.factor (z ∘ pinch x (f.other x i)) (f.point t) j) =
      ∏ j ∈ E, f.factor z (f.point t) j := prod_congr rfl (fun j e => outside z a x _ e)
  have b : (∏ j ∈ D.erase i, f.factor (z ∘ pinch x (f.other x i)) (f.point t) j) =
      (∏ j ∈ D.erase i, f.jumpAt x j) *
      ∏ j ∈ D.erase i, (z (f.other x j)-z (f.other x i))⁻¹ := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro j p
    have r := (mem_erase.mp p).2
    rw [star_factor _ v a r,div_eq_mul_inv]
    simp only [Function.comp_apply,pinch,ite_eq_right (n j r).symm,ite_true]
  rw [k,b,div_eq_mul_inv]
  ring

end Arrangement

end SP03.CaseFlow
end
