module
public import SP03.PlaneUniform
public import SP03.PlaneDecomposition

/-! From an integral series fiber to a common compact set along an independent specialization. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

open Polynomial Filter Topology
open scoped NNReal
attribute [local instance 2000] HahnSeries.instAlgebra

variable {P : Curve m} {r : ℕ} {d : Idx m → ℂ}
open Metric

theorem curve_bound (a : AlgebraicIndependent ℚ (spec P 1))
    (s : IntegralFiber f P r) :
    ∃ K : Set (Coords m), IsCompact K ∧
      ∀ᶠ t in 𝓝 (0:ℂ), AlgebraicIndependent ℚ (spec P t) →
        ∀ z : Centre (matrixOf (spec P t)) r, flat z.val∈K := by
  choose B h using uniform_entry a s
  let L (i : Entry m) := closedBall (0:ℂ) (B i : ℝ)
  refine ⟨Set.pi Set.univ L,isCompact_univ_pi fun i => isCompact_closedBall _ _,?_⟩
  filter_upwards [eventually_all.mpr h] with t k u z
  intro i _
  rw [show L i = _ from rfl,mem_closedBall,dist_zero_right]
  exact k i u z

theorem curve_often (a : AlgebraicIndependent ℚ (spec P 1))
    (s : IntegralFiber f P 2) : OftenBounded (matrixOf (spec P 0)) := by
  obtain ⟨K,v,g⟩ := curve_bound a s
  let q (t : ℂ) := spec P (1-t)
  have h (i) : PolyFn fun t => q t i := by
    refine ⟨(P i).comp (1-X),?_⟩
    intro t
    rw [eval_comp,eval_sub,eval_one,eval_X]
    rfl
  have u : AlgebraicIndependent ℚ (q 0) := by simpa [q]
  have c : Continuous q := continuous_pi fun i =>
    (P i).continuous.comp (continuous_const.sub continuous_id)
  have b : Continuous (fun x : ℂ => 1-x) := by fun_prop
  rw [OftenBounded,flat_matrix]
  refine ⟨K,v,fun e => ?_⟩
  have t : ∀ᶠ y in 𝓝 (1:ℂ), ¬(AlgebraicIndependent ℚ (q y) ∧ AllIn K (q y)) :=
    (c.tendsto 1).eventually (by simpa only [q,sub_self] using e)
  have l : Tendsto (fun x : ℂ => 1-x) (𝓝 1) (𝓝 0) := by simpa using b.tendsto 1
  obtain ⟨y,w,r,o⟩ := ((dependent_countable h u).dense_compl ℂ).inter_nhds_nonempty
    (t.and (l.eventually g))
  exact r ⟨not_not.mp w,o (not_not.mp w)⟩

theorem line_exists (D : ComplexMat m) :
    ∃ P : Curve m, matrixOf (spec P 0)=D ∧ AlgebraicIndependent ℚ (spec P 1) := by
  obtain ⟨V,a,_⟩ := witnesses m
  let P : Curve m := fun i => C (flat D i)+X*C (flat V i-flat D i)
  have u : spec P 0=flat D := by ext i; simp [spec,P]
  have t : spec P 1=flat V := by ext i; simp [spec,P]
  exact ⟨P,by rw [u]; rfl,by rwa [t]⟩

theorem direction_or_bounded (a : AlgebraicIndependent ℚ d) (b : ¬OftenBounded (diagonal d)) :
    ∃ W : ComplexMat m, Direction d W ∧ W.rank=2 ∧ W*Wᵀ=0 ∧ Wᵀ*W=0 ∧
      4 ≤ (supportOf W).card := by
  obtain ⟨P,h,s⟩ := line_exists (diagonal d)
  obtain ⟨f⟩ := complex_model
  have v : ¬IntegralFiber f P 2 := fun c => b (h ▸ curve_often s c)
  unfold IntegralFiber at v
  push Not at v
  obtain ⟨z,t⟩ := v
  have u : f.mapMatrix (f.symm.mapMatrix z.val)=z.val :=
    Matrix.ext fun _ _ => f.apply_symm_apply _
  have k : over (diagonal d) (formal P) := h ▸ over_formal P
  obtain ⟨q,_,_,w⟩ := pole_width a (f:=f) (Z:=f.symm.mapMatrix z.val)
    (by rw [u]; exact z.property.1) k (by rw [u,z.property.2]) t
  exact ⟨_,w⟩

theorem often_small (a : AlgebraicIndependent ℚ d) (n : m≤3) : OftenBounded (diagonal d) := by
  by_contra e
  obtain ⟨W,_,_,_,_,w⟩ := direction_or_bounded a e
  have u := w.trans (Finset.card_le_univ _)
  rw [Fintype.card_fin] at u
  omega

theorem triple_criterion {d : Idx 3 → ℂ} (a : AlgebraicIndependent ℚ d) :
    centreCount 3 2=116 ↔ Nonempty (FullSupport d ≃ Fin 80) := by
  exact (all_rank_criterion a a le_rfl).trans (and_iff_left (often_small a le_rfl))

end Pole

end SP03.Series.Gauge.Plane
end

