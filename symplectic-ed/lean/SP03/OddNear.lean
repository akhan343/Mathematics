module
public import SP03.OddList

/-! Regular fixed points survive every sufficiently small aligned perturbation. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open Series.Gauge.Plane.Pole Matching Triple.Census
namespace Split
variable {U : ComplexMat 4}

open Filter Topology

theorem local_fixed {W : ComplexMat 4} (s : Simple U W) (b : aligned W) :
    ∃ X : ComplexMat 4 → ComplexMat 4, X U=W ∧ ContinuousAt X U ∧
      ∀ᶠ V in 𝓝 U, aligned V → Simple V (X V) ∧ aligned (X V) := by
  obtain ⟨c,r⟩ := complex_point s
  obtain ⟨g,z,h,f,q⟩ := branch_at (F:=fullSystem) (Fan.smooth 4)
    ((full_zero (flat U) (flat W)).mpr c)
    (regular_of_surj (LinearMap.surjective_of_injective r))
  let X (V : ComplexMat 4) := matrixOf (g (flat V))
  have x : X U=W := congrArg matrixOf z
  have v : ContinuousAt X U :=
    Series.Gauge.Plane.c_matrix.continuousAt.comp
      (f:=g ∘ flat) (h.continuousAt.comp (f:=flat) (Fan.cv_flat 4).continuousAt)
  have a : ∀ᶠ V in 𝓝 U, Function.Injective (linOp V (X V)) := by
    apply near_regular (U:=id) continuousAt_id v
    rw [x]; exact r
  have t : Tendsto (fun V => (flat V,flat (turn (X V)))) (𝓝 U) (𝓝 (flat U,flat W)) := by
    have z' : Continuous turn :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    have g' : Tendsto (fun V => turn (X V)) (𝓝 U) (𝓝 W) := by
      have w := (z'.continuousAt.comp v).tendsto
      rw [Function.comp_apply,x,(turn_iff W).mpr b] at w
      exact w
    exact ((Fan.cv_flat 4).tendsto U).prodMk_nhds (((Fan.cv_flat 4).tendsto W).comp g')
  refine ⟨X,x,v,?_⟩
  filter_upwards [((Fan.cv_flat 4).tendsto U).eventually f,t.eventually q,a] with V y e i l
  have k : critical V (X V) := (full_zero (flat V) (g (flat V))).mp y
  have j : critical V (turn (X V)) := Triple.Asym.zero_iff.mpr
    ((signs l).moved ⟨X V,Triple.Asym.zero_iff.mp k⟩).property
  exact ⟨regular k i,(turn_iff _).mp
    (congrArg matrixOf (e ((full_zero (flat V) (flat (turn (X V)))).mpr j)))⟩

theorem near_list (p : Found U) : ∀ᶠ V in 𝓝 U, aligned V → Found V := by
  obtain ⟨W,j,h⟩ := p
  choose X b c k using fun i => local_fixed (h i).1 (h i).2
  have t : ∀ᶠ V in 𝓝 U, ∀ i j, i ≠ j → X i V ≠ X j V := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun m => ?_
    by_cases e : i=m
    · exact Eventually.of_forall fun _ v => (v e).elim
    have nz : X i U ≠ X m U := by rw [b,b]; exact j.ne e
    exact ((c i |>.sub (c m)).eventually_ne (sub_ne_zero.mpr nz)).mono
      fun _ d _ => sub_ne_zero.mp d
  filter_upwards [t,eventually_all.mpr k] with V l w g
  exact ⟨fun i => X i V,fun i m a => by_contra fun d => l i m d a,fun i => w i g⟩

end Split

end SP03.Odd
