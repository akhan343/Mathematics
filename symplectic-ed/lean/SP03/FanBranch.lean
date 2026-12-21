module
public import SP03.FanCross
public import SP03.AnalyticBranches

/-! A regular symmetric block retains both symmetries and its active entries nearby. -/
@[expose] public section
noncomputable section
namespace SP03.Fan
open Matrix PrimeLift PrimeFiber Matching

open Filter Topology
open Triple (mirror parity mirror_eqs)
variable {m n l r : ℕ} (T : Line r)

theorem cv_flat (n : ℕ) : Continuous (flat (m:=n)) :=
  continuous_pi fun i => (continuous_apply i.2).comp (continuous_apply i.1)

theorem cv_mirror : Continuous (mirror (m:=r+1) (R:=ℂ)) :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

def input (a : Data r) := flat (diagonal a)
theorem ca : Continuous (input (r:=r)) := (cv_flat _).comp (cv_diag _)

theorem compatible {a : Data r} {X : Data r → ComplexMat (r+1)} (v : ContinuousAt X a) (x : X a=T.point)
    (B : ComplexMat (r+1) → ComplexMat (r+1)) (hb : B T.point=T.point)
    (cb : Continuous B) :
    Tendsto (fun d => (input d,flat (B (X d)))) (𝓝 a) (𝓝 (input a,flat T.point)) := by
  have t : Tendsto X (𝓝 a) (𝓝 T.point) := by rw [← x]; exact v
  have k : Tendsto B (𝓝 T.point) (𝓝 T.point) := by
    have h := cb.tendsto T.point
    rwa [hb] at h
  exact ((ca (r:=r)).tendsto a).prodMk_nhds (((cv_flat _).tendsto T.point).comp (k.comp t))

theorem active_near {a : Data r} {X : Data r → ComplexMat (r+1)} (v : ContinuousAt X a) (x : X a=T.point) :
    ∀ᶠ d in 𝓝 a, ∀ j, X d first (top j)≠0 := by
  apply eventually_all.mpr
  intro j
  have h : ContinuousAt (fun d => X d first (top j)) a :=
    continuousAt_pi.mp (continuousAt_pi.mp v first) _
  apply h.eventually_ne
  rw [x]; exact (T.plain j).1


theorem smooth (m : ℕ) : ContDiff ℂ ⊤ (fun p : Coords m × Coords m => fullSystem p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  simp only [fullSystem,residual,matrixOf,Matrix.mul_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.transpose_apply,Matrix.of_apply]
  fun_prop

theorem local_head {a : Data r} (c : Good a T.point) :
    ∃ X : Data r → ComplexMat (r+1), X a=T.point ∧ ContinuousAt X a ∧
      ∀ᶠ d in 𝓝 a, critical (diagonal d) (X d) ∧ Plain (X d) := by
  have sm := smooth (r+1)
  obtain ⟨g,z,h,f,q⟩ := branch_at (F:=fullSystem) sm
    ((full_zero (flat (diagonal a)) (flat T.point)).mpr c.1)
    (regular_of_surj (LinearMap.surjective_of_injective c.2))
  let A (d : Data r) := flat (diagonal d)
  let X (d : Data r) := matrixOf (g (A d))
  have x : X a=T.point := congrArg matrixOf z
  have u : Continuous A := (cv_flat _).comp (cv_diag _)
  have v : ContinuousAt X a :=
    Series.Gauge.Plane.c_matrix.continuousAt.comp (f:=g ∘ A) (h.continuousAt.comp (f:=A) u.continuousAt)
  have uniq (B : ComplexMat (r+1) → ComplexMat (r+1)) (hb : B T.point=T.point)
      (cb : Continuous B) :
      ∀ᶠ d in 𝓝 a, critical (diagonal d) (B (X d)) → B (X d) = X d := by
    filter_upwards [(compatible T v x B hb cb).eventually q] with d e j
    exact congrArg matrixOf (e ((full_zero (input d) (flat (B (X d)))).mpr j))
  refine ⟨X,x,v,?_⟩
  filter_upwards [(u.tendsto a).eventually f,uniq Matrix.transpose T.symmetric.1
    continuous_id.matrix_transpose,uniq mirror T.symmetric.2 cv_mirror,active_near T v x] with d y tr mi n
  have k : critical (diagonal d) (X d) := (full_zero (A d) (g (A d))).mp y
  have b := Series.transpose_branch k
  rw [diagonal_transpose] at b
  have m := mi (Triple.Asym.zero_iff.mpr (mirror_eqs d (Triple.Asym.zero_iff.mp k)))
  have l (i : Idx (r+1)) : X d i first=X d first i := congrArg (fun M => M first i) (tr b)
  refine ⟨k,fun j => ?_⟩
  have w : X d first (bot j)=0 := by
    have t := congrArg (fun M => M first (bot j)) m
    simp [mirror,parity,first,bot] at t
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp t.symm)
  exact ⟨n j,w,l _,(l _).trans w⟩

end SP03.Fan
