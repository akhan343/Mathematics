module
public import SP03.FlowRayCut
public import SP03.FlowRayField

/-! A pencil varying only the middle coefficient of the simple cut.
The two outer coefficients are nonzero on a free ray. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix AlgBridge BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 2200000
variable {d : I → ℂ} {V : M}

def p0 : Entry 4 := (.inl 3,.inl 0)
def updated (V : M) (x : ℂ) : M := matrixOf (Function.update (flat V) p0 x)

theorem updated_eq (V : M) (x : ℂ) :
    updated V x = V + Matrix.single p0.1 p0.2 (x-flat V p0) := by
  ext i j
  by_cases u : i=p0.1 <;> by_cases w : j=p0.2
  · subst i; subst j
    simp [updated,matrixOf,flat]
  · simp [updated,matrixOf,flat,Function.update_apply,Ne.symm w]
    exact fun l => (w (congrArg Prod.snd l)).elim
  all_goals
    simp [updated,matrixOf,flat,Function.update_apply,Ne.symm u]
    exact fun l => (u (congrArg Prod.fst l)).elim

theorem updated_pair (W V : M) (x : ℂ) :
    pairing W (updated V x) = pairing W V + (x-flat V p0)*flat W p0 := by
  rw [updated_eq,pairing,Matrix.mul_add,trace_add,
    trace_mul_comm _ (Matrix.single _ _ _),trace_single_mul,smul_eq_mul,transpose_apply]
  rfl

theorem cutA_zero (a : AlgebraicIndependent ℚ d) : flat (cutA d) p0=0 :=
  (first_zero a Complex.I_mul_I false 1 (-1) Complex.I 0).mpr rfl

theorem cutC_zero (a : AlgebraicIndependent ℚ d) : flat (cutC d) p0=0 :=
  (first_zero a Complex.I_mul_I false 1 1 Complex.I 0).mpr rfl

theorem cutB_nonzero (a : AlgebraicIndependent ℚ d) : flat (cutB d) p0≠0 :=
  fun k => one_ne_zero ((first_zero a Complex.I_mul_I false 1 0 0 1).mp k)

theorem updated_top (a : AlgebraicIndependent ℚ d) (V : M) (x : ℂ) :
    topCoeff d (updated V x) false Complex.I 1 = topCoeff d V false Complex.I 1 := by
  change pairing (cutA d) (updated V x) = pairing (cutA d) V
  rw [updated_pair,cutA_zero a,mul_zero,add_zero]

theorem updated_bottom (a : AlgebraicIndependent ℚ d) (V : M) (x : ℂ) :
    bottom d (updated V x) false Complex.I 1 = bottom d V false Complex.I 1 := by
  change pairing (cutC d) (updated V x) = pairing (cutC d) V
  rw [updated_pair,cutC_zero a,mul_zero,add_zero]

theorem updated_middle (d : I → ℂ) (V : M) (x : ℂ) :
    middle d (updated V x) false Complex.I 1 =
      middle d V false Complex.I 1 + (x-flat V p0) * flat (cutB d) p0 :=
  updated_pair (cutB d) _ _

theorem top_nonzero (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) :
    topCoeff d V false Complex.I 1 ≠ 0 :=
  top_ne (h.joint a) Complex.I_mul_I (one_pow _) false

theorem bottom_nonzero (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) :
    bottom d V false Complex.I 1 ≠ 0 := by
  obtain ⟨δ,r,l⟩ := vary (h.joint a) (Matrix.single (.inl 3) (.inl 1) 1)
  have w := BoundaryRoute.slope δ r l Complex.I_mul_I (one_pow 2) false
    (x:=1) (z:=0) (by simp) (fixed_I δ) (by simp)
  intro k
  rw [show BoundaryRoute.form d V false Complex.I 1 1 Complex.I 0=0 from k,map_zero] at w
  exact Complex.I_ne_zero ((second_zero a Complex.I_mul_I (one_pow 2) false 1 Complex.I 0).mp w.symm)

end SP03.Series.DiagPhase.FlowPole
end
