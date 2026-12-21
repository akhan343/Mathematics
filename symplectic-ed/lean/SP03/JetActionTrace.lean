module
public import SP03.JetActionFrame
public import SP03.JetFrameSpanCut
public import SP03.FlowRayTransfer
public import SP03.JetLift
public import SP03.JetFreeShift

/-! The linear solvability condition in a symplectic frame. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix BoundaryRoute DiagPhase DiagPhase.FlowPole
set_option maxHeartbeats 2500000

variable {d : Idx 4 → ℂ} {V L R : ComplexMat 4} {u : ℂ} {P Y : M ℂ} {q : B ℂ}

def remainderTrace (P : M ℂ) (q : B ℂ) (Y : M ℂ) :=
  (Y 3 2 + q * (Y 2 0 - P 2 3 * Y 3 0)).trace

theorem trace_value (P : M ℂ) (q : B ℂ) :
    remainderTrace P q (canonical P).linear =
      ((canonical P).linear 3 2 + q * (canonical P).linear 2 0).trace := by
  rw [remainderTrace, show (canonical P).linear 3 0 = 0 from rfl, Matrix.mul_zero, sub_zero]

theorem trace_sub_scale (P Y E : M ℂ) (q : B ℂ) (c : ℂ) :
    remainderTrace P q (Y - c • E) =
      remainderTrace P q Y - c * remainderTrace P q E := by
  simp only [remainderTrace, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

theorem data_plus_scale (L R : ComplexMat 4) (Y E : M ℂ) (c : ℂ) :
    data L R (Y + c • E) = data L R Y + c • data L R E := by
  rw [data, join_add, join_smul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.add_mul, Matrix.smul_mul]
  rfl

theorem simple_pairing (v : SimpleCut d V u) :
    pairing (AlgBridge.chart d Complex.I 1 u) V = 0 :=
  (chart_form d V false Complex.I 1 u).trans v.2.2

theorem pairing_simple (a : AlgebraicIndependent ℚ d) (r : FreeRay d V)
    (v : pairing (AlgBridge.chart d Complex.I 1 u) V = 0) : SimpleCut d V u := by
  exact ⟨top_ne (r.joint a) Complex.I_mul_I (one_pow 2) false,
    discr_ne (r.joint a) Complex.I_mul_I (one_pow 2) false, (chart_form d V false Complex.I 1 u).symm.trans v⟩

theorem term_from_jet (a : AlgebraicIndependent ℚ d) (r : FreeRay d V)
    {W X : Mat 4 F} {c : ℂ} (z : c ≠ 0) (k : critical W X) (x : low (-1) X)
    (p : part (-1) X = c • AlgBridge.chart d Complex.I 1 u)
    (w : DiagPhase.Jet W (diagonal d) V) : MovingTerm d V u := by
  have t : low (1 + 1) (W - Jet.target d V 1) := by
    rw [one_add_one_eq_two]
    exact w
  obtain ⟨Z,k',x',p'⟩ := Jet.exact_lead (r.joint a) (by norm_num) t x k
  exact ⟨Z,c,k',x',z,p'.trans p⟩

theorem eliminate_trace (h : (Y 3 0)ᵀ = Y 3 0)
    (n : remainderTrace P q Y ≠ 0)
    (w : ((canonical P).linear 3 2 + q * (canonical P).linear 2 0).trace ≠ 0) :
    ∃ Z : M ℂ, ∃ c : ℂ, c ≠ 0 ∧ (Z 3 0)ᵀ = Z 3 0 ∧ remainderTrace P q Z = 0 ∧
      Y = Z + c • (canonical P).linear := by
  rw [← trace_value] at w
  let c := remainderTrace P q Y / remainderTrace P q (canonical P).linear
  refine ⟨Y - c • (canonical P).linear, c, div_ne_zero n w, ?_, ?_, (sub_add_cancel _ _).symm⟩
  · rw [Matrix.sub_apply, Matrix.smul_apply, show (canonical P).linear 3 0 = 0 from rfl,
      smul_zero, sub_zero, h]
  rw [trace_sub_scale, show c * _ = _ from div_mul_cancel₀ (remainderTrace P q Y) w, sub_self]


theorem choose_velocity (a : AlgebraicIndependent ℚ d) (r : FreeRay d V)
    (v : SimpleCut d V u) (f : DiagPole.Frame L R DiagPole.e)
    (l : L * DiagPole.lead ℂ * Rᵀ = AlgBridge.chart d Complex.I 1 u)
    (w : ((canonical P).linear 3 2 + q * (canonical P).linear 2 0).trace ≠ 0) :
    ∃ Z : M ℂ, ∃ c : ℂ, c ≠ 0 ∧ (Z 3 0)ᵀ = Z 3 0 ∧ remainderTrace P q Z = 0 ∧
      FreeRay d (data L R (Z + c • (canonical P).linear)) ∧
      SimpleCut d (data L R (Z + c • (canonical P).linear)) u := by
  obtain ⟨Y, y⟩ := data_surj f V
  have s : (Y 3 0)ᵀ = Y 3 0 := by
    apply (pairing_iff f Y).mp
    rw [l, y]
    exact simple_pairing v
  by_cases t : remainderTrace P q Y = 0
  · obtain ⟨c,z,b⟩ := free_shift r (data L R (canonical P).linear)
    rw [← y, ← data_plus_scale] at b
    refine ⟨Y,c,z,s,t,b,pairing_simple a b ?_⟩
    rw [← l, pairing_iff f, Matrix.add_apply, Matrix.smul_apply,
      show (canonical P).linear 3 0 = 0 from rfl, smul_zero, add_zero, s]
  obtain ⟨Z,c,z,k,m,e⟩ := eliminate_trace s t w
  refine ⟨Z,c,z,k,m,?_⟩
  rw [← e, y]
  exact ⟨r,v⟩

#print axioms choose_velocity
#print axioms term_from_jet
end SP03.Series.JetFrame
end
