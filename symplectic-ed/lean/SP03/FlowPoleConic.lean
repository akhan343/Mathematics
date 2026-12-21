module
public import SP03.FlowPoleCut

/-! Reduction of the moving conic sections to one standard conic, with
the velocity and the data transformed contragrediently. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss AlgBridge Triple BoundaryRoute
set_option maxHeartbeats 2400000
variable {U : HF} {d : I → ℂ} {V W : M}

def reflect (e : Bool) (V : M) : M := if e then V else mirror V
def velocity (g : Mask) (o e : Bool) (V : M) :=
  signs g (reflect e (AlgBridge.turn o V))

theorem diagonal_adj (f : I → ℂ) (W V : M) :
    pairing W (diagonal f * V * diagonal f) = pairing (diagonal f * W * diagonal f) V := by
  rw [pairing,pairing,transpose_mul,transpose_mul,diagonal_transpose,
    ← Matrix.mul_assoc,trace_mul_comm _ (diagonal f)]
  simp only [Matrix.mul_assoc]

theorem reflect_adj (e : Bool) (W V : M) :
    pairing W (reflect e V) = pairing (reflect e W) V := by
  cases e
  · exact diagonal_adj _ _ _
  rfl

theorem turn_adj (o : Bool) (W V : M) :
    pairing W (AlgBridge.turn o V) = pairing (AlgBridge.turn o W) V := by
  cases o
  · rfl
  change pairing W Vᵀ = pairing Wᵀ V
  rw [pairing,pairing,transpose_transpose,← transpose_mul,trace_transpose,trace_mul_comm]

theorem velocity_adj (g : Mask) (o e : Bool) (W V : M) :
    pairing W (velocity g o e V) =
    pairing (AlgBridge.turn o (reflect e (signs g W))) V := by
  rw [velocity,signs,D,diagonal_adj,reflect_adj,turn_adj]
  rfl

def normalMask (t : Bool) : Mask := (t,true,true)

theorem normal_direction (d : I → ℂ) (o e t : Bool) (x y z : ℂ) :
    AlgBridge.turn o (reflect e (signs (normalMask t) (family d Complex.I 1 x y z))) =
    signBit t • AlgBridge.turn o (family d (phaseBit e) (signBit t) x y z) := by
  rw [sign_family]
  have p : factor (normalMask t) = signBit t := by cases t <;> simp [factor,normalMask,signBit]
  have r : signBit (normalMask t).2.1=1 := rfl
  have s : signBit (normalMask t).2.2=1 := rfl
  rw [p,r,s,one_mul,one_mul,← AlgBridge.turn_scale]
  cases e
  · simp only [reflect,Bool.false_eq_true,ite_false,phaseBit,show signBit false = -1 from rfl,
      neg_one_mul]
    rw [← flip_family]
    simp only [mirror,Matrix.mul_smul,Matrix.smul_mul]
    rfl
  simp only [reflect,ite_true,phaseBit,show signBit true=1 from rfl,one_mul]
  rfl

theorem normal_form (d : I → ℂ) (V : M) (o e t : Bool) (x y z : ℂ) :
    BoundaryRoute.form d (velocity (normalMask t) o e V) false Complex.I 1 x y z =
    signBit t * BoundaryRoute.form d V o (phaseBit e) (signBit t) x y z := by
  change pairing (family d Complex.I 1 x y z) _ = _
  rw [velocity_adj, normal_direction,pairing,transpose_smul,Matrix.smul_mul,trace_smul]
  rfl

def SimpleCut (d : I → ℂ) (V : M) (u : ℂ) :=
  let a := topCoeff d V false Complex.I 1
  let g := middle d V false Complex.I 1
  let r := bottom d V false Complex.I 1
  a ≠ 0 ∧ g^2-a*r ≠ 0 ∧ u^2*a+(2*u)*g+r=0

theorem normalize_cut (h : Clear d V) (o e t : Bool) (u : ℂ)
    (k : pairing (projective d o (phaseBit e) (signBit t) u) V=0) :
    SimpleCut d (velocity (normalMask t) o e V) u := by
  have a : topCoeff d V o (phaseBit e) (signBit t) ≠ 0 := (h (o,e,t)).1
  have z : signBit t ≠ 0 := by cases t <;> simp [signBit]
  have b : (middle d V o (phaseBit e) (signBit t))^2 -
      topCoeff d V o (phaseBit e) (signBit t) * bottom d V o (phaseBit e) (signBit t) ≠ 0 :=
    (h (o,e,t)).2
  rw [chart_form] at k
  simp only [SimpleCut,topCoeff,middle,bottom,normal_form]
  refine ⟨mul_ne_zero z a,?_,?_⟩
  · rw [mul_pow,mul_mul_mul_comm,← sq,sq_sign,one_mul,one_mul]
    exact b
  unfold topCoeff middle bottom at k
  linear_combination signBit t * k

theorem Hit.transport (g : Mask) (o e : Bool) {q : ℚ}
    (h : Hit (source g o e U) q W) :
    Hit U q (AlgBridge.turn o (reflect e (signs g W))) := by
  have z := Hit.masked (U:=eig e (side o U)) g h
  have v : Hit (side o U) q (reflect e (signs g W)) := by
    cases e
    · exact z.reflected
    exact z
  cases o
  · exact v
  exact v.transposed

def OneConic (d : I → ℂ) (U : HF) (V : M) :=
  ∀ (o e t : Bool) (u : ℂ), SimpleCut d (velocity (normalMask t) o e V) u →
    Hit (source (normalMask t) o e U) (-1) (chart d Complex.I 1 u)

theorem moving_of_one (a : AlgebraicIndependent ℚ d) (h : Clear d V)
    (c : OneConic d U V) : Moving U := by
  apply moving_of_hits a h
  rintro ⟨o,e,t,i⟩
  let u := solution d V o (phaseBit e) (signBit t) i
  have z := normalize_cut h o e t u (candidate_zero h (o,e,t,i))
  have b := Hit.transport (U:=U) (normalMask t) o e (c o e t u z)
  rw [chart,normal_direction] at b
  have k : signBit t ≠ 0 := by cases t <;> simp [signBit]
  exact b.scale k

theorem seven_count {f : F ≃+* ℂ} (a : AlgebraicIndependent ℚ d)
    (h : AlgebraicIndependent ℚ (flat (f.mapMatrix U))) (r : rot U = U)
    (s : Six d U) (v : Clear d V) (w : OneConic d U V) : 416 ≤ Nat.card (Esc U) :=
  six_count a h r s (moving_of_one a v w)

end SP03.Series.DiagPhase.FlowPole
end
