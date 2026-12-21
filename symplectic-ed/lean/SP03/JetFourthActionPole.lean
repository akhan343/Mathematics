module
public import SP03.JetFourthActionNormalize
public import SP03.JetTraceOrdinary

/-! Constant and quadratic coefficients of the normalized triple pole. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame.Normalize
open Matrix DiagPole Jet
set_option maxHeartbeats 3400000
variable {L R : ComplexMat 4} {H : B F} {H₂ : B ℂ} {Y P : JetFrame.M F}

def top (H₂ : B ℂ) : JetFrame.M ℂ :=
  !![H₂ᵀ*k,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0]

def error (H₂ v : B ℂ) := actC v * (top H₂ * g)

theorem error_block (H₂ v : B ℂ) : error H₂ v 3 0 = 0 := by
  simp only [error, Matrix.mul_apply]
  simp [actC,top,g,Fin.sum_univ_succ]

theorem top_jet (u : Diff 1 H 0) (w : readTwo H = H₂) :
    Jet.Action.Second (join (diagLift H*Plan.lead)) (DiagPole.lead ℂ) 0 (join (top H₂)) := by
  have t : TriB (Hᵀ*k) k 0 (H₂ᵀ*k) := by
    simpa using (tri u w).tr.mul TriB.blade
  have e : TriB 0 0 0 0 := by simpa only [map_zero] using TriB.const 0
  have k (i j : Fin 4) : TriB ((diagLift H * (Plan.lead : JetFrame.M F)) i j) ((Plan.lead : JetFrame.M ℂ) i j) 0 (top H₂ i j) := by
    fin_cases i <;> fin_cases j <;>
      simp [diagLift,Matrix.mul_apply,Plan.lead,top,Fin.sum_univ_succ] <;>
      first | exact t | exact e
  rw [← join_lead]
  exact fun i j q v => (k (place i) (place j) (lane i) (lane j)).remainder q v

theorem const (A : ComplexMat 4) : Jet.Action.Second (put A) A 0 0 := by
  rw [Jet.Action.Second,Jet.FiniteCore.mono_null,Jet.FiniteCore.mono_null,add_zero,add_zero,
    show datum A = put A from rfl,sub_self]
  exact low_zero _

theorem front_jet (L R : ComplexMat 4) (u : Diff 1 H 0) (w : readTwo H = H₂) :
    Jet.Action.Second (basis (put L) (put R) (diagLift H * Plan.lead))
      (L*DiagPole.lead ℂ*Rᵀ) 0 (basis L R (top H₂)) := by
  have t := ((const L).mul (top_jet u w)).mul (const Rᵀ)
  simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero] at t
  rw [basis, ← DiagPole.put_tr]
  exact t

theorem tail_killed (f : DiagPole.Frame L R DiagPole.e) (H : B F)
    (p : ∀ i, Y 0 i=0) (v : B ℂ) :
    datum (data L L (actC v)) * basis (put L) (put R) (diagLift H * Y) = 0 := by
  have e : putM (actC v) * (diagLift H*Y) = 0 := by
    ext i j : 1
    simp only [Matrix.mul_apply]
    have a (i j : Fin 4) : putM (actC v) i j = putB (actC v i j) := rfl
    simp only [a]
    fin_cases i <;> simp [actC,diagLift,p,Fin.sum_univ_succ,-RingHom.mapMatrix_apply]
  rw [show datum (data L L (actC v)) = put (data L L (actC v)) from rfl,
    put_data, data, basis]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (back (put L)) (put L),back_left f.put_frame.left,Matrix.one_mul,
    ← Matrix.mul_assoc (join _), ← join_mul, e, show join (0 : JetFrame.M F)=0 from rfl,
    Matrix.zero_mul,Matrix.mul_zero]

theorem error_map (f : DiagPole.Frame L R DiagPole.e) (H₂ v : B ℂ) :
    data L L (actC v) * basis L R (top H₂) = data L R (error H₂ v) := by
  rw [Third.data_basis f,Second.data_mul f.left]
  rfl

theorem split {K : Type} [Field K] (L R : Mat 4 K) (D P Q : JetFrame.M K) (a b : K) :
    basis L R (D * (a • P + b • Q)) =
      a • basis L R (D*P) + b • basis L R (D*Q) := by
  simp only [basis,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,join_add,join_smul]

theorem before_pair {U : Mat 4 F} {c : ℂ} (f : DiagPole.Frame L R DiagPole.e)
    (a : Before L R U c H₂) :
    ∃ (Z G : Mat 4 F) (r : F), OverCoeff c r ∧ c ≠ 0 ∧ low 0 G ∧
      Jet.Action.Second Z (L*DiagPole.lead ℂ*Rᵀ) 0 (basis L R (top H₂)) ∧
      (∀ v, datum (data L L (actC v)) * G = 0) ∧
      critical U ((r*parameter^3)⁻¹ • Z + parameter⁻¹ • G) := by
  obtain ⟨P,Y,H,r,h,t,v,w,z,l,p,e,k⟩ := a
  have m := act f.put_frame z k
  rw [split] at m
  refine ⟨basis (put L) (put R) (diagLift H * Plan.lead),
    basis (put L) (put R) (diagLift H * Y),r,h,t,?_,front_jet L R v w,tail_killed f H p,?_⟩
  · apply low_basis
    rw [join_mul]
    exact (integral v).right l
  rw [e]
  exact m

#print axioms before_pair
end SP03.Series.JetFrame.Normalize
end
