module
public import SP03.CaseFlowCayley

/-! Differentiating the symplectic incidence and lifting in either orientation. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2400000
variable {X S D E H T : M} {U Y : HF}

def Available (X S E : M) :=
  ∃ H T, lie H ∧ skew T ∧ E = velocity X S H T

def Arc (D X E : M) := ∃ U Y : HF, ∃ L : M, critical U Y ∧ Jet U D E ∧ Jet Y X L

theorem product_sp {A B : HF} (a : Sp A) (b : Sp B) : Sp (A*B) := by
  simp only [Sp,transpose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (std 4 F) A B,← Matrix.mul_assoc Aᵀ _ B,
    ← Matrix.mul_assoc Aᵀ (std 4 F) A,a,← Matrix.mul_assoc,b]

theorem skew_linear (s : skew S) (t : skew T) : skew (datum S + mono 1 T) := by
  have a : datum (-S) = -datum S := map_neg (HahnSeries.C : ℂ →+* F).mapMatrix _
  have b : datum (-T) = -datum T := map_neg (HahnSeries.C : ℂ →+* F).mapMatrix _
  rw [skew,transpose_add]
  change datum Sᵀ+mono 1 Tᵀ = _
  have u {K : Type} [Field K] (a : K) (A : Mat 4 K) : a • (-A) = -(a • A) := smul_neg _ _
  rw [s,t,a,step_eq,step_eq,b,u,neg_add]

theorem actual (s : skew S) (x : Sp X) (d : D=X+J*X*S) (v : Available X S E) :
    Arc D X E := by
  obtain ⟨H,T,h,t,rfl⟩ := v
  obtain ⟨Y,c,k⟩ := curve h
  have b : Jet (datum X*Y) X (X*H) := by
    simpa only [Matrix.mul_one,Matrix.zero_mul,zero_add] using (Jet.const X).mul k
  let Z := datum X*Y
  let R := datum S+mono 1 T
  have p := product_sp (put_sp x) c
  refine ⟨Z+std 4 F*Z*R,Z,X*H,?_,?_,b⟩
  · have m : skew R := skew_linear s t
    refine polynomial_system.mpr ⟨p,?_⟩
    rw [multiplier_extract p rfl m]
    simp [skew,show Rᵀ= -R from m]
  · rw [d]
    simpa only [velocity,Matrix.zero_mul,zero_add,add_assoc] using
      b.add ((Jet.standard.mul b).mul (Jet.linear S T))

theorem Arc.tr (a : Arc D X E) : Arc Dᵀ Xᵀ Eᵀ := by
  obtain ⟨U,Y,L,c,u,y⟩ := a
  refine ⟨Uᵀ,Yᵀ,Lᵀ,?_,u.tr,y.tr⟩
  obtain ⟨g⟩ := complex_model
  exact (Series.transport g Uᵀ Yᵀ).mpr
    (Projective.transpose_critical ((Series.transport g U Y).mp c))

theorem Jet.neg {L : M} (y : Jet Y X L) : Jet (-Y) (-X) (-L) := by
  have r := Jet.const (0 : M)
  rw [show datum (0 : M) = 0 from map_zero (HahnSeries.C : ℂ →+* F).mapMatrix] at r
  simpa using r.sub y

theorem tangent {L : M} (x : Sp X) (a : Lᵀ*J*X+Xᵀ*J*L=0) :
    ∃ H, lie H ∧ L=X*H := by
  let H := -(J*Xᵀ*J*L)
  have b : X*H=L := by
    rw [show H=-(J*Xᵀ*J*L) from rfl,Matrix.mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,sp_reverse x,std_square,Matrix.neg_mul,Matrix.one_mul,neg_neg]
  refine ⟨H,?_,b.symm⟩
  rw [← b,transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc Xᵀ,← Matrix.mul_assoc (Xᵀ * J),x] at a
  exact a

theorem extract (s : skew S) (x : Sp X) (d : D=X+J*X*S) (v : Arc D X E) :
    Available X S E := by
  obtain ⟨U,Y,L,c,u,y⟩ := v
  obtain ⟨p,K,⟨k,l⟩,_⟩ := normal_iff.mp c
  have e := (y.tr.mul Jet.standard).mul y
  rw [show Yᵀ*std 4 F*Y=std 4 F from p] at e
  have m := (e.unique Jet.standard).2
  simp only [Matrix.mul_zero,add_zero] at m
  obtain ⟨H,h,rfl⟩ := tangent x m
  have b := ((((u.sub y).tr).mul y).mul Jet.standard).neg
  change Jet (-residual U Y) (-residual D X) _ at b
  rw [multiplier_extract p l k,multiplier_extract x d s,neg_neg,neg_neg] at b
  suffices ∀ T, Jet K S T → Available X S E from this _ b
  intro T r
  have z := r.tr
  rw [show Kᵀ= -K from k] at z
  refine ⟨H,T,h,(z.unique r.neg).2,?_⟩
  have w := y.add ((Jet.standard.mul y).mul r)
  rw [← l] at w
  simpa only [velocity,Matrix.zero_mul,zero_add,add_assoc] using (u.unique w).2

end SP03.Series.DiagPhase
end
