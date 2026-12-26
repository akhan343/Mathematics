module
public import SP03.FlowRayTransfer
public import SP03.EscapeCeilEigen

/-! The eight conic sectors separate on actual pole leads. A velocity
automorphism transports every pole on the first conic to the chosen one. -/
@[expose] public section
noncomputable section
namespace SP03.Series.EscapeCeil
open Matrix Gauge.Plane.Pole DiagPhase DiagPhase.FlowPole AlgBridge
set_option maxHeartbeats 2000000

variable {d : I → ℂ} {V W : M} {p p' : Conic}

def base : Conic := (false,true,true)

/-- Membership in the three-dimensional span of the conic. The homogeneous
quadrics are automatic when testing an actual pole lead. -/
def Shape (d : I → ℂ) (p : Conic) (W : M) : Prop :=
  ∃ x y z : ℂ, W = AlgBridge.turn p.1
    (family d (phaseBit p.2.1) (signBit p.2.2) x y z)

theorem shape_base : Shape d base W ↔ ∃ x y z, W = family d Complex.I 1 x y z := by
  simp [Shape,base,phaseBit,signBit,AlgBridge.turn]

theorem Shape.eigen (w : Shape d p W) :
    std 4 ℂ * AlgBridge.turn p.1 W = phaseBit p.2.1 • AlgBridge.turn p.1 W := by
  obtain ⟨x,y,z,rfl⟩ := w
  rw [AlgBridge.turn_turn]
  exact eigen_lift _ (sq_phase _) _

theorem shapes (a : AlgebraicIndependent ℚ d) (u : Direction d W) :
    AlgBridge.Sector d W ↔ ∃ p, Shape d p W := by
  constructor
  · intro k
    obtain ⟨o,e,t,x,y,z,n,m,_,_,rfl⟩ := decompose a k
    obtain ⟨i,rfl⟩ := phase_exists n
    obtain ⟨j,rfl⟩ := sign_exists m
    exact ⟨(o,i,j),x,y,z,rfl⟩
  rintro ⟨p,g⟩
  exact ⟨u,p.1,_,sq_phase _,g.eigen⟩

theorem distinct_shapes (a : AlgebraicIndependent ℚ d) (u : Direction d W)
    (b : Shape d p W) (b' : Shape d p' W) : p = p' := by
  obtain ⟨o,e,t⟩ := p
  obtain ⟨o',e',t'⟩ := p'
  have g : std 4 ℂ * AlgBridge.turn o W = phaseBit e • AlgBridge.turn o W := b.eigen
  have g' : std 4 ℂ * AlgBridge.turn o' W = phaseBit e' • AlgBridge.turn o' W := b'.eigen
  have v := turn_direction o u
  have y : o = o' := by
    by_contra z
    have l : AlgBridge.turn o' W = (AlgBridge.turn o W)ᵀ := by
      cases o <;> cases o' <;> simp_all only [AlgBridge.turn,ite_true,Bool.false_eq_true,
        ite_false,not_true_eq_false,transpose_transpose]
    rw [l] at g'
    exact independent_of_transpose a (sq_phase e) g v (sq_phase e') g'
  subst o'
  have l := phaseBit_inj (smul_left_injective ℂ v.nz (g.symm.trans g'))
  subst e'
  obtain ⟨x,y,z,k⟩ := b
  obtain ⟨x',y',z',k'⟩ := b'
  have r : AlgBridge.turn o W = family d (phaseBit e) (signBit t) x y z := by
    rw [k]; exact AlgBridge.turn_turn _ _
  have r' : AlgBridge.turn o W = family d (phaseBit e) (signBit t') x' y' z' := by
    rw [k']; exact AlgBridge.turn_turn _ _
  have s := congrArg (fun A => AlgBridge.normalize d (core d A)) (r.symm.trans r')
  rw [recover a (sq_phase e),recover a (sq_phase e)] at s
  have n : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra! f
    apply v.nz
    rw [r,f.1,f.2.1,f.2.2]
    have q : blade (signBit t) 0 0 0 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [blade,six]
    simp [family,q,pull,AlgBridge.lift]
  rw [signBit_inj (blade_inj n s).1]

theorem Shape.scale (w : Shape d p W) (c : ℂ) : Shape d p (c • W) := by
  obtain ⟨x,y,z,rfl⟩ := w
  exact ⟨c*x,c*y,c*z,(BoundaryRoute.scaled _ _ _ _ _ _ _ _).symm⟩

theorem base_span :
    Shape d base W ↔ ∃ a b c : ℂ, W = a • cutA d + b • cutB d + c • cutC d := by
  have id (a b c : ℂ) : family d Complex.I 1 (c-a) (Complex.I*(a+c)) b =
      a • cutA d + b • cutB d + c • cutC d := by
    have v : blade 1 (c-a) (Complex.I*(a+c)) b =
        a • blade 1 (-1) Complex.I 0 + b • blade 1 0 0 1 + c • blade 1 1 Complex.I 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [blade,six] <;> ring
    simp only [cutA,cutB,cutC,family,v,AlgBridge.lift,pull,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul]
  rw [shape_base]
  constructor
  · rintro ⟨x,y,z,rfl⟩
    refine ⟨(-Complex.I*y-x)/2,z,(-Complex.I*y+x)/2,?_⟩
    rw [← id]
    congr 1
    · ring
    linear_combination y * Complex.I_sq
  rintro ⟨a,b,c,rfl⟩
  exact ⟨_,_,_,(id a b c).symm⟩

theorem base_map (f : ℂ ≃ₐ[FlowPole.constants d] ℂ) (w : Shape d base W) :
    Shape d base (f.toRingEquiv.mapMatrix W) := by
  obtain ⟨a,b,c,rfl⟩ := base_span.mp w
  have t (c : ℂ) (A : M) : f.toRingEquiv.mapMatrix (c • A) = f c • f.toRingEquiv.mapMatrix A :=
    Matrix.ext fun i j => map_mul f c (A i j)
  refine base_span.mpr ⟨f a,f b,f c,?_⟩
  rw [map_add,map_add,t,t,t,(fixes_chart f).1,(fixes_chart f).2.1,(fixes_chart f).2.2]

def change (p : Conic) (W : M) :=
  AlgBridge.turn p.1 (reflect p.2.1 (signs (normalMask p.2.2) W))

theorem change_inj (p : Conic) : Function.Injective (change p) := by
  intro W Z t
  have r := congrArg (AlgBridge.turn p.1) t
  rw [change,change,AlgBridge.turn_turn,AlgBridge.turn_turn] at r
  have g : signs (normalMask p.2.2) W = signs (normalMask p.2.2) Z := by
    unfold reflect at r
    split at r
    · exact r
    simpa only [mirror_twice] using congrArg Triple.mirror r
  have s (g : FlowPole.Mask) (A : M) : signs g (signs g A) = A := by
    rw [signs,signs,← Matrix.mul_assoc,← Matrix.mul_assoc,D_sq,Matrix.one_mul,
      Matrix.mul_assoc,D_sq,Matrix.mul_one]
  simpa only [s] using congrArg (signs (normalMask p.2.2)) g

theorem change_shape (p : Conic) : Shape d p (change p W) ↔ Shape d base W := by
  obtain ⟨o,e,t⟩ := p
  have r (x y z : ℂ) : change (o,e,t) (family d Complex.I 1 x y z) =
      signBit t • AlgBridge.turn o (family d (phaseBit e) (signBit t) x y z) :=
    normal_direction _ _ _ _ _ _ _
  constructor
  · intro w
    obtain ⟨x,y,z,h⟩ := w.scale (signBit t)
    change signBit t • change (o,e,t) W = AlgBridge.turn o
      (family d (phaseBit e) (signBit t) x y z) at h
    refine shape_base.mpr ⟨x,y,z,change_inj (o,e,t) ?_⟩
    rw [r,← h,smul_smul,← pow_two,sq_sign,one_smul]
  intro w
  obtain ⟨x,y,z,rfl⟩ := shape_base.mp w
  rw [r]
  exact Shape.scale ⟨x,y,z,rfl⟩ _

#print axioms distinct_shapes
#print axioms base_map
#print axioms change_shape

end SP03.Series.EscapeCeil
end
