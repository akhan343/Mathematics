module
public import SP03.DiagPhaseSection
public import SP03.RayBalance

/-! Projecting the conic through a space of velocities with no base point.
The second derivative handles a possible double fiber of the projection. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open Matrix Gauge.Plane.Pole AlgBridge DiagPhase BoundaryRoute
set_option maxHeartbeats 4200000

variable {d : Idx 4 → ℂ} {x y z e t : ℂ}
abbrev Derv := Derivation ℚ ℂ ℂ

private theorem fixed_sq (δ : Derv) {v : ℂ} (k : δ (v*v)=0) : δ v=0 := by
  by_cases h : v=0
  · simp [h]
  rw [Derivation.leibniz,smul_eq_mul] at k
  exact (mul_eq_zero.mp (add_self_eq_zero.mp k)).resolve_left h

theorem dturn (δ : Derv) (r : ∀ i, δ (d i)=0)
    (n : e*e= -1) (k : t^2=1) (b : Bool) (x y z : ℂ) :
    md δ (AlgBridge.turn b (family d e t x y z))=
      AlgBridge.turn b (family d e t (δ x) (δ y) (δ z)) := by
  have a : δ e=0 := fixed_sq δ (by rw [n]; simp)
  have l : δ t=0 := fixed_sq δ (by rw [← pow_two,k]; simp)
  have s (i : Fin 4) : δ (scaleRoot d i)=0 := by
    apply fixed_sq
    rw [← pow_two,scaleRoot_sq]
    simp [mass,ratio,plus,minus,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,r]
  have q (i j : Fin 4) : δ (blade t x y z i j)=blade t (δ x) (δ y) (δ z) i j := by
    fin_cases i <;> fin_cases j <;> simp [blade,six,Derivation.leibniz,l]
  have w : md δ (family d e t x y z)=family d e t (δ x) (δ y) (δ z) := by
    ext (i|i) (v|v) <;>
      simp [md,family,blocks_lift d n,pull,undoMat,invB,ratio,plus,minus,div_eq_mul_inv,
        Derivation.leibniz,Derivation.leibniz_inv,r,s,a,q,mul_comm,mul_left_comm,mul_assoc]
  cases b
  · exact w
  exact congrArg Matrix.transpose w

theorem join_turn (b : Bool) (d : Idx 4 → ℂ) (e t u x y z i j k : ℂ) :
    AlgBridge.turn b (family d e t (u*x+i) (u*y+j) (u*z+k)) =
    u • AlgBridge.turn b (family d e t x y z) + AlgBridge.turn b (family d e t i j k) := by
  have w : blade t (u*x+i) (u*y+j) (u*z+k) = u • blade t x y z + blade t i j k := by
    ext p q
    fin_cases p <;> fin_cases q <;> simp [blade,six] <;> ring
  cases b <;> simp only [AlgBridge.turn,Bool.false_eq_true,ite_false,ite_true,family,w,
    AlgBridge.lift,pull,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    transpose_add,transpose_smul]

theorem tangent (δ : Derv) (h : x^2+y^2+z^2=0) :
    x*δ x+y*δ y+z*δ z=0 := by
  have w := congrArg δ h
  simp only [sq,map_add,Derivation.leibniz,smul_eq_mul,map_zero] at w
  linear_combination w/2

theorem bend (δ : Derv) (h : x^2+y^2+z^2=0) :
    ∃ u : ℂ, (u*δ x+δ (δ x))^2+(u*δ y+δ (δ y))^2+(u*δ z+δ (δ z))^2=0 ∧
      ((u*δ x+δ (δ x))≠0 ∨ (u*δ y+δ (δ y))≠0 ∨ (u*δ z+δ (δ z))≠0) ∨
    (δ x)^2+(δ y)^2+(δ z)^2=0 := by
  by_cases a : (δ x)^2+(δ y)^2+(δ z)^2=0
  · exact ⟨0,Or.inr a⟩
  let g := δ x*δ (δ x)+δ y*δ (δ y)+δ z*δ (δ z)
  let r := δ (δ x)^2+δ (δ y)^2+δ (δ z)^2
  let u := BoundaryRoute.root (δ x ^ 2 + δ y ^ 2 + δ z ^ 2) g r true
  have w := (root_iff (g:=g) (r:=r) a u).mpr ⟨true,rfl⟩
  refine ⟨u,Or.inl ⟨?_,?_⟩⟩
  · dsimp only [g,r] at w
    linear_combination w
  by_contra! b
  have l := tangent δ h
  have m := congrArg δ l
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_zero] at m
  apply a
  linear_combination m + u*l - x*b.1 - y*b.2.1 - z*b.2.2


theorem fixed_of_orthogonal {W : M} (a : AlgebraicIndependent ℚ d)
    (w : AlgBridge.Sector d W) (δ : Derv) (r : ∀ i, δ (d i)=0)
    (h : ∀ Z, AlgBridge.Sector d Z → ∃ A : M, pairing Z A ≠ 0 ∧
      pairing (md δ W) A=0 ∧ pairing (md δ (md δ W)) A=0) :
    md δ W=0 := by
  obtain ⟨b,e,t,x,y,z,n,k,m,_,rfl⟩ := decompose a w
  simp only [dturn δ r n k] at h ⊢
  have ok (i j l : ℂ) (p : i^2+j^2+l^2=0) (u : i≠0 ∨ j≠0 ∨ l≠0) :
      AlgBridge.Sector d (AlgBridge.turn b (family d e t i j l)) :=
    oriented b n ((conic_direction_iff a n).mpr ⟨t,i,j,l,k,p,u,rfl⟩)
  obtain ⟨u,⟨p,v⟩|p⟩ := bend δ m
  · obtain ⟨A,ne,g,f⟩ := h _ (ok _ _ _ p v)
    apply False.elim
    apply ne
    rw [join_turn,pairing,transpose_add,transpose_smul,Matrix.add_mul,Matrix.smul_mul,
      trace_add,trace_smul,← pairing,← pairing,g,f,smul_zero,add_zero]
  by_cases y' : δ x≠0 ∨ δ y≠0 ∨ δ z≠0
  · obtain ⟨A,ne,g,_⟩ := h _ (ok _ _ _ p y')
    exact False.elim (ne g)
  push Not at y'
  have k₀ : blade t 0 0 0=0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blade,six]
  simp [y'.1,y'.2.1,y'.2.2,AlgBridge.turn,family,AlgBridge.lift,pull,k₀]

#print axioms fixed_of_orthogonal

end SP03.Series.PoleVariation
end
