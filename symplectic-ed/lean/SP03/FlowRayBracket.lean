module
public import SP03.FlowRayPartial

/-! A determinant for the common tangent equations at the first perturbed coefficient. -/
@[expose] public section
noncomputable section
namespace SP03.Series.BoundaryRoute
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 400000
variable {m : ℕ} {d : Idx m → ℂ} {V W : ComplexMat m}

def bracket {R : Type} [CommRing R] (u : Idx m → R) (B : Mat m R) : Mat m R :=
  let H := (diagonal u).adjugate * Bᵀ
  let J₀ := -Matrix.J (Fin m) R
  H*J₀ - J₀*H

theorem bracket_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (u : Idx m → R) (B : Mat m R) :
    f.mapMatrix (bracket u B) = bracket (f ∘ u) (f.mapMatrix B) := by
  have j : f.mapMatrix (Matrix.J (Fin m) R) = Matrix.J (Fin m) S := by
    rw [RingHom.mapMatrix_apply,Matrix.map_J]
  have t : f.mapMatrix (diagonal u) = diagonal (f ∘ u) := by
    ext i k
    by_cases a : i=k <;> simp [a]
  have r : f.mapMatrix (diagonal u).adjugate = (f.mapMatrix (diagonal u)).adjugate :=
    f.map_adjugate _
  simp only [bracket,map_sub,map_mul,map_neg,j,r,t]
  rfl

open Triple in
theorem bracket_witness (m : ℕ) :
    (bracket (m:=m) (fun _ => 1) (diagonal (parity ℂ))).det ≠ 0 := by
  let P : ComplexMat m := diagonal (parity ℂ)
  have p : P*P=1 := by
    rw [show P=diagonal (parity ℂ) by rfl,diagonal_mul_diagonal]
    have h : (fun i : Idx m => parity ℂ i * parity ℂ i) = fun _ => 1 := by
      funext i; cases i <;> simp [parity]
    rw [h,diagonal_one]
  have t : P * std m ℂ * P = -std m ℂ := mirror_j
  have e : std m ℂ * P= -(P*std m ℂ) := by
    have y := congrArg (fun A => P*A) t
    simpa only [← Matrix.mul_assoc,p,Matrix.one_mul,Matrix.mul_neg] using y
  have v : bracket (m:=m) (fun _ => 1) P = (2:ℂ) • (P*std m ℂ) := by
    unfold bracket
    dsimp only
    rw [diagonal_one,adjugate_one,Matrix.one_mul,show Pᵀ=P from diagonal_transpose _]
    change P * std m ℂ - std m ℂ * P = _
    rw [e,sub_neg_eq_add,two_smul ℂ]
  have s : (std m ℂ).det ≠ 0 := by
    have j := congrArg Matrix.det (std_square (m:=m) (F:=ℂ))
    intro z
    rw [det_mul,z,zero_mul,det_neg,det_one] at j
    simp at j
  have h : P.det ≠ 0 := by
    intro z
    have j := congrArg Matrix.det p
    simp [z] at j
  rw [v,det_smul,det_mul]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero h s)

theorem bracket_ne (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) :
    (bracket d V).det ≠ 0 := by
  let I := Idx m ⊕ Entry m
  let R := MvPolynomial I ℚ
  let u : Idx m → R := fun i => MvPolynomial.X (.inl i)
  let B : Mat m R := Matrix.of fun i j => MvPolynomial.X (.inr (i,j))
  have test (w : Idx m → ℂ) (A : ComplexMat m) :
      MvPolynomial.aeval (Sum.elim w (flat A)) (bracket u B).det = (bracket w A).det := by
    let g : R →+* ℂ := (MvPolynomial.aeval (Sum.elim w (flat A))).toRingHom
    have t : g ∘ u = w := funext fun i => MvPolynomial.aeval_X (R:=ℚ) (Sum.elim w (flat A)) (.inl i)
    have y : g.mapMatrix B=A := Matrix.ext fun i j => MvPolynomial.aeval_X (R:=ℚ) (Sum.elim w (flat A)) (.inr (i,j))
    change g (bracket u B).det = _
    rw [RingHom.map_det,bracket_map,t,y]
  intro z
  have x := algebraicIndependent_iff.mp h _ ((test d V).trans z)
  apply bracket_witness m
  rw [← test,x,map_zero]

end SP03.Series.BoundaryRoute
end
