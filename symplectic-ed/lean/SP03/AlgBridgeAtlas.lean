module
public import SP03.AlgBridgeConic

/-! Explicit coordinates on the rank-four elementary eigendirections. -/
@[expose] public section
noncomputable section
namespace SP03.Series.AlgBridge
open Matrix Gauge.Plane Gauge.Plane.Pole

variable {m : ℕ} {d : Idx m → ℂ} {e : ℂ}

def scaleRoot (d : Idx m → ℂ) (i : Fin m) : ℂ :=
  (IsAlgClosed.exists_pow_nat_eq (mass d i) (n:=2) (by decide)).choose
def scaleMat (d : Idx m → ℂ) := diagonal (scaleRoot d)
def undoMat (d : Idx m → ℂ) := diagonal fun i => (scaleRoot d i)⁻¹
def normalize (d : Idx m → ℂ) (K : Block m) := scaleMat d*K*scaleMat d
def pull (d : Idx m → ℂ) (A : Block m) := undoMat d*A*undoMat d

theorem scaleRoot_sq (d : Idx m → ℂ) (i : Fin m) : scaleRoot d i ^ 2 = mass d i :=
  (IsAlgClosed.exists_pow_nat_eq (mass d i) (n:=2) (by decide)).choose_spec

theorem scaleRoot_ne (a : AlgebraicIndependent ℚ d) (i : Fin m) : scaleRoot d i≠0 := by
  intro h
  exact mass_ne a i (by rw [← scaleRoot_sq,h]; simp)

theorem scale_mul (d : Idx m → ℂ) : scaleMat d * scaleMat d=diagonal (mass d) := by
  rw [scaleMat,diagonal_mul_diagonal]
  simp [← pow_two,scaleRoot_sq]

theorem undo_scale (a : AlgebraicIndependent ℚ d) : undoMat d * scaleMat d=1 := by
  rw [undoMat,scaleMat,diagonal_mul_diagonal]
  simp [inv_mul_cancel₀ (scaleRoot_ne a _)]

theorem scale_undo (a : AlgebraicIndependent ℚ d) : scaleMat d * undoMat d=1 := by
  rw [undoMat,scaleMat,diagonal_mul_diagonal]
  simp [mul_inv_cancel₀ (scaleRoot_ne a _)]

theorem normalize_pull (a : AlgebraicIndependent ℚ d) (A : Block m) :
    normalize d (pull d A)=A := by
  rw [normalize,pull,← Matrix.mul_assoc _ (undoMat d*A),← Matrix.mul_assoc _ (undoMat d),
    scale_undo a,Matrix.one_mul,Matrix.mul_assoc,undo_scale a,Matrix.mul_one]

theorem pull_normalize (a : AlgebraicIndependent ℚ d) (K : Block m) :
    pull d (normalize d K)=K := by
  rw [normalize,pull,← Matrix.mul_assoc _ (scaleMat d*K),← Matrix.mul_assoc _ (scaleMat d),
    undo_scale a,Matrix.one_mul,Matrix.mul_assoc,scale_undo a,Matrix.mul_one]

theorem normalized_model (a : AlgebraicIndependent ℚ d) {K : Block m} (h : Model d K) :
    normalize d K≠0 ∧ (normalize d K)ᵀ= -(normalize d K) ∧ normalize d K*normalize d K=0 := by
  refine ⟨fun u => h.1 ((pull_normalize a K).symm.trans (by simp [u,pull])),?_,?_⟩
  · rw [normalize,transpose_mul,transpose_mul,h.2.1,Matrix.neg_mul,Matrix.mul_neg,
      ← Matrix.mul_assoc,scaleMat,diagonal_transpose]
  · rw [normalize,← Matrix.mul_assoc _ (scaleMat d*K),← Matrix.mul_assoc _ (scaleMat d),
      Matrix.mul_assoc _ (scaleMat d) (scaleMat d),scale_mul d,Matrix.mul_assoc (scaleMat d) K,
      Matrix.mul_assoc (scaleMat d) _ K,h.2.2,Matrix.mul_zero,Matrix.zero_mul]

theorem model_pull (a : AlgebraicIndependent ℚ d) {A : Block m} (z : A≠0) (s : Aᵀ= -A)
    (h : A*A=0) : Model d (pull d A) := by
  refine ⟨fun u => z ((normalize_pull a A).symm.trans (by simp [u,normalize])),?_,?_⟩
  · rw [pull,transpose_mul,transpose_mul,s,Matrix.neg_mul,Matrix.mul_neg,
      ← Matrix.mul_assoc,undoMat,diagonal_transpose]
  · rw [pull,← scale_mul d,← Matrix.mul_assoc _ (scaleMat d) (scaleMat d),
      Matrix.mul_assoc _ (undoMat d) (scaleMat d),undo_scale a,
      Matrix.mul_one,← Matrix.mul_assoc _ (undoMat d*A),← Matrix.mul_assoc _ (undoMat d),
      Matrix.mul_assoc _ (scaleMat d),scale_undo a,Matrix.mul_one,Matrix.mul_assoc _ A A,h,
      Matrix.mul_zero,Matrix.zero_mul]

section OrderFour
variable {d : Idx 4 → ℂ} {W : ComplexMat 4} {t x y z : ℂ}

def family (d : Idx 4 → ℂ) (e t x y z : ℂ) :=
  lift d e (pull d (blade t x y z))

theorem recover (a : AlgebraicIndependent ℚ d) (n : e*e= -1) (t x y z : ℂ) :
    normalize d (core d (family d e t x y z))=blade t x y z := by
  rw [family,core_lift a n,normalize_pull a]

theorem conic_direction_iff (a : AlgebraicIndependent ℚ d) (n : e*e= -1) :
    (Direction d W ∧ std 4 ℂ * W=e • W) ↔
      ∃ t x y z : ℂ, t^2=1 ∧ x^2+y^2+z^2=0 ∧ (x≠0 ∨ y≠0 ∨ z≠0) ∧
         W=family d e t x y z := by
  rw [eigen_direction_iff a n]
  constructor
  · rintro ⟨K,k,rfl⟩
    obtain ⟨z,h⟩ := normalized_model a k
    obtain ⟨t,x,y,w,s,c,r⟩ := conic_iff.mp h
    refine ⟨t,x,y,w,s,c,blade_nonzero.mp (r ▸ z),?_⟩
    rw [family,← r,pull_normalize a]
  rintro ⟨t,x,y,z,s,c,h,rfl⟩
  exact ⟨_,model_pull a (blade_nonzero.mpr h) (blade_skew t x y z) (blade_null s c),rfl⟩

theorem independent_of_transpose (a : AlgebraicIndependent ℚ d) (n : e*e= -1)
    (s : std 4 ℂ * W=e • W) (h : Direction d W)
    {f : ℂ} (p : f*f= -1) : std 4 ℂ * Wᵀ≠f • Wᵀ := by
  intro r
  have k (i : Idx 4) (j : Fin 4) : W i (.inl j)=0 := by
    have v := row_eigen r j i
    rw [transpose_apply,transpose_apply,col_eigen a n s h.left] at v
    by_contra w
    have q : e*ratio d j=f := mul_right_cancel₀ w (by rw [← v]; ring)
    rw [← q,mul_mul_mul_comm,n,neg_mul,one_mul,neg_inj] at p
    exact mass_ne a j (sub_eq_zero.mpr p.symm)
  apply h.nz
  ext i (j|j)
  · exact k i j
  rw [col_eigen a n s h.left,k,mul_zero,zero_mul,Matrix.zero_apply]

end OrderFour
end SP03.Series.AlgBridge
end

