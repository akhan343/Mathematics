module
public import SP03.PrimeEmbedding

/-! The square system and its Jacobian commute with arbitrary changes of coefficient ring. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeLift
open Matrix
variable {m p : ℕ}

variable {R S : Type} [CommRing R] [CommRing S]

def eqs (U X : Mat m R) :=
  let J := -Matrix.J (Fin m) R
  let A := (U-X)ᵀ * X * J
  Xᵀ*J*X-J+(A+Aᵀ)

def slope (U X H : Mat m R) :=
  let J := -Matrix.J (Fin m) R
  let B := (U-X)ᵀ*H*J-Hᵀ*X*J
  Hᵀ*J*X+Xᵀ*J*H+(B+Bᵀ)

def quadratic (H : Mat m R) :=
  let J := -Matrix.J (Fin m) R
  Hᵀ*J*H-(Hᵀ*H*J+(Hᵀ*H*J)ᵀ)

def op (U X : Mat m R) : Module.End R (Mat m R) where
  toFun := slope U X
  map_add' H K := by
    simp only [slope,transpose_add,transpose_sub,Matrix.mul_add,Matrix.add_mul]
    abel
  map_smul' c H := by
    simp only [slope,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_add,
      transpose_sub]
    rfl

theorem expansion (U X H : Mat m R) (t : R) :
    eqs U (X+t • H) = eqs U X + t • slope U X H + t^2 • quadratic H := by
  simp only [eqs,slope,quadratic,sub_add_eq_sub_sub,Matrix.mul_add,Matrix.add_mul,
    Matrix.sub_mul,transpose_add,transpose_smul,Matrix.mul_smul,Matrix.smul_mul,
    smul_sub,smul_add,transpose_sub,smul_smul,sq]
  abel

theorem eqs_map (f : R →+* S) (U X : Mat m R) :
    f.mapMatrix (eqs U X)=eqs (f.mapMatrix U) (f.mapMatrix X) := by
  have t (H : Mat m R) : f.mapMatrix Hᵀ=(f.mapMatrix H)ᵀ := rfl
  have j : f.mapMatrix (Matrix.J (Fin m) R)=Matrix.J (Fin m) S := by
    rw [RingHom.mapMatrix_apply,Matrix.map_J]
  simp only [eqs,t,map_add,map_sub,map_neg,map_mul,j]

theorem slope_map (f : R →+* S) (U X H : Mat m R) :
    f.mapMatrix (slope U X H)=slope (f.mapMatrix U) (f.mapMatrix X) (f.mapMatrix H) := by
  have t (H : Mat m R) : f.mapMatrix Hᵀ=(f.mapMatrix H)ᵀ := rfl
  have j : f.mapMatrix (Matrix.J (Fin m) R)=Matrix.J (Fin m) S := by
    rw [RingHom.mapMatrix_apply,Matrix.map_J]
  simp only [slope,t,map_add,map_sub,map_neg,map_mul,j]

def jac (U X : Mat m R) : Matrix (Entry m) (Entry m) R :=
  of fun i j => slope U X (single j.1 j.2 1) i.1 i.2

theorem jac_map (f : R →+* S) (U X : Mat m R) :
    f.mapMatrix (jac U X)=jac (f.mapMatrix U) (f.mapMatrix X) := by
  ext i j
  have t := slope_map f U X (single j.1 j.2 1)
  rw [RingHom.mapMatrix_apply f (single _ _ _),Matrix.map_single,map_one] at t
  exact congrArg (fun M : Mat m S => M i.1 i.2) t

theorem jac_det (U X : Mat m R) : (jac U X).det=LinearMap.det (op U X) := by
  let b := Matrix.stdBasis R (Idx m) (Idx m)
  rw [← LinearMap.det_toMatrix b]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [LinearMap.toMatrix_apply,show b (k,l) = _ from Matrix.stdBasis_eq_single R k l]
  rfl

theorem jac_inj {K : Type} [Field K] {U X : Mat m K} (j : (jac U X).det ≠ 0) :
    Function.Injective (op U X) := by
  rwa [← LinearMap.ker_eq_bot,← LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← jac_det]

def Simple (U X : Mat m R) : Prop := eqs U X=0 ∧ (jac U X).det≠0

theorem complex_point {U X : ComplexMat m} (s : Simple U X) :
    critical U X ∧ Function.Injective (linOp U X) := by
  refine ⟨(full_zero (flat U) (flat X)).mp ?_,jac_inj s.2⟩
  exact congrArg flat s.1

end SP03.PrimeLift
