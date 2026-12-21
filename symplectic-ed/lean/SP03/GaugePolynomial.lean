module
public import SP03.GaugeRoot

/-! Two square polynomial equations and one open condition. Each
square equation combines a symmetric Gram error with a skew error. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]

def cramer (M : Matrix (Row m r) (Row m r) R) (E : Tall m r R) :=
  M.adjugate *ᵥ join E 0

def error (J : Mat m R) (A : Tall m r R) (d : R) (L : Sq r R) :=
  Aᵀ*A - d^2 • L + Aᵀ*J*A

abbrev Output (r : ℕ) (R : Type) := R × Sq r R × Sq r R

def equations (J : Mat m R) (E : Tall m r R) (K L : Sq r R)
    (M : Matrix (Row m r) (Row m r) R) : Output r R :=
  let v := cramer M E
  let A := fstM v
  let B := sndM v
  (M.det * (Eᵀ*A).det * (Bᵀ*E).det, error J A M.det L, error J B M.det K)

def program (J U : Mat m R) (E : Tall m r R) (a : R) (X Y : Sq r R) : Output r R :=
  let K := a • (X+Xᵀ)
  let L := a • (Y+Yᵀ)
  equations J E K L (operator J U (E*Eᵀ) K L (a • (X-Xᵀ)) (a • (Y-Yᵀ)))

def passes (result : Output r R) := result.1 ≠ 0 ∧ result.2.1=0 ∧ result.2.2=0

variable {R' : Type} [CommRing R']
def transport (f : R →+* R') (t : Output r R) : Output r R' :=
  (f t.1,t.2.1.map f,t.2.2.map f)

theorem map_cramer (f : R →+* R') (M : Matrix (Row m r) (Row m r) R) (E : Tall m r R) :
    f ∘ cramer M E = cramer (M.map f) (E.map f) := by
  have w : f ∘ join E 0 = join (E.map f) 0 := by
    funext i
    cases i <;> simp [join,line]
  have b : M.adjugate.map f=(M.map f).adjugate := f.map_adjugate M
  funext i
  rw [Function.comp_apply,cramer,cramer,RingHom.map_mulVec,b,w]

theorem map_equations (f : R →+* R') (J : Mat m R) (E : Tall m r R) (K L : Sq r R)
    (M : Matrix (Row m r) (Row m r) R) :
    transport f (equations J E K L M) =
    equations (J.map f) (E.map f) (K.map f) (L.map f) (M.map f) := by
  have t {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι R) :
      f C.det=(C.map f).det := f.map_det C
  have u (v : Row m r → R) : (fstM v).map f = fstM (f ∘ v) := rfl
  have w (v : Row m r → R) : (sndM v).map f = sndM (f ∘ v) := rfl
  simp only [equations,transport,error,map_mul,t,Matrix.map_mul,Matrix.transpose_map,u,w,
    map_cramer,Matrix.map_add f (map_add f),Matrix.map_sub f (map_sub f),
    Matrix.map_smulₛₗ f f _ (map_mul f _),map_pow]

theorem map_program (f : R →+* R') (J U : Mat m R) (E : Tall m r R) (a : R) (X Y : Sq r R) :
    transport f (program J U E a X Y) =
      program (J.map f) (U.map f) (E.map f) (f a) (X.map f) (Y.map f) := by
  simp only [program,map_equations,map_operator,Matrix.map_mul,Matrix.transpose_map,
    Matrix.map_add f (map_add f),Matrix.map_sub f (map_sub f),Matrix.map_smulₛₗ f f _ (map_mul f _)]

abbrev Letter (r : ℕ) := Bool × Fin r × Fin r
def input (p : Args r) (i : Letter r) :=
  if i.1 then p.1 i.2.1 i.2.2 else p.2 i.2.1 i.2.2

open MvPolynomial in
def polynomials (E : Thin m r) (U : ComplexMat m) : Output r (MvPolynomial (Letter r) ℂ) :=
  program ((std m ℂ).map C) (U.map C) (E.map C) (C (2:ℂ)⁻¹)
    (of fun i j => X (true,i,j)) (of fun i j => X (false,i,j))

theorem evaluate (E : Thin m r) (U : ComplexMat m) (p : Args r) :
    transport (MvPolynomial.eval (input p)) (polynomials E U) =
      equations (std m ℂ) E (sym p.1) (sym p.2) (system E U p) := by
  let f := MvPolynomial.eval (input p)
  have u {ι κ : Type} (A : Matrix ι κ ℂ) : (A.map MvPolynomial.C).map f=A := by
    ext
    simp [f]
  have x : (of fun i j => MvPolynomial.X (true,i,j)).map f=p.1 := by
    ext
    simp [f,input]
  have y : (of fun i j => MvPolynomial.X (false,i,j)).map f=p.2 := by
    ext
    simp [f,input]
  change transport f _ = _
  rw [polynomials,map_program,u,u,u,x,y,show f (MvPolynomial.C (2:ℂ)⁻¹)=(2:ℂ)⁻¹ by simp [f]]
  rfl

end SP03.Series.Gauge
end
