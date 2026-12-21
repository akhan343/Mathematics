module
public import SP03.PrimeExact

/-! The polynomial ideal over the test field and the linear coefficient
of the equations along a coordinate line. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift MvPolynomial
variable {m : ℕ} {K : Type} [CommRing K]


abbrev Pol (m : ℕ) (K : Type) [CommRing K] := MvPolynomial (Entry m) K
def generic (m : ℕ) (K : Type) [CommRing K] : Mat m (Pol m K) := of fun i j => X (i,j)
def constMat (U : Mat m K) := (C : K →+* Pol m K).mapMatrix U
def equations (U : Mat m K) (i : Entry m) :=
  eqs (constMat U) (generic m K) i.1 i.2
def ideal (U : Mat m K) := Ideal.span (Set.range (equations U))
def determinant (U : Mat m K) := (jac (constMat U) (generic m K)).det
abbrev AlgebraAt (U : Mat m K) := Pol m K ⧸ ideal U

def entries {S : Type} (Y : Mat m S) (i : Entry m) := Y i.1 i.2
theorem entries_injective {S : Type} : Function.Injective (entries (m:=m) (S:=S)) :=
  fun _ _ e => Matrix.ext fun a b => congrFun e (a,b)

theorem sub_generic {R : Type} [CommRing R] (A : Mat m R) (f : K →+* R) :
    (eval₂Hom f (entries A)).mapMatrix (generic m K) = A :=
  Matrix.ext fun i j => eval₂Hom_X' f _ (i,j)

theorem sub_const {R : Type} [CommRing R] (A : Mat m R) (f : K →+* R) (U : Mat m K) :
    (eval₂Hom f (entries A)).mapMatrix (constMat U) = f.mapMatrix U :=
  Matrix.ext fun i j => eval₂Hom_C f _ (U i j)

theorem poly_eq (A U : Mat m K) (i : Entry m) :
    eval (entries A) (equations U i) = eqs U A i.1 i.2 := by
  let f := eval₂Hom (RingHom.id K) (entries A)
  change f.mapMatrix (eqs (constMat U) (generic m K)) i.1 i.2 = _
  unfold f
  rw [eqs_map,sub_generic,sub_const]
  rfl

theorem det_eq (A U : Mat m K) :
    eval (entries A) (determinant U) = (jac U A).det := by
  let f := eval₂Hom (RingHom.id K) (entries A)
  change f (jac (constMat U) (generic m K)).det = _
  unfold f
  rw [RingHom.map_det,jac_map,sub_generic,sub_const]
  rfl

def along (A H : Mat m K) : Pol m K →+* Polynomial K :=
  eval₂Hom Polynomial.C (entries (Polynomial.C.mapMatrix A +
    (Polynomial.X : Polynomial K) • Polynomial.C.mapMatrix H))

theorem linear_coeff (A U H : Mat m K) (i : Entry m) :
    (along A H (equations U i)).coeff 1 = slope U A H i.1 i.2 := by
  change ((along A H).mapMatrix (eqs (constMat U) (generic m K)) i.1 i.2).coeff 1 = _
  rw [along,eqs_map,sub_const,sub_generic,expansion,← eqs_map,← slope_map]
  simp [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,RingHom.mapMatrix_apply,
    Matrix.map_apply,Polynomial.coeff_C,
    Polynomial.coeff_X_pow_mul']

theorem along_X (A H : Mat m K) (j : Entry m) :
    along A H (X j-C (entries A j)) = Polynomial.X * Polynomial.C (entries H j) := by
  rw [map_sub,along,eval₂Hom_X',eval₂Hom_C]
  exact add_sub_cancel_left _ _

theorem along_zero (A H : Mat m K) (q : Pol m K) :
    (along A H q).coeff 0 = eval (entries A) q := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction q using MvPolynomial.induction_on with
  | C a => rw [along,eval₂Hom_C,Polynomial.eval_C,eval_C]
  | add a b ha hb => rw [map_add,Polynomial.eval_add,ha,hb,map_add]
  | mul_X a i h =>
    rw [map_mul,Polynomial.eval_mul,h,map_mul,eval_X]
    congr 1
    rw [along,eval₂Hom_X']
    change Polynomial.eval 0 (Polynomial.C (entries A i) +
      Polynomial.X * Polynomial.C (entries H i))=_
    simp

end SP03.PrimeFiber
