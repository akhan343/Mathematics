module
public import SP03.OddSplit

/-! Coordinate sign involutions on the actual polynomial critical algebra. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open MvPolynomial
variable {m : ℕ} {U : ComplexMat m}
structure Signs (U : ComplexMat m) where
  s : Idx m → ℂ
  sq : ∀ i, s i*s i=1
  data : ∀ i j, s i*U i j*s j=U i j
  form : ∀ i j, s i*std m ℂ i j*s j=std m ℂ i j

namespace Signs
variable (u : Signs U)
def act {R : Type} [CommRing R] [Algebra ℂ R] (Y : Mat m R) : Mat m R :=
  diagonal (fun i => algebraMap ℂ R (u.s i)) * Y *
    diagonal (fun i => algebraMap ℂ R (u.s i))

variable {R : Type} [CommRing R] [Algebra ℂ R]
theorem entry (Y : Mat m R) (i j) :
    u.act Y i j = algebraMap ℂ R (u.s i) * Y i j * algebraMap ℂ R (u.s j) := by
  rw [act,mul_diagonal,diagonal_mul]
theorem twice (Y : Mat m R) : u.act (u.act Y)=Y := by
  ext i j; rw [entry,entry]
  have t (i) : algebraMap ℂ R (u.s i)*algebraMap ℂ R (u.s i)=1 := by
    rw [← map_mul,u.sq,map_one]
  rw [← mul_assoc,← mul_assoc,t,one_mul,mul_assoc,t,mul_one]
theorem mul (Y Z : Mat m R) : u.act (Y*Z)=u.act Y*u.act Z := by
  ext i j
  simp only [entry,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have t : algebraMap ℂ R (u.s k)*algebraMap ℂ R (u.s k)=1 := by
    rw [← map_mul,u.sq,map_one]
  simp only [← mul_assoc]
  rw [mul_assoc _ _ (algebraMap ℂ R (u.s k)),t,mul_one]

theorem tr (Y : Mat m R) : u.act Yᵀ=(u.act Y)ᵀ := by
  simp [act,Matrix.mul_assoc]
theorem add (Y Z : Mat m R) : u.act (Y+Z)=u.act Y+u.act Z := by
  simp [act,Matrix.mul_add,Matrix.add_mul]
theorem sub (Y Z : Mat m R) : u.act (Y-Z)=u.act Y-u.act Z := by
  simp [act,Matrix.mul_sub,Matrix.sub_mul]

theorem constant (V : ComplexMat m) (v : ∀ i j, u.s i*V i j*u.s j=V i j) :
    u.act (constMat V)=constMat V := by
  apply Matrix.ext; intro i j; rw [entry]
  have h := congrArg (C : ℂ →+* PrimeFiber.Pol m ℂ) (v i j)
  rw [map_mul,map_mul] at h
  exact h

theorem form_const : u.act (-Matrix.J (Fin m) (PrimeFiber.Pol m ℂ))=
    -Matrix.J (Fin m) (PrimeFiber.Pol m ℂ) := by
  have a := u.constant _ u.form
  rw [constMat,std,map_neg,RingHom.mapMatrix_apply,Matrix.map_J] at a
  exact a

def subst : PrimeFiber.Pol m ℂ →ₐ[ℂ] PrimeFiber.Pol m ℂ :=
  aeval (PrimeFiber.entries (u.act (generic m ℂ)))

theorem subst2 (p : PrimeFiber.Pol m ℂ) : u.subst (u.subst p)=p := by
  have e : u.subst.comp u.subst = AlgHom.id ℂ _ := by
    ext i : 1
    simp only [AlgHom.comp_apply,AlgHom.id_apply,subst,aeval_X,PrimeFiber.entries,entry,generic,
      of_apply,map_mul,AlgHom.commutes]
    exact congrArg (fun Y : Mat m (PrimeFiber.Pol m ℂ) => Y i.1 i.2) (u.twice (generic m ℂ)) |>
      fun t => by simpa only [entry,generic,of_apply] using t
  exact congrArg (fun f : PrimeFiber.Pol m ℂ →ₐ[ℂ] PrimeFiber.Pol m ℂ => f p) e

theorem equations_subst (i : Entry m) : u.subst (equations U i) ∈ ideal U := by
  let f := u.subst.toRingHom
  have a : f.mapMatrix (constMat U)=constMat U := Matrix.ext fun j k => u.subst.commutes _
  have b : f.mapMatrix (generic m ℂ)=u.act (generic m ℂ) :=
    Matrix.ext fun j k => aeval_X _ (j,k)
  change f.mapMatrix (eqs (constMat U) (generic m ℂ)) i.1 i.2 ∈ _
  rw [eqs_map,a,b]
  have h : eqs (constMat U) (u.act (generic m ℂ))=u.act (eqs (constMat U) (generic m ℂ)) := by
    simp only [eqs,u.add,u.sub,u.mul,u.tr,form_const,u.constant U u.data]
  rw [h,entry]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩))

abbrev cls (U : ComplexMat m) := Ideal.Quotient.mkₐ ℂ (ideal U)
def flip : AlgebraAt U →ₐ[ℂ] AlgebraAt U :=
  Ideal.Quotient.liftₐ (ideal U) ((cls U).comp u.subst) (by
    change ideal U ≤ RingHom.ker ((cls U).comp u.subst)
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (u.equations_subst i))

theorem flip_cl (p : PrimeFiber.Pol m ℂ) : u.flip (cls U p)=cls U (u.subst p) := rfl
theorem invol (x : AlgebraAt U) : u.flip (u.flip x)=x := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change cls U (u.subst (u.subst p))=cls U p
  rw [subst2]

end Signs

end SP03.Odd
