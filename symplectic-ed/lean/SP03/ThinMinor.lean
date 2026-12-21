module
public import SP03.OrbitMinor

/-! A separating determinant for three oriented single-entry blocks. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Thin
open Matrix Pencil
variable {m : ℕ} {d : Idx m → ℂ} {Y : ComplexMat m}
variable {i j k l : Fin m}


abbrev Vec (R : Type) := R × R × R
variable {R : Type} [CommRing R]
def pm (b : Bool) : R := if b then 1 else -1
def col (a b c e : R) (t : Bool) : Vec R :=
  let z := b*c-a*e
  let x := a*b-c*e
  let y := c^2-a^2
  (pm t*z^2,pm t*(x^2-y^2),x*y)

def vol (A B C : Vec R) :=
  A.1*(B.2.1*C.2.2-C.2.1*B.2.2) -
  A.2.1*(B.1*C.2.2-C.1*B.2.2) +
  A.2.2*(B.1*C.2.1-C.1*B.2.1)

def coeff (D : Idx m → R) (i j : Fin m) (u v : Bool) :=
  col (D (signIndex i u)) (D (signIndex i u).swap)
    (D (signIndex j v)) (D (signIndex j v).swap) u

theorem hh (i : Fin m) (v : Bool) :
    halfIdx (signIndex i v)=i ∧ halfIdx (signIndex i v).swap=i := by cases v <;> exact ⟨rfl,rfl⟩

structure Distinct (i j k l : Fin m) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

theorem separating (a : AlgebraicIndependent ℚ d) (g : Distinct i j k l)
    (u v w x y z : Bool) :
    vol (coeff d i j u v) (coeff d i k w x) (coeff d i l y z) ≠ 0 := by
  intro e
  let M := MvPolynomial (Idx m) ℚ
  let V := fun t => (MvPolynomial.X t : M)
  let P := vol (coeff V i j u v) (coeff V i k w x) (coeff V i l y z)
  have q : P=0 := a (by
    simp only [P,V,vol,coeff,col,pm,map_sub,map_add,map_mul,map_pow,apply_ite (MvPolynomial.aeval d),
      map_one,map_neg,MvPolynomial.aeval_X,map_zero]
    exact e)
  let f (t : Idx m) : ℚ := if halfIdx t=i then 1 else
    if halfIdx t=j then 0 else if halfIdx t=k then
      (if t=signIndex k x then 0 else 1) else (if t=signIndex l z then 1 else 0)
  have mapc (b : Fin m) (s t : Bool) :
      (MvPolynomial.eval f (coeff V i b s t).1,MvPolynomial.eval f (coeff V i b s t).2.1,
        MvPolynomial.eval f (coeff V i b s t).2.2) = coeff f i b s t := by
    simp [V,coeff,col,pm,apply_ite (MvPolynomial.eval f)]
  have h : vol (coeff f i j u v) (coeff f i k w x) (coeff f i l y z)=0 := by
    rw [← mapc,← mapc,← mapc]
    simpa only [P,vol,map_sub,map_mul,map_add,map_zero] using congrArg (MvPolynomial.eval f) q
  have vi (s : Bool) : f (signIndex i s)=1 ∧ f (signIndex i s).swap=1 := by
    simp [f,(hh _ _).1,(hh _ _).2]
  have qj : f (signIndex j v)=0 ∧ f (signIndex j v).swap=0 := by
    simp [f,(hh _ _).1,(hh _ _).2,g.ij.symm]
  have qk : f (signIndex k x)=0 ∧ f (signIndex k x).swap=1 := by
    simp [f,(hh _ _).1,(hh _ _).2,g.ik.symm,g.jk.symm,(other_ne _).symm]
  have ql : f (signIndex l z)=1 ∧ f (signIndex l z).swap=0 := by
    simp [f,(hh _ _).1,(hh _ _).2,g.il.symm,g.jl.symm,g.kl.symm,(other_ne _).symm]
  simp only [coeff,(vi _).1,(vi _).2,qj.1,qj.2,qk.1,qk.2,ql.1,ql.2] at h
  cases u <;> cases w <;> cases y <;> norm_num [vol,col,pm] at h

end SP03.Series.Gauge.Plane.Pole.Thin
