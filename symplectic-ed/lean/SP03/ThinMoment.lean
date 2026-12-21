module
public import SP03.ThinReverse

/-! Each remaining block contributes a multiple of one of the three columns. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Thin
open Matrix Pencil
variable {m : ℕ} {d : Idx m → ℂ} {Y : ComplexMat m}
variable {i j k l : Fin m}


def singleBlock (Y : ComplexMat m) (i j : Fin m) :=
  ∃ u v, lone Y (signIndex i u) (signIndex j v)

theorem moment_eq (a : AlgebraicIndependent ℚ d) (g : Direction d Y) (n : i≠j)
    {u v : Bool} (h : lone Y (signIndex i u) (signIndex j v)) :
    moment Y i j=(scale d Y (signIndex i u) (signIndex j v))^2 • coeff d i j u v := by
  have w : signIndex i u ≠ signIndex j v :=
    fun e => n ((hh i u).1.symm.trans ((congrArg halfIdx e).trans (hh j v).1))
  have p := scaled (Y:=Y) a w
  obtain ⟨b,c,e,f⟩ := opposite a g w h
  obtain ⟨q,s,t⟩ := h
  cases u <;> cases v <;>
    simp only [signIndex,ite_true,ite_false,Bool.false_eq_true,Sum.swap_inl,Sum.swap_inr,sign,
      Sum.elim_inl,Sum.elim_inr,moment,gap,area,coeff,col,pm,transpose_apply] at p b c e f q s t ⊢ <;>
    simp only [p,b,c,e,f,q,s,t,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq] <;>
    constructor <;> try constructor
  all_goals ring

theorem moment_zero (a : AlgebraicIndependent ℚ d) (n : i≠j)
    {u v : Bool} (h : lone Y (signIndex i u) (signIndex j v))
    (z : (scale d Y (signIndex i u) (signIndex j v))^2=0) : ¬Edge Y i j := by
  have w : signIndex i u ≠ signIndex j v :=
    fun e => n ((hh i u).1.symm.trans ((congrArg halfIdx e).trans (hh j v).1))
  have p := scaled (Y:=Y) a w
  rw [sq_eq_zero_iff.mp z,mul_zero] at p
  obtain ⟨q,s,t⟩ := h
  rintro ⟨b,l,rfl,x⟩
  cases u <;> cases v <;> cases b <;> cases l <;>
    simp [signIndex,halfIdx] at p q s t x <;> contradiction

theorem solve {A B C : Vec ℂ} {x y z : ℂ} (v : vol A B C≠0) (e : x • A + y • B + z • C=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  have h : x*A.1 + y*B.1 + z*C.1=0 := congrArg Prod.fst e
  have k : x*A.2.1 + y*B.2.1 + z*C.2.1=0 := congrArg (fun p => p.2.1) e
  have l : x*A.2.2 + y*B.2.2 + z*C.2.2=0 := congrArg (fun p => p.2.2) e
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ v <;> rw [mul_zero] <;> unfold vol
  · linear_combination (B.2.1*C.2.2-C.2.1*B.2.2)*h -
      (B.1*C.2.2-C.1*B.2.2)*k + (B.1*C.2.1-C.1*B.2.1)*l
  · linear_combination (C.2.1*A.2.2-A.2.1*C.2.2)*h -
      (C.1*A.2.2-A.1*C.2.2)*k + (C.1*A.2.1-A.1*C.2.1)*l
  · linear_combination (A.2.1*B.2.2-B.2.1*A.2.2)*h -
      (A.1*B.2.2-B.1*A.2.2)*k + (A.1*B.2.1-B.1*A.2.1)*l

end SP03.Series.Gauge.Plane.Pole.Thin
