module
public import SP03.SteinRows

/-! Directional derivatives of the polynomial numerator and denominator. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

open MvPolynomial
variable {ι : Type} (δ : Derivation ℚ ℂ ℂ)
theorem poly_slope (x : ι → ℂ) (p : MvPolynomial ι ℚ) :
    HasDerivAt (fun t : ℂ => aeval (x+t • (δ ∘ x)) p) (δ (aeval x p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C,δ.map_algebraMap]
    exact hasDerivAt_const _ _
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a =>
    have g := a.fun_mul ((hasDerivAt_id' (0:ℂ)).mul_const (δ (x i)) |>.const_add (x i))
    simp only [map_mul,aeval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      Derivation.leibniz] at *
    simpa only [zero_smul,add_zero,zero_mul,one_mul,add_comm,mul_comm] using g

theorem den_slope (Y : Sq m) :
    HasDerivAt (fun t : ℂ => den (Y+t • Y.map δ)) (δ (den Y)) 0 := by
  let A : Block m (MvPolynomial (Cell m) ℚ) := of fun i j => X (i,j)
  have k (w : Cell m → ℂ) : aeval w (den A)=den (unvec w) := by
    let f := (aeval (R:=ℚ) w).toRingHom
    have e : A.map f=unvec w := Matrix.ext fun i j => aeval_X w (i,j)
    exact (map_den f A).trans (congrArg den e)
  have t := poly_slope δ (vec Y) (den A)
  simp_rw [k] at t
  exact t

def slices {R : Type} (x : Triple m → R) (f : Cell m → Triple m) : Block m R := of fun i j => x (f (i,j))

theorem num_slope (b c Y : Sq m) (i j : Fin m) :
    HasDerivAt (fun t : ℂ => num (b+t • b.map δ) (c+t • c.map δ) (Y+t • Y.map δ) i j)
      (δ (num b c Y i j)) 0 := by
  let a : Cell m → Triple m := Sum.inl
  let s : Cell m → Triple m := Sum.inr ∘ Sum.inl
  let r : Cell m → Triple m := Sum.inr ∘ Sum.inr
  let M := num (slices (X (R:=ℚ)) a) (slices X s) (slices X r)
  have k (w : Triple m → ℂ) :
      aeval w (M i j)=num (slices w a) (slices w s) (slices w r) i j := by
    let f := (aeval (R:=ℚ) w).toRingHom
    have e (l : Cell m → Triple m) : (slices X l).map f=slices w l :=
      Matrix.ext fun i j => aeval_X w (l (i,j))
    have g : M.map f=num (slices w a) (slices w s) (slices w r) := by
      rw [show M=num (slices X a) (slices X s) (slices X r) from rfl,map_num,e,e,e]
    exact congrArg (fun A => A i j) g
  have t := poly_slope δ (entries b c Y) (M i j)
  simp_rw [k] at t
  exact t

end SP03.Stein
