module
public import SP03.SmallCensus

/-! A decomposable skew matrix anticommuting with J cannot detect
a derivation of its isotropic factor. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix
variable {m : ℕ}

abbrev Col (m : ℕ) := Matrix (Idx m) (Fin 1) ℂ
abbrev Scalar := Matrix (Fin 1) (Fin 1) ℂ

theorem singleton (A : Col m) (B : Scalar) : A*B=B 0 0 • A := by
  ext i j
  have : j=0 := Subsingleton.elim _ _
  rw [this,Matrix.mul_apply,Fintype.sum_unique,Matrix.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem diagOne (B : Scalar) (b : B 0 0=0) : B=0 := by
  ext i j
  rw [Subsingleton.elim i 0,Subsingleton.elim j 0]; exact b

theorem rect_leibniz {ι κ ν : Type} [Fintype κ] (d : Derivation ℚ ℂ ℂ)
    (X : Matrix ι κ ℂ) (Y : Matrix κ ν ℂ) :
    (X*Y).map d = X.map d * Y + X * Y.map d := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,Derivation.leibniz,
    Matrix.add_apply,smul_eq_mul,Finset.sum_add_distrib]
  simp only [add_comm,_root_.mul_comm]

theorem differentiated_eigen {A : Col m} (a : A≠0) (d : Derivation ℚ ℂ ℂ)
    {z : ℂ} (j : std m ℂ * A = z • A) : std m ℂ * A.map d = z • A.map d := by
  have sq : z*z= -1 := by
    have k := congrArg (fun C : Col m => std m ℂ * C) j
    rw [← Matrix.mul_assoc,std_square,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_smul,j,smul_smul,
      ← neg_one_smul ℂ A] at k
    exact (smul_left_injective ℂ a k).symm
  have h : z≠0 := left_ne_zero_of_mul (sq.trans_ne (neg_ne_zero.mpr one_ne_zero))
  have n : d z=0 := by
    have k := congrArg d sq
    rw [Derivation.leibniz,map_neg,show d 1=0 by simp,neg_zero,smul_eq_mul] at k
    exact (mul_eq_zero.mp (add_self_eq_zero.mp k)).resolve_left h
  have k := congrArg (fun B : Col m => B.map d) j
  rw [rect_leibniz,show (std m ℂ).map d=0 from md_std d,Matrix.zero_mul,zero_add] at k
  rw [k]
  ext i j
  simp [Derivation.leibniz,n]

theorem null_derivative {A : Col m} (t : Aᵀ*A=0) (d : Derivation ℚ ℂ ℂ) :
    Aᵀ*A.map d = 0 := by
  have k := congrArg (fun P : Scalar => P.map d) t
  have y : (Aᵀ).map d * A = Aᵀ * A.map d := by
    have r : (Aᵀ*A.map d)ᵀ=Aᵀ*A.map d := by
      ext i j; rw [Subsingleton.elim i j]; rfl
    rw [transpose_mul,transpose_transpose] at r
    exact r
  rw [rect_leibniz,y,show (0:Scalar).map d=0 by ext i j; simp] at k
  exact diagOne _ (add_self_eq_zero.mp (congrArg (fun B => B 0 0) k))

theorem wedge_velocity {A B : Col m} (a : A≠0) (t : Aᵀ*A=0)
    (k : (A*Bᵀ-B*Aᵀ)*std m ℂ= -(std m ℂ*(A*Bᵀ-B*Aᵀ))) (d : Derivation ℚ ℂ ℂ) :
    Bᵀ*A.map d=0 := by
  let H := A.map d
  let N := A*Bᵀ-B*Aᵀ
  let x := (Bᵀ*H) 0 0
  have v : N*H=x • A := by
    rw [show N=_ from rfl,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      show Aᵀ*H=0 from null_derivative t d,Matrix.mul_zero,sub_zero,singleton]
  apply diagOne
  by_contra bad
  have n : x≠0 := bad
  have s : (std m ℂ*N)ᵀ= -(std m ℂ*N) := by
    have r : Nᵀ= -N := by
      rw [show N=_ from rfl,transpose_sub,transpose_mul,transpose_mul,transpose_transpose,
        transpose_transpose,neg_sub]
    rw [transpose_mul,std_transpose,r,Matrix.neg_mul,Matrix.mul_neg,neg_neg]; exact k
  have e : Aᵀ*(std m ℂ*H)=0 := by
    have g : Hᵀ*(std m ℂ*N)*H=0 := by
      have y : (Hᵀ*(std m ℂ*N)*H)ᵀ= -(Hᵀ*(std m ℂ*N)*H) := by
        rw [transpose_mul,transpose_mul,transpose_transpose,s,Matrix.neg_mul,Matrix.mul_neg,← Matrix.mul_assoc]
      apply diagOne
      exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (congrArg (fun B => B 0 0) y))
    rw [Matrix.mul_assoc,Matrix.mul_assoc,v,Matrix.mul_smul,Matrix.mul_smul] at g
    have w := congrArg Matrix.transpose ((smul_eq_zero.mp g).resolve_left n)
    rw [transpose_mul,transpose_mul,std_transpose,transpose_transpose,transpose_zero,
      Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,neg_eq_zero] at w
    exact w
  have j : std m ℂ * (N*H)= -(N*(std m ℂ*H)) := by
    rw [← Matrix.mul_assoc N,show N*std m ℂ= _ from k,Matrix.neg_mul,neg_neg,Matrix.mul_assoc]
  let z := -(Bᵀ*(std m ℂ*H)) 0 0
  have q : std m ℂ * A = (x⁻¹*z) • A := by
    have y := j
    rw [v,Matrix.mul_smul,show N=_ from rfl,Matrix.sub_mul,Matrix.mul_assoc,
      Matrix.mul_assoc B,e,Matrix.mul_zero,sub_zero,singleton,← neg_smul] at y
    rw [← inv_smul_smul₀ n (std m ℂ*A),y,smul_smul]
  have l : std m ℂ*H=(x⁻¹*z) • H := differentiated_eigen a d q
  have w : std m ℂ*(N*H)=N*(std m ℂ*H) := by
    rw [v,Matrix.mul_smul,q,l,Matrix.mul_smul,v,smul_comm]
  rw [← w] at j
  have p : std m ℂ*(N*H)=0 := by
    ext i l; exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (congrArg (fun B => B i l) j))
  have u := congrArg (fun C : Col m => std m ℂ * C) p
  rw [← Matrix.mul_assoc,std_square,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_zero,neg_eq_zero,v] at u
  exact a ((smul_eq_zero.mp u).resolve_left n)

end SP03.Series.Small
end
