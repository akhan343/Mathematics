module
public import SP03.GaugeFrames

/-! A square operator whose unknowns are the two rectangular frames. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]

abbrev Cell (m r : ℕ) := Idx m × Fin r
abbrev Row (m r : ℕ) := Cell m r ⊕ Cell m r
def twoSided (X : Mat m R) (Y : Sq r R) : Matrix (Cell m r) (Cell m r) R :=
  of fun i j => X i.1 j.1 * Y j.2 i.2

def operator (J U P : Mat m R) (K L S T : Sq r R) :=
  fromBlocks (twoSided 1 K + twoSided J S + twoSided P 1)
    (-twoSided U 1) (-twoSided Uᵀ 1) (twoSided 1 L + twoSided J T)

def H (E : Thin m r) (U : ComplexMat m) (K L S T : Sq r ℂ) :=
  operator (std m ℂ) U (E*Eᵀ) K L S T

def line (A : Tall m r R) : Cell m r → R := fun i => A i.1 i.2
def join (A B : Tall m r R) : Row m r → R := Sum.elim (line A) (line B)
def fstM (v : Row m r → R) : Tall m r R := of fun i j => v (.inl (i,j))
def sndM (v : Row m r → R) : Tall m r R := of fun i j => v (.inr (i,j))
omit [CommRing R] in
theorem split (v : Row m r → R) : join (fstM v) (sndM v) = v := by
  funext i
  cases i <;> rfl
omit [CommRing R] in
theorem join_eq {A B C D : Tall m r R} : join A B=join C D ↔ A=C ∧ B=D := by
  constructor
  · intro e
    exact ⟨congrArg fstM e,congrArg sndM e⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem act (X : Mat m R) (Y : Sq r R) (A : Tall m r R) :
    twoSided X Y *ᵥ line A = line (X*A*Y) := by
  funext i
  rw [Matrix.mul_assoc]
  simp only [twoSided,mulVec,dotProduct,Fintype.sum_prod_type,of_apply,line,
    Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem general_action (E A B : Tall m r R) (J U : Mat m R) (K L S T : Sq r R) :
    operator J U (E*Eᵀ) K L S T *ᵥ join A B =
      join (A*K+J*A*S+E*Eᵀ*A-U*B) (B*L+J*B*T-Uᵀ*A) := by
  rw [operator,fromBlocks_mulVec,show join A B ∘ Sum.inl = line A from rfl,
    show join A B ∘ Sum.inr = line B from rfl]
  simp only [add_mulVec,neg_mulVec,act,Matrix.one_mul,Matrix.mul_one]
  funext i
  cases i <;> simp [join,line,sub_eq_add_neg,add_comm]

theorem action (E A B : Thin m r) (U : ComplexMat m) (K L S T : Sq r ℂ) :
    H E U K L S T *ᵥ join A B =
      join (A*K+std m ℂ*A*S+E*Eᵀ*A-U*B) (B*L+std m ℂ*B*T-Uᵀ*A) :=
  general_action E A B (std m ℂ) U K L S T

theorem regular_ref {E : Thin m r} (e : Eᵀ*E=1) :
    IsUnit (H E (E*Eᵀ) 1 1 0 0).det := by
  rw [← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  intro x y b
  rw [← split x,← split y,action,action,join_eq] at b
  simp only [Matrix.mul_one,Matrix.mul_zero,add_zero,transpose_mul,transpose_transpose] at b
  have l (A : Thin m r) : E*Eᵀ*(E*Eᵀ*A) = E*Eᵀ*A := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc E,e,Matrix.mul_one]
  have w := congrArg (fun B => E*Eᵀ*B) b.2
  simp only [Matrix.mul_sub,l] at w
  have t : fstM x=fstM y := by
    have u := b.1
    generalize fstM x = a, fstM y = d, E*Eᵀ = P at u w ⊢
    exact sub_eq_zero.mp (by rw [show a-d=(a+P*a-P*sndM x-(d+P*d-P*sndM y))+
      ((P*sndM x-P*a)-(P*sndM y-P*d)) by abel,u,w,sub_self,sub_self,add_zero])
  have q := b.2
  rw [t] at q
  rw [← split x,← split y,join_eq]
  exact ⟨t,sub_left_inj.mp q⟩

theorem scale (J U P : Mat m R) (K L S T : Sq r R) (a : R) :
    operator J (a • U) (a • P) (a • K) (a • L) (a • S) (a • T) =
    a • operator J U P K L S T := by
  ext i j
  cases i <;> cases j <;>
    simp [operator,twoSided,mul_add,mul_comm,mul_left_comm,mul_assoc]

theorem map_operator {R' : Type} [CommRing R'] (f : R →+* R') (J U P : Mat m R)
    (K L S T : Sq r R) :
    (operator J U P K L S T).map f =
    operator (J.map f) (U.map f) (P.map f) (K.map f) (L.map f) (S.map f) (T.map f) := by
  ext i j
  cases i <;> cases j <;> simp [operator,twoSided,Matrix.one_apply,apply_ite f]

variable {E A B : Thin m r} {U : ComplexMat m} {K L S T : Sq r ℂ}

def solve (E : Thin m r) (U : ComplexMat m) (K L S T : Sq r ℂ) : Row m r → ℂ :=
  (H E U K L S T)⁻¹ *ᵥ join E 0

theorem solve_iff (h : IsUnit (H E U K L S T).det) :
    join A B = solve E U K L S T ↔
    A*K+std m ℂ*A*S+E*Eᵀ*A-U*B=E ∧ B*L+std m ℂ*B*T-Uᵀ*A=0 := by
  rw [← (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr h)).eq_iff,
    solve,mulVec_mulVec,mul_nonsing_inv _ h,one_mulVec,action,join_eq]

end SP03.Series.Gauge
end
