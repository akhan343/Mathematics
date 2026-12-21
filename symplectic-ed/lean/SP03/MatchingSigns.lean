module
public import SP03.MatchingDense
public import SP03.MatchingAction

/-! A sign on the second symplectic coordinate and a quarter turn.
Both data changes are rational involutions. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

def sign : ComplexMat 2 := diagonal (vec 1 (-1) 1 (-1))
def turn : ComplexMat 2 :=
  fromBlocks !![1,0;0,0] !![0,0;0,1] !![0,0;0,-1] !![1,0;0,0]

theorem sign_rigid : Rigid sign := by
  constructor
  · ext i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [sign,vec]
  · rw [Sp]
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [sign,vec,std_blocks]
  · intro D
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [sign,vec,md]

theorem turn_rigid : Rigid turn := by
  constructor
  · ext i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [turn,Matrix.mul_apply,Fin.sum_univ_two]
  · rw [Sp]
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [turn,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,std_blocks]
  · intro D
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [turn,md]

def negSecond (d : Param) := vec (d (.inl 0)) (-d (.inl 1)) (d (.inr 0)) (-d (.inr 1))
def turnSecond (d : Param) := vec (d (.inl 0)) (d (.inr 1)) (d (.inr 0)) (d (.inl 1))

theorem sign_diag (d : Param) : act sign sign (diagonal d)=diagonal d := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [act,sign,vec,diagonal_mul_diagonal]

theorem neg_diag (d : Param) : act sign 1 (diagonal d)=diagonal (negSecond d) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [act,sign,vec,diagonal_mul_diagonal,negSecond]

theorem turn_diag (d : Param) : act turn turn (diagonal d)=diagonal (turnSecond d) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [act,turn,vec,turnSecond,Matrix.mul_apply,Fin.sum_univ_two]

theorem neg_twice (d : Param) : negSecond (negSecond d)=d := by
  ext i
  rcases i with i|i <;> fin_cases i <;> simp [negSecond,vec]

theorem turn_twice (d : Param) : turnSecond (turnSecond d)=d := by
  ext i
  rcases i with i|i <;> fin_cases i <;> rfl

variable {d : Param} {X : ComplexMat 2}
theorem independent_neg (a : AlgebraicIndependent ℚ d) : AlgebraicIndependent ℚ (negSecond d) := by
  apply dense_data a
  intro D e
  have j := e (.inl 1)
  have k := e (.inr 1)
  simp [negSecond,vec] at j k
  rintro (i|i) <;> fin_cases i
  · exact e (.inl 0)
  · exact j
  · exact e (.inr 0)
  · exact k

theorem independent_turn (a : AlgebraicIndependent ℚ d) : AlgebraicIndependent ℚ (turnSecond d) := by
  apply dense_data a
  intro D e
  rintro (i|i) <;> fin_cases i
  · exact e (.inl 0)
  · exact e (.inr 1)
  · exact e (.inr 0)
  · exact e (.inl 1)

theorem sign_mobile (h : Mobile X) : Mobile (act sign sign X) :=
  preserve_mobile sign_rigid sign_rigid id sign_diag (fun _ e => e) h
theorem neg_mobile (h : Mobile X) : Mobile (act sign 1 X) := by
  apply preserve_mobile sign_rigid (rigid_one _) negSecond neg_diag _ h
  intro w t
  rintro (i|i) <;> fin_cases i <;> simp [negSecond,vec,t]
theorem turn_mobile (h : Mobile X) : Mobile (act turn turn X) := by
  apply preserve_mobile turn_rigid turn_rigid turnSecond turn_diag _ h
  intro w t
  rintro (i|i) <;> fin_cases i <;> simp [turnSecond,vec,t]

end SP03.Matching
