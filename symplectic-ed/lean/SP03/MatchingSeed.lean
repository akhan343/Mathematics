module
public import SP03.MatchingTransfer

/-! A symmetric coupled pair, parametrized by three entries and one free datum. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

def vec (a b c d : ℂ) : Idx 2 → ℂ := Sum.elim ![a,b] ![c,d]
def disc (p q s : ℂ) := p*q-s^2
def seed (p q s : ℂ) : ComplexMat 2 := fromBlocks !![p,s;s,q] 0 0
  !![q/disc p q s,-s/disc p q s;-s/disc p q s,p/disc p q s]
def headData (p q s b : ℂ) :=
  (disc p q s + (disc p q s)⁻¹ + p^2 + q^2 + 2*s^2 - b*q)/p
def seedData (p q s b : ℂ) :=
  let t := disc p q s
  let a := headData p q s b
  let v := (t+t⁻¹)*(p+q)
  vec a b (v-t*b) (v-t*a)

variable {p q s : ℂ}

set_option maxHeartbeats 4000000 in
theorem seed_critical (u : p≠0) (t : disc p q s≠0) (b : ℂ) :
    critical (diagonal (seedData p q s b)) (seed p q s) := by
  rw [polynomial_system, Sp, skew]
  constructor <;> ext i j <;>
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [residual,Matrix.mul_apply,std_blocks,seedData,seed,vec,headData,Fin.sum_univ_two,
      Matrix.one_apply] <;> field_simp <;> unfold disc <;> ring

def move (p q s : ℂ) := vec q (-p) (p*disc p q s) (-q*disc p q s)
theorem seed_mobile (u : p≠0) (v : q≠0) (t : disc p q s≠0) : Mobile (seed p q s) := by
  refine ⟨move p q s,?_,?_,?_⟩
  · rintro (i|i) <;> fin_cases i <;> simp [move,vec,u,v,t]
  · rw [skew]
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,std_blocks,move,seed,vec,Fin.sum_univ_two,Matrix.one_apply] <;>
      field_simp
  · intro D e
    have a : D p=0 := congrArg (fun M : ComplexMat 2 => M (.inl 0) (.inl 0)) e
    have b : D q=0 := congrArg (fun M : ComplexMat 2 => M (.inl 1) (.inl 1)) e
    have c : D s=0 := congrArg (fun M : ComplexMat 2 => M (.inl 0) (.inl 1)) e
    rintro (i|i) <;> fin_cases i <;>
      simp [move,vec,disc,Derivation.leibniz,pow_two,a,b,c]

theorem seed_independent {b : ℂ} (a : AlgebraicIndependent ℚ (vec p q s b))
    (g : Good (seedData p q s b) (seed p q s)) :
    AlgebraicIndependent ℚ (seedData p q s b) := by
  apply dense_data a
  intro D e
  have h : md D (diagonal (seedData p q s b))=0 := by
    rw [md_diag]
    ext i j
    simp [Matrix.diagonal_apply,e]
  have x := fixed g.1 g.2 (D:=D) (by simp [h,skew])
  have u : D p=0 := congrArg (fun M : ComplexMat 2 => M (.inl 0) (.inl 0)) x
  have v : D q=0 := congrArg (fun M : ComplexMat 2 => M (.inl 1) (.inl 1)) x
  have w : D s=0 := congrArg (fun M : ComplexMat 2 => M (.inl 0) (.inl 1)) x
  have z : D b=0 := e (.inl 1)
  rintro (i|i) <;> fin_cases i <;> simp [vec,u,v,w,z]

end SP03.Matching
