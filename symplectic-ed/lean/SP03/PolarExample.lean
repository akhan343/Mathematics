module
public import SP03.PolarLength

/-! An explicit rank-four cone direction which cannot occur on an escaping branch. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Polar
open Matrix Gauge.Plane.Pole

namespace Example
open Complex
abbrev Four := Matrix (Fin 4) (Fin 4) ℂ
def C (z : ℂ) : Four :=
  !![0,0,1,z; 0,0,z,-1; 1,z,0,0; z,-1,0,0]
def Z := C I
def H := (1/4:ℂ) • C (-I)
def W : ComplexMat 4 := fromBlocks Z 0 0 ((2:ℂ) • Z)
def P : ComplexMat 4 := fromBlocks H 0 0 ((1/2:ℂ) • H)

theorem zero : Z*Z=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Z,C,Matrix.mul_apply,Fin.sum_univ_four,Complex.I_mul_I]

theorem complementary : Z*H+H*Z=1 := by
  rw [H,Matrix.mul_smul,Matrix.smul_mul,← smul_add]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Z,C,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_four,Complex.I_mul_I]

theorem regular : Z*H*Z=Z := by
  have v := congrArg (fun M => M*Z) complementary
  simpa only [Matrix.add_mul,Matrix.mul_assoc H,zero,Matrix.mul_zero,add_zero,
    Matrix.one_mul] using v

theorem flip : Wᵀ=W := by
  have t : Zᵀ=Z := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp [W,fromBlocks_transpose,t]

theorem disjoint : W*Wᵀ=0 ∧ Wᵀ*std 4 ℂ*W=0 := by
  rw [flip]
  simp [W,std_blocks,fromBlocks_multiply,zero,fromBlocks_zero]

theorem split : P*W+W*P=1 := by
  simp only [P,W,fromBlocks_multiply,fromBlocks_add,Matrix.mul_smul,Matrix.smul_mul,
    smul_smul,Matrix.zero_mul,Matrix.mul_zero,smul_zero,add_zero,zero_add]
  norm_num [add_comm (H*Z),complementary,fromBlocks_one]

theorem inner : W*P*W=W := by
  have s := congrArg (fun M => W*M) split
  have z : W*W=0 := by simpa only [flip] using disjoint.1
  simpa only [Matrix.mul_add,← Matrix.mul_assoc,z,Matrix.zero_mul,add_zero,
    Matrix.mul_one] using s

theorem full : Full W := ⟨P,P,by rw [flip,add_comm,split]⟩

theorem blocked : Rigid W := by
  apply scalar_test (P:=P) (Q:=P) full inner (by rw [flip,split]) (d:=(-5/2:ℂ)) (by norm_num)
  simp only [mixed,std_blocks,W,P,fromBlocks_multiply,fromBlocks_add,fromBlocks_smul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_one,
    Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,smul_zero,add_zero,zero_add,
    Matrix.add_mul,regular,smul_smul]
  congr 1 <;> module


def ns : Idx 4 → ℕ := Sum.elim ![1,3,5,7] ![15,14,13,12]
def d (i : Idx 4) : ℂ := ns i
def D := diagonal d

theorem simple : SimpleGram D := by
  have x : ∀ i, ns i ≠ 0 := by decide +kernel
  have y : ∀ i j, ns i * ns i=ns j * ns j → i=j := by decide +kernel
  constructor
  · rw [D,isUnit_iff_ne_zero,det_diagonal,Finset.prod_ne_zero_iff]
    intro i _
    unfold d
    exact_mod_cast x i
  · rw [D,diagonal_transpose,diagonal_mul_diagonal,charpoly_diagonal,
      Polynomial.separable_prod_X_sub_C_iff]
    intro i j h
    apply y
    change (ns i:ℂ)*ns i=(ns j:ℂ)*ns j at h
    exact_mod_cast h

theorem origin : central 0 W := by
  have z : Wᵀ*W=0 := by simpa only [flip] using disjoint.1
  have h : side 0 W := by
    rw [central_side_eq]
    refine ⟨disjoint.2,?_⟩
    simp [skew,residual,z]
  exact ⟨h,by rw [transpose_zero,flip]; exact h⟩

theorem orth : Orth D W := by
  let A := diagonal (fun i => d (.inl i))
  let B := diagonal (fun i => d (.inr i))
  have e : D=fromBlocks A 0 0 B := by
    ext i j; rcases i with i|i <;> rcases j with j|j <;> simp [D,A,B,diagonal_apply]
  have p : A+(2:ℂ) • B=(31:ℂ) • (1 : Four) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A,B,diagonal_apply,d,ns,Matrix.one_apply]
  have r : A*Z-Z*A= -(B*((2:ℂ) • Z)-((2:ℂ) • Z)*B) := by
    have u : (A+(2:ℂ) • B)*Z=Z*(A+(2:ℂ) • B) := by rw [p];simp
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul] at u
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rw [eq_neg_iff_add_eq_zero,sub_add_sub_comm,u,sub_self]
  have t : Dᵀ=D := diagonal_transpose _
  rw [Orth,Balance,transpose_sub,transpose_mul,transpose_mul,transpose_transpose,
    transpose_transpose,t,flip,e,W,std_blocks]
  simp only [sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,fromBlocks_multiply,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,
    Matrix.mul_zero,neg_zero,zero_add,add_zero]
  simp only [sub_eq_add_neg,neg_add,neg_neg] at r
  simp only [r,neg_add,neg_neg,add_comm]

theorem nonzero : W≠0 := by
  intro e
  have z := congrArg (fun X : ComplexMat 4 => X (.inl 0) (.inl 2)) e
  exact one_ne_zero (α:=ℂ) z


theorem four : W.rank=4 := by
  have e := Matrix.rank_add_le (P*W) (W*P)
  rw [split,rank_one] at e
  have g := e.trans (Nat.add_le_add (rank_mul_le_right P W) (rank_mul_le_left W P))
  have u := rank_bound origin
  change 8 ≤ W.rank + W.rank at g
  omega

theorem passes : ¬ ClearAt {e : Entry 4 | e.1=e.2} D := by
  intro t
  apply nonzero
  apply t W origin orth
  · rw [show Dᵀ=D from diagonal_transpose _,flip]
    exact orth
  intro i j h
  change i=j at h
  subst j
  rcases i with i | i <;> fin_cases i <;> simp [W,Z,C]

theorem no_pole {X U : Mat 4 F} {q : ℚ} (b : over D U)
    (c : Family U X) (l : low q X) (n : q<0) : part q X≠W := by
  intro w
  exact nonzero (excluded simple b.2 c l w n full disjoint.1 blocked)

end Example

end SP03.Series.Polar
end
