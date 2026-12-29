module
public import FR11.FanRows
public import FR11.FanExact

/-! # Cost of requiring a single rank-one row -/
@[expose] public section
noncomputable section
namespace FR11.Fan
open Module Matrix Polynomial
variable {d m r : ℕ}

/-- At least one of the measured forms has rank one. -/
def oneRank (d m : ℕ) : Prop :=
  ∃ A : Family ℝ d m, (∀ j, (A j).IsHermitian) ∧ Retrieves A ∧ ∃ j, (A j).rank = 1

theorem real_constant (n : ℕ) (x : Vec (n+1)) : (toPoly n x).coeff 0 = x 0 :=
  congrFun ((degreeLTEquiv ℝ (n+1)).apply_symm_apply x) 0

theorem first_row (n : ℕ) :
    realFamily n 0 = vecMulVec (Pi.single 0 (1:ℝ)) (Pi.single 0 1) := by
  ext i j
  change (toPoly n (Pi.single i (1:ℝ)) * toPoly n (Pi.single j (1:ℝ))).coeff 0 = _
  rw [mul_coeff_zero,real_constant,real_constant]
  simp [vecMulVec,Pi.single_apply,eq_comm]

theorem first_rank (n : ℕ) : (realFamily n 0).rank = 1 := by
  rw [first_row]
  let w : Vec (n+1) := Pi.single 0 1
  let A := vecMulVec w w
  apply le_antisymm (rank_vecMulVec_le _ _)
  by_contra! he
  have h : finrank ℝ A.mulVecLin.range = 0 :=
    (Matrix.finrank_range_mulVecLin _).trans (show A.rank = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ he))
  have hw : A.mulVecLin w ∈ A.mulVecLin.range := ⟨w,rfl⟩
  rw [Submodule.finrank_eq_zero.mp h,Submodule.mem_bot] at hw
  have h' := congrFun hw 0
  simp [A,w,vecMulVec,mulVec,dotProduct,Pi.single_apply] at h'

theorem oneRank_upper (n : ℕ) : oneRank (n+1) (2*n+1) :=
  ⟨realFamily n,family_hermitian (K := ℝ) _ _ _,
    family_retrieves (K := ℝ) _ _ _ Function.injective_id Function.injective_id,
    0,first_rank n⟩

theorem oneRank_exact (e : ℕ) (hr : r = 2^(e+1)) :
    IsLeast {m | oneRank (r+2) m} (2*r+3) := by
  refine ⟨by rw [show 2*r+3 = 2*(r+1)+1 by omega]; exact oneRank_upper (r+1),?_⟩
  rintro j ⟨A,hA,h,i,hi⟩
  let J : Fin 1 ↪ Fin j := ⟨fun _ => i,Function.injective_of_subsingleton _⟩
  exact rank_budget_rows hA h le_rfl J (by simp [J,hi]) e hr

#print axioms first_row
#print axioms first_rank
#print axioms oneRank_exact

end FR11.Fan
