module
public import SP03.PlanePole
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Mixed minors for the leading rank-two direction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}


variable {Y G L : ComplexMat m} {d : Idx m → ℂ}

theorem mixed (r : Y.rank ≤ 2) (h : G=Y*Yᵀ) (p : L=Y ∨ L=G)
    (i j k l : Idx m) :
    G i i * G j j * L k l - G i i * L j l * G k j
    - G i j * G j i * L k l + G i j * L j l * G k i
    + L i l * G j i * G k j - L i l * G j j * G k i = 0 := by
  obtain ⟨Q,e⟩ : ∃ Q, L=Y*Q := by
    rcases p with p|p
    · exact ⟨1,by rwa [Matrix.mul_one]⟩
    · exact ⟨_,p.trans h⟩
  have u : (fromCols G L).rank ≤ 2 := by
    rw [h,e,← mul_fromCols]
    exact (rank_mul_le_left _ _).trans r
  let A := (fromCols G L).submatrix ![i,j,k] ![Sum.inl i,Sum.inl j,Sum.inr l]
  have v : A.det=0 := by
    by_contra t
    have w : A.rank≤2 := (rank_submatrix_le _ _ _).trans u
    rw [rank_of_det_ne_zero t,Fintype.card_fin] at w
    exact (by decide : ¬(3≤2)) w
  rw [det_fin_three] at v
  exact v

theorem row_bal (g : Direction d Y) (h : G=Y*Yᵀ) :
    G * std m ℂ=std m ℂ * G := by
  have u : side 0 Yᵀ := by simpa using g.origin.2
  rw [central_side_eq] at u
  have b := (bal_skew _).mp u.2
  simp only [Balance,zero_sub,transpose_neg,transpose_transpose,Matrix.neg_mul,transpose_mul,
    Matrix.mul_neg,neg_inj] at b
  rwa [h]

theorem row_sym (h : G=Y*Yᵀ) (i j : Idx m) : G i j=G j i := by
  rw [h,Matrix.mul_apply,Matrix.mul_apply]
  simp [mul_comm]

theorem row_pair (g : Direction d Y) (h : G=Y*Yᵀ) (i : Idx m) :
    G i i.swap=0 ∧ G i.swap i.swap=G i i := by
  have t (x y) := congrArg (fun A : ComplexMat m => A x y) (row_bal g h)
  have k := t i i
  have w := t i i.swap
  have s := row_sym h i i.swap
  cases i <;> simp [std_blocks,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply] at k w s ⊢ <;>
    constructor
  · linear_combination -1/2*k + 1/2*s
  · exact w.symm
  · linear_combination 1/2*k + 1/2*s
  · exact w.symm

theorem row_zero (a : AlgebraicIndependent ℚ d) (g : Direction d Y)
    (r : Y.rank≤2) (h : G=Y*Yᵀ) (i : Idx m) : G i i=0 := by
  obtain ⟨c,e⟩ := row_pair g h i
  have p := row_sym h i.swap i
  by_contra n
  have u (k : Idx m) (l : Idx m) (v : l=i ∨ l=i.swap) : Y k l=0 := by
    have s : Y i l=0 ∧ Y i.swap l=0 := by
      rcases v with rfl|rfl
      · exact ⟨g.diag _,by simpa using g.mate l.swap⟩
      · exact ⟨g.mate _,g.diag _⟩
    have t := mixed r h (Or.inl rfl) i i.swap k l
    simpa [p,c,e,s.1,s.2,n] using t
  apply n
  have b (j) : Y i j=0 := by
    by_contra t
    exact (reverse_hit a g.right g.left t).elim (fun z => z (u _ _ (.inl rfl)))
      fun z => z (u _ _ (.inr rfl))
  rw [h,Matrix.mul_apply]
  simp [b]

end Pole

end SP03.Series.Gauge.Plane
end

