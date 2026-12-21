module
public import SP03.ResidualRoot

/-! The differential used to separate lifts of a marked point. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {U Z E G P D : ComplexMat m}

theorem commute_simple (s : G.charpoly.Separable) (p : P*G = G*P) (q : D*G = G*D) :
    P*D = D*P := by
  obtain ⟨R,d,u,h,b⟩ := spectral_basis s
  obtain ⟨f,x⟩ := moves u h b p
  obtain ⟨g,y⟩ := moves u h b q
  apply ((Matrix.isUnit_iff_isUnit_det _).mpr u).mul_right_cancel
  rw [Matrix.mul_assoc,Matrix.mul_assoc,y,x,← Matrix.mul_assoc,← Matrix.mul_assoc,x,y,
    Matrix.mul_assoc,Matrix.mul_assoc,diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp [mul_comm]

theorem bilateral (a : SimpleGram U) (c : central U Z) (h : Z.rank = 1)
    (l : (U-Z)ᵀ * E = Eᵀ * Z) (r : (U-Z) * Eᵀ = E * Zᵀ) : E = 0 := by
  let P := U⁻¹ * Z
  have e : U*P = Z := mul_nonsing_inv_cancel_left _ _ a.1
  obtain ⟨sy,pp,pg,_⟩ := (central_projector (P:=P) a.1).mp (by rw [e]; exact ⟨c,h⟩)
  rw [transpose_sub,Matrix.sub_mul,sub_eq_iff_eq_add] at l
  rw [Matrix.sub_mul,sub_eq_iff_eq_add] at r
  have sl : Eᵀ * U = Uᵀ * E := by
    have t := congrArg Matrix.transpose l
    simp only [transpose_mul,transpose_add,transpose_transpose] at t
    exact t.trans ((add_comm ..).trans l.symm)
  have sr : E * Uᵀ = U * Eᵀ := by
    have t := congrArg Matrix.transpose r
    simp only [transpose_mul,transpose_add,transpose_transpose] at t
    exact t.trans ((add_comm ..).trans r.symm)
  have cg : Uᵀ * E * (Uᵀ * U) = Uᵀ * U * (Uᵀ * E) := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc Uᵀ E,sr,← Matrix.mul_assoc,
      Matrix.mul_assoc (Uᵀ*U),sl]
  have cp := commute_simple a.2 pg cg
  have t : Uᵀ * E = P*(Uᵀ*E) + P*(Uᵀ*E) := by
    rw [← e,← Matrix.mul_assoc Eᵀ,sl,← cp,transpose_mul,sy,Matrix.mul_assoc P] at l
    exact l
  have j := congrArg (P*·) t
  rw [Matrix.mul_add,← Matrix.mul_assoc P P,pp] at j
  have y : P*(Uᵀ*E) = 0 := add_left_cancel (a:=P*(Uᵀ*E)) (by rw [add_zero]; exact j.symm)
  apply (transpose_unit a.1).mul_left_cancel
  rw [t,y,add_zero,Matrix.mul_zero]

theorem marked_tangent (a : SimpleGram U) (c : central U Z) (h : Z.rank = 1)
    (l : (U-Z)ᵀ * E = Eᵀ * Z) (r : skew (((U-Z)*Eᵀ-E*Zᵀ) * std m ℂ)) : E = 0 := by
  obtain ⟨g,f⟩ := (central_small h).mp c
  let T := (U-Z)*Eᵀ-E*Zᵀ
  have u : Tᵀ = E * (U-Z)ᵀ - Z * Eᵀ := by simp [T]
  have k : (U-Z)ᵀ * Tᵀ = 0 := by
    have t : Z * (U-Z)ᵀ = 0 := by simpa using congrArg Matrix.transpose f
    rw [u,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,l,g,Matrix.mul_assoc,t,mul_zero,zero_mul,
      sub_self]
  have v : Uᵀ * Tᵀ = Zᵀ * Tᵀ := by rwa [transpose_sub,Matrix.sub_mul,sub_eq_zero] at k
  have b : T.rank ≤ 1 := by
    rw [← rank_transpose,← rank_mul_eq_right_of_isUnit_det Uᵀ Tᵀ (by rw [det_transpose]; exact a.1),v]
    exact (rank_mul_le_left _ _).trans (by rw [rank_transpose,h])
  have z := skew_small r ((rank_mul_le_left _ _).trans b)
  have w := congrArg (fun M => M * std m ℂ) z
  rw [Matrix.mul_assoc,std_square,mul_neg,Matrix.mul_one,Matrix.zero_mul,neg_eq_zero,sub_eq_zero] at w
  exact bilateral a c h l w

end SP03.Series
end
