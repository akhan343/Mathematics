module
public import SP03.Sharp

/-! A partial symplectic isometry on the nonzero planes. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {R V Z B C H T P : ComplexMat m} {d : Fin m → ℂ}

theorem Frame.self_code (s : Frame V R d) {w : Fin m → ℂ}
    (e : C*R = R*paired w) : sharp C = C := by
  have t := congrArg sharp e
  have r := ((Matrix.isUnit_iff_isUnit_det _).mpr s.unit)
  have u := sharp_sp.mp s.sp
  have k : sharp (paired w) = paired w := sharp_self.mp (by
    rw [SelfAdj,show (paired w)ᵀ = paired w by simp [Pencil.paired_diag]]
    exact (Pencil.jd_commute w).symm)
  rw [sharp_mul,sharp_mul,k] at t
  apply r.mul_right_cancel
  rw [e]
  have f := congrArg (fun M => R*M*R) t
  simpa only [← Matrix.mul_assoc,mul_eq_one_comm.mp u,one_mul,
    Matrix.mul_assoc (R*paired w),u,mul_one] using f

theorem Frame.partial_inverse (s : Frame V R d) (b : IsRoot V B) :
    ∃ C, sharp C = C ∧ B*C=C*B ∧ B*C*B=B ∧ C*B*C=C := by
  obtain ⟨v,h,_⟩ := s.codes b
  let w (i) := (v i)⁻¹
  let C := R*paired w*R⁻¹
  have e : C*R = R*paired w := nonsing_inv_mul_cancel_right _ _ s.unit
  have r := (Matrix.isUnit_iff_isUnit_det _).mpr s.unit
  have prod {A D : ComplexMat m} {x y : Fin m → ℂ}
      (p : A*R = R*paired x) (q : D*R = R*paired y) :
      A*D*R = R * paired (fun i => x i * y i) := by
    rw [Matrix.mul_assoc,q,← Matrix.mul_assoc,p,Matrix.mul_assoc,pair_mul]
  refine ⟨C,s.self_code e,r.mul_right_cancel ?_,r.mul_right_cancel ?_,r.mul_right_cancel ?_⟩
  · rw [prod h e,prod e h]
    simp [mul_comm]
  · rw [prod (prod h e) h,h]
    simp [w]
  · rw [prod (prod e h) e,e]
    congr 2
    funext i
    by_cases h : v i = 0 <;> simp [h,w]

structure Partial (V H B T P : ComplexMat m) : Prop where
  selfP : sharp P = P
  idem : P * P = P
  pb : P * B = 0
  hp : H * P = H
  tp : T * P = 0
  tt : sharp T * T = 1-P
  th : sharp T * H = 0
  tv : sharp T * V = B
  tb : T * B = V - V * P

theorem build_partial (s : Frame V R d) (b : IsRoot V B) (h : sharp V * H = 0)
    (k : H * sharp V = 0) : ∃ T P, Partial V H B T P := by
  obtain ⟨C,sc,e,l,t⟩ := s.partial_inverse b
  have sb := sharp_self.mp b.1
  have g : sharp V * V = B * B := by
    rw [b.2,op,sharp,gram,neg_mul]
    simp only [Matrix.mul_assoc]
  have hb : H*B = 0 := by
    have y : B*B*C=B := by rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,l]
    calc
      _ = H*(B*B*C) := by rw [y]
      _ = 0 := by rw [← g,← Matrix.mul_assoc,← Matrix.mul_assoc,k,zero_mul,zero_mul]
  refine ⟨V*C,1-B*C,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [sharp_sub,sharp_one,sharp_mul,sb,sc,e]
  · have j : B*C*(B*C) = B*C := by rw [← Matrix.mul_assoc,l]
    rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,j,sub_self,sub_zero]
  · rw [Matrix.sub_mul,one_mul,l,sub_self]
  · rw [Matrix.mul_sub,mul_one,← Matrix.mul_assoc,hb,zero_mul,sub_zero]
  · rw [Matrix.mul_sub,mul_one,Matrix.mul_assoc,← Matrix.mul_assoc C,t,sub_self]
  · rw [sharp_mul,sc,Matrix.mul_assoc,← Matrix.mul_assoc (sharp V),g,
      ← Matrix.mul_assoc,← Matrix.mul_assoc C,← e,l,sub_sub_cancel]
  · rw [sharp_mul,sc,Matrix.mul_assoc,h,mul_zero]
  · rw [sharp_mul,sc,Matrix.mul_assoc,g,← Matrix.mul_assoc,← e,l]
  · rw [Matrix.mul_assoc,e,Matrix.mul_sub,mul_one,sub_sub_cancel]

theorem Partial.partner (a : Partial V H B T P) (l : H.rank = 1) :
    ∃ K, K * P = K ∧ sharp T * K = 0 ∧ K.rank ≤ 1 ∧ H * sharp K * H = H := by
  obtain ⟨C,r,k⟩ := small_inverse l
  let D := 1-T*sharp T
  let K := D*sharp C*P
  have pt : P*sharp T=0 := by simpa [a.selfP] using congrArg sharp a.tp
  have td : sharp T*D=0 := by
    rw [show D = _ from rfl,Matrix.mul_sub,mul_one,← Matrix.mul_assoc,a.tt,Matrix.sub_mul,
      one_mul,pt,sub_zero,sub_self]
  have dh : D*H=H := by
    rw [show D = _ from rfl,Matrix.sub_mul,one_mul,Matrix.mul_assoc,a.th,mul_zero,sub_zero]
  have sd : sharp D=D := by simp [D]
  refine ⟨K,by rw [show K = _ from rfl,Matrix.mul_assoc,a.idem],?_,?_,?_⟩
  · rw [show K = _ from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,td,zero_mul,zero_mul]
  · exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (by rw [rank_sharp]; exact r))
  · rw [show K = _ from rfl,sharp_mul,sharp_mul,a.selfP,sd,sharp_sharp,
      ← Matrix.mul_assoc,a.hp,Matrix.mul_assoc,Matrix.mul_assoc C,dh,← Matrix.mul_assoc,k]

end SP03.Series
end
