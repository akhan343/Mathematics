module
public import SP03.SymSpectrumPole
public import TauCeti.LinearAlgebra.Matrix.Rank

/-! Rank accounting for a spectral summand. Invertibility of the
compressed spectral operator already forces both half-rank equalities. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole.Spectrum
open Matrix Module PrimeFiber PrimeLift Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 1400000
variable {m : ℕ} {K : Type} [Field K] {D Y P Q : Mat m K}

theorem Joint.fixed (j : Joint Y P Q) : P * (P*Y) = P*Y := by
  rw [← Matrix.mul_assoc,j.pi]

theorem Joint.tr (j : Joint Y P Q) : (P*Y)ᵀ = Q*Yᵀ := by
  rw [j.matchZ,transpose_mul,j.qs]

theorem Joint.side (j : Joint Y P Q) (s : Side Y) : Side (P * Y) := by
  constructor
  · rw [j.matchZ,transpose_mul,j.qs,Matrix.mul_assoc Q,← Matrix.mul_assoc,Matrix.mul_assoc Q,
      s.1,Matrix.mul_zero,Matrix.zero_mul]
  · have e := j.rev.gram_eq
    rw [← j.tr,transpose_transpose,transpose_transpose] at e
    rw [e,Matrix.mul_assoc,s.2,← Matrix.mul_assoc,j.qj,Matrix.mul_assoc]

theorem rank_bound (s : Side Y) : Y.rank ≤ m := by
  have u : IsUnit (J₀ m K).det := by
    rw [J₀,det_neg]; exact (isUnit_one.neg.pow _).mul (Matrix.isUnit_det_J _ _)
  have e := rank_mul_ge (Yᵀ * J₀ m K) Y
  rw [rank_mul_eq_left_of_isUnit_det _ _ u,rank_transpose,s.1,rank_zero] at e
  simp only [Idx,Fintype.card_sum,Fintype.card_fin] at e
  omega

theorem Joint.half_le (j : Joint Y P Q) (s : Side Y) :
    2 * (P*Y).rank ≤ P.rank := by
  have u : IsUnit (J₀ m K).det := by
    rw [J₀,det_neg]; exact (isUnit_one.neg.pow _).mul (Matrix.isUnit_det_J _ _)
  have a : (1-P) * (P*Y) = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,j.fixed,sub_self]
  have b : (P*Y)ᵀ * J₀ m K * (1-P) = 0 := by
    have l := congrArg Matrix.transpose a
    rw [transpose_mul,transpose_sub,transpose_one,j.ps,transpose_zero] at l
    rw [Matrix.mul_assoc,← j.compl.pj,← Matrix.mul_assoc,l,Matrix.zero_mul]
  have g := rank_add_rank_add_rank_le _ _ _ j.compl.pi a b (j.side s).1
  rw [rank_mul_eq_left_of_isUnit_det _ _ u,rank_transpose] at g
  have d := rank_add_le P (1-P)
  rw [add_sub_cancel,rank_one] at d
  omega

theorem rank_spectral_le (D Y : Mat m K) :
    (spectral D Y).rank ≤ 2 * Y.rank := by
  rw [spectral,two_mul]
  refine (rank_add_le _ _).trans (add_le_add (rank_mul_le_left _ _) ?_)
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_transpose _).le)

theorem Joint.half (j : Joint Y P Q) (s : Side Y)
    (comm : P * spectral D Y = spectral D Y * P)
    (unit : ∃ A, A * spectral D Y * P = P) :
    P.rank = 2 * (P*Y).rank := by
  obtain ⟨A,e⟩ := unit
  have b := rank_spectral_le (P*D*Q) (P*Y)
  rw [j.compressed,comm,Matrix.mul_assoc,j.pi] at b
  rw [Matrix.mul_assoc] at e
  exact le_antisymm ((congrArg Matrix.rank e.symm).le.trans
    ((rank_mul_le_right _ _).trans b)) (j.half_le s)

theorem Joint.rank_sum (j : Joint Y P Q) :
    (P*Y).rank + ((1-P)*Y).rank ≤ Y.rank := by
  have a : LinearMap.range (P*Y).mulVecLin ⊓
      LinearMap.range ((1-P)*Y).mulVecLin = ⊥ := by
    refine eq_bot_iff.2 ?_
    rintro x ⟨⟨y,hy⟩,⟨z,hz⟩⟩
    simp only [mulVecLin_apply] at hy hz
    have h : P *ᵥ x = x := by rw [← hy,mulVec_mulVec,j.fixed]
    have t : P * ((1-P)*Y) = 0 := by
      rw [← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,j.pi,sub_self,Matrix.zero_mul]
    have u : P *ᵥ x = 0 := by rw [← hz,mulVec_mulVec,t,zero_mulVec]
    exact (Submodule.mem_bot K).2 (h.symm.trans u)
  have b : LinearMap.range (P*Y).mulVecLin ⊔ LinearMap.range ((1-P)*Y).mulVecLin ≤
      LinearMap.range Y.mulVecLin := by
    rw [j.matchZ,j.compl.matchZ,mulVecLin_mul,mulVecLin_mul]
    exact sup_le (LinearMap.range_comp_le_range _ _) (LinearMap.range_comp_le_range _ _)
  have e := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (P*Y).mulVecLin)
    (LinearMap.range ((1-P)*Y).mulVecLin)
  rw [a,finrank_bot,add_zero] at e
  rw [← finrank_range_mulVecLin,← finrank_range_mulVecLin,← finrank_range_mulVecLin,← e]
  exact Submodule.finrank_mono b

theorem skew_small (two : IsUnit (2:K)) (s : Yᵀ = -Y) (h : Y.rank ≤ 1) : Y = 0 := by
  have d (i : Idx m) : Y i i = 0 := by
    have e : Y i i = - Y i i := congrArg (fun A => A i i) s
    exact halve two (eq_neg_iff_add_eq_zero.mp e)
  obtain ⟨L,R,f⟩ := Y.exists_eq_mul_of_rank_le h
  ext i j
  have w : Y i j * Y j i = Y i i * Y j j := by
    simp [f,Matrix.mul_apply]
    ring
  have e : Y j i = -Y i j := congrArg (fun A => A i j) s
  simpa [e,d] using w

theorem small_gram (two : IsUnit (2:K)) (s : Side Y) (h : (Yᵀ*Y).rank ≤ 1) :
    Yᵀ * Y = 0 := by
  have t : (Yᵀ * Y * J₀ m K)ᵀ = -(Yᵀ * Y * J₀ m K) := by
    rw [transpose_mul,jtr,transpose_mul,transpose_transpose,neg_mul,s.2]
  have b := congrArg (· * J₀ m K) (skew_small two t ((rank_mul_le_left _ _).trans h))
  simpa only [Matrix.mul_assoc,jsq,Matrix.mul_neg,Matrix.mul_one,Matrix.zero_mul,neg_eq_zero] using b

theorem gram_or (two : IsUnit (2:K)) (s : Side Y) (h : Y.rank ≤ 2)
    (c : Y * Yᵀ * Y = 0) : Yᵀ * Y = 0 ∨ Y * Yᵀ = 0 := by
  by_cases b : (Yᵀ * Y).rank ≤ 1
  · exact Or.inl (small_gram two s b)
  right
  have e : LinearMap.range (Yᵀ*Y).mulVecLin = LinearMap.range Yᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
    rw [finrank_range_mulVecLin,finrank_range_mulVecLin,rank_transpose]
    omega
  have l : LinearMap.range Yᵀ.mulVecLin ≤ LinearMap.ker Y.mulVecLin := by
    rw [← e,LinearMap.range_le_ker_iff,← mulVecLin_mul,← Matrix.mul_assoc,c]
    simp
  rw [LinearMap.range_le_ker_iff,← mulVecLin_mul] at l
  apply Matrix.toLin'.injective
  rw [map_zero]
  exact l

theorem square_one (h : Y.rank ≤ 1) : Y * Y = Y.trace • Y := by
  obtain ⟨A,B,rfl⟩ := Y.exists_eq_mul_of_rank_le h
  rw [Matrix.mul_assoc,← Matrix.mul_assoc B,trace_mul_comm A]
  ext i j
  simp [Matrix.mul_apply,trace]
  ring

#print axioms Joint.half
#print axioms Joint.rank_sum
#print axioms gram_or
end SP03.SymmetricCut.Place.TracePole.Spectrum
end
