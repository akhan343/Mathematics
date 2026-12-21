module
public import SP03.Projectors
public import SP03.Ramification

/-! Evaluation of the rank-one reduced central locus, and the precise
remaining lifting problem. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {U Z P : ComplexMat m}

theorem skew_small (s : skew Z) (h : Z.rank ≤ 1) : Z = 0 := by
  have d (i : Idx m) : Z i i = 0 := by
    have e : Z i i = - Z i i := congrArg (fun A => A i i) s
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp e)
  obtain ⟨L,R,f⟩ := Z.exists_eq_mul_of_rank_le h
  ext i j
  have w : Z i j * Z j i = Z i i * Z j j := by
    simp [f,Matrix.mul_apply]
    ring
  have e : Z j i = -Z i j := congrArg (fun A => A i j) s
  simpa [e,d] using w

theorem small_side (h : Z.rank = 1) :
    side U Z ↔ (U-Z)ᵀ * Z = 0 := by
  constructor
  · rintro ⟨_,p⟩
    have s : skew (residual U Z) := by
      apply trace_test.mp
      intro A a
      rw [residual,Matrix.mul_assoc _ (std m ℂ),Matrix.mul_assoc]
      exact p _ (lie_iff.mpr ⟨A,a,rfl⟩)
    have t := skew_small s ((rank_mul_le_left _ _).trans
      ((rank_mul_le_right _ _).trans h.le))
    have e := congrArg (fun Y => Y * std m ℂ) t
    simpa only [residual,Matrix.mul_assoc,std_square,mul_neg,mul_one,zero_mul,neg_eq_zero] using e
  · intro z
    refine ⟨skew_small ?_ ((rank_mul_le_right _ _).trans h.le),?_⟩
    · simp [skew,Matrix.mul_assoc]
    · intro H _
      rw [pairing,← Matrix.mul_assoc,z,zero_mul,trace_zero]

theorem central_small (h : Z.rank = 1) :
    central U Z ↔ (U-Z)ᵀ * Z = 0 ∧ (U-Z) * Zᵀ = 0 := by
  rw [central,small_side h,small_side (show Zᵀ.rank = 1 by rwa [rank_transpose]),
    ← transpose_sub,transpose_transpose]

theorem central_projector (u : IsUnit U.det) :
    (central U (U*P) ∧ (U*P).rank = 1) ↔ Projection (Uᵀ*U) P := by
  have v := (Matrix.isUnit_iff_isUnit_det _).mpr u
  have t := transpose_unit u
  have p : U-U*P = U*(1-P) := by rw [Matrix.mul_sub,mul_one]
  constructor
  · rintro ⟨c,rk⟩
    obtain ⟨h,k⟩ := (central_small rk).mp c
    have a : Pᵀ = P*Pᵀ := by
      apply sub_eq_zero.mp
      apply v.mul_left_cancel
      apply t.mul_right_cancel
      rw [p,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U,Matrix.sub_mul,one_mul] at k
      rwa [Matrix.mul_zero,Matrix.zero_mul]
    have l := congrArg Matrix.transpose a
    rw [transpose_transpose,transpose_mul,transpose_transpose] at l
    have sym := a.trans l.symm
    rw [sym] at l
    have f : Uᵀ*U*P = P*(Uᵀ*U)*P := by
      rw [p,transpose_mul,transpose_sub,transpose_one,sym,
        ← Matrix.mul_assoc,Matrix.mul_assoc _ Uᵀ,
        Matrix.sub_mul,one_mul,Matrix.sub_mul] at h
      exact sub_eq_zero.mp h
    have g := congrArg Matrix.transpose f
    simp only [transpose_mul,transpose_transpose,sym,← Matrix.mul_assoc] at g
    rw [rank_mul_eq_right_of_isUnit_det _ _ u] at rk
    rw [Matrix.mul_assoc P Uᵀ] at g
    exact ⟨sym,l.symm,g.trans f.symm,rk⟩
  · rintro ⟨s,e,c,r⟩
    have rk : (U*P).rank = 1 := (rank_mul_eq_right_of_isUnit_det _ _ u).trans r
    refine ⟨(central_small rk).mpr ⟨?_,?_⟩,rk⟩
    · rw [p,transpose_mul,transpose_sub,transpose_one,s,
        ← Matrix.mul_assoc,Matrix.mul_assoc _ Uᵀ,
        Matrix.sub_mul,one_mul,Matrix.sub_mul,c,Matrix.mul_assoc (Uᵀ*U),e,sub_self]
    · rw [p,transpose_mul,s,← Matrix.mul_assoc,Matrix.mul_assoc U,
        Matrix.sub_mul,one_mul,e,sub_self,Matrix.mul_zero,Matrix.zero_mul]

def CentreOne (U : ComplexMat m) := {Z // central U Z ∧ Z.rank = 1}

theorem central_one (h : SimpleGram U) :
    Nonempty (CentreOne U ≃ Fin (2*m)) := by
  obtain ⟨e⟩ := projections (G:=Uᵀ*U) (by simp) h.2
  let b : ComplexMat m ≃ ComplexMat m :=
    ⟨(U*·),(U⁻¹*·),fun _ => nonsing_inv_mul_cancel_left _ _ h.1,
      fun _ => mul_nonsing_inv_cancel_left _ _ h.1⟩
  let g : {P // Projection (Uᵀ*U) P} ≃ CentreOne U :=
    Equiv.subtypeEquiv b fun _ => (central_projector h.1).symm
  exact ⟨g.symm.trans (e.trans (Fintype.equivFinOfCardEq (by simp [Idx,two_mul])))⟩

theorem central_one_generic (m : ℕ) :
    OnOpen fun u : Coords m => Nonempty (CentreOne (matrixOf u) ≃ Fin (2*m)) :=
  (simple_open m).mono fun _ => central_one

theorem central_one_independent (a : AlgebraicIndependent ℚ (flat U)) :
    Nonempty (CentreOne U ≃ Fin (2*m)) :=
  central_one (simple_independent a)

def marked (a : AlgebraicIndependent ℚ (flat U)) :
    Stratum U 1 ≃ Σ Z : CentreOne U, Above U Z.val where
  toFun x := ⟨⟨limit x.val,central_at a x.property.1,x.property.2⟩,x.val,x.property.1,rfl⟩
  invFun y := ⟨y.2.val,y.2.property.1,by rw [y.2.property.2]; exact y.1.property.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨Z,c,h⟩,X,x,e⟩
    change limit X = Z at e
    subst Z
    rfl

theorem central_one_sum (a : AlgebraicIndependent ℚ (flat U)) :
    ∃ e : Fin (2*m) ≃ CentreOne U,
      weight m 1 = ∑ i : Fin (2*m), Nat.card (Above U (e i).val) := by
  obtain ⟨e⟩ := central_one_independent a
  let := Fintype.ofEquiv _ e.symm
  let inst : ∀ Z : CentreOne U, Finite (Above U Z.val) := fun Z => finite_above a _
  refine ⟨e.symm,?_⟩
  rw [weight_eq a,contribution,Nat.card_congr (marked a),Nat.card_sigma]
  exact (Equiv.sum_comp e.symm (fun Z => Nat.card (Above U Z.val))).symm

end SP03.Series
end
