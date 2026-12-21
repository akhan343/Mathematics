module
public import SP03.AlgBridgeFactor

/-! A two-sided classification and rank bound for the homogeneous equations
on a single left eigenspace. No lifting from a direction to a pole is assumed. -/
@[expose] public section
noncomputable section
namespace SP03.Series.AlgBridge
open Matrix Gauge.Plane Gauge.Plane.Pole
variable {m : ℕ} {W : ComplexMat m} {d : Idx m → ℂ} {e : ℂ} {K : Block m}

def Model (d : Idx m → ℂ) (K : Block m) : Prop :=
  K≠0 ∧ Kᵀ= -K ∧ K*diagonal (mass d)*K=0

theorem gram_zero (n : e*e= -1) (s : std m ℂ * W=e • W)
    (h : central 0 W) : W*Wᵀ=0 := by
  have v : Wᵀ*std m ℂ= -(e • Wᵀ) := by
    have k := congrArg Matrix.transpose s
    rwa [transpose_mul,std_transpose,Matrix.mul_neg,transpose_smul,neg_eq_iff_eq_neg] at k
  obtain ⟨_,r⟩ := central_side_eq.mp h.2
  unfold residual at r
  rw [transpose_zero,zero_sub,transpose_neg,transpose_transpose,Matrix.neg_mul,Matrix.neg_mul,
    skew,transpose_neg,neg_neg,transpose_mul,std_transpose,transpose_mul,
    transpose_transpose,Matrix.neg_mul,neg_neg,← Matrix.mul_assoc,s,Matrix.smul_mul,
    Matrix.mul_assoc W Wᵀ,v,Matrix.mul_neg,Matrix.mul_smul] at r
  have g : e≠0 := left_ne_zero_of_mul (n.trans_ne (neg_ne_zero.mpr one_ne_zero))
  apply (smul_eq_zero.mp (show e • (W*Wᵀ)=0 from ?_)).resolve_left g
  ext i j
  exact add_self_eq_zero.mp (congrArg (fun A => A i j) (eq_neg_iff_add_eq_zero.mp r))

theorem gram_lift (d : Idx m → ℂ) (n : e*e= -1) (K : Block m) :
    lift d e K*(lift d e K)ᵀ=L d e*(K*diagonal (mass d)*Kᵀ)*(L d e)ᵀ := by
  rw [lift,transpose_mul,transpose_mul,Matrix.mul_assoc (L d e*K) (R d e),
    ← Matrix.mul_assoc (R d e),right_gram d n]
  simp only [Matrix.mul_assoc]

theorem model_of_direction (a : AlgebraicIndependent ℚ d) (n : e*e= -1)
    (s : std m ℂ * W=e • W) (h : Direction d W) : Model d (core d W) := by
  have l := lift_core a n s h.left
  have k := skew_core a n s h
  refine ⟨fun z => h.nz (l.symm.trans (by rw [z,lift,Matrix.mul_zero,Matrix.zero_mul])),k,?_⟩
  have g := gram_zero n s h.origin
  rw [← l,gram_lift d n,k,Matrix.mul_neg,Matrix.mul_neg,Matrix.neg_mul,neg_eq_zero] at g
  have t := congrArg (fun M => extract d*M*(extract d)ᵀ) g
  simpa only [← Matrix.mul_assoc,extract_left a e,Matrix.one_mul,
    Matrix.mul_assoc _ (L d e)ᵀ,← transpose_mul,transpose_one,Matrix.mul_one,
    Matrix.mul_zero,Matrix.zero_mul] using t

theorem right_orth (a : AlgebraicIndependent ℚ d) (n : e*e= -1) (k : Kᵀ= -K) :
    Orth (diagonal d) (lift d e K) := by
  let G := diagonal d * lift d e K
  have b : Balance G := by
    apply (bal_skew G).mp
    have t : G*std m ℂ= -(e • ((diagonal d * L d e)*K*(diagonal d * L d e)ᵀ)) := by
      unfold G
      rw [lift,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (R d e),
        left_dual a n,Matrix.mul_neg,Matrix.mul_smul]
    rw [skew,t,transpose_neg,transpose_smul,transpose_mul,transpose_transpose,transpose_mul,
      k,Matrix.neg_mul,Matrix.mul_neg,smul_neg,← Matrix.mul_assoc]
  have t : Gᵀ*std m ℂ=std m ℂ*G := by
    have u := congrArg (fun M => std m ℂ*M*std m ℂ) b
    change std m ℂ*(G*std m ℂ)*std m ℂ=std m ℂ*(std m ℂ*Gᵀ)*std m ℂ at u
    rwa [Matrix.mul_assoc (std m ℂ) (G*std m ℂ),Matrix.mul_assoc G,std_square,
      Matrix.mul_neg,Matrix.mul_one,Matrix.mul_neg,← Matrix.mul_assoc (std m ℂ) (std m ℂ),
      std_square,Matrix.neg_mul,Matrix.one_mul,Matrix.neg_mul,neg_inj,eq_comm] at u
  have j : Balance (G-Gᵀ) := by
    rw [Balance,Matrix.sub_mul,transpose_sub,transpose_transpose,Matrix.mul_sub,t,b]
  simpa only [Orth,G,diagonal_transpose,transpose_mul] using j

theorem left_orth (a : AlgebraicIndependent ℚ d) (n : e*e= -1) (K : Block m) :
    Orth (diagonal d) (lift d e K)ᵀ := by
  let G := lift d e K * diagonal d
  have u : std m ℂ * G=e • G := by
    rw [show G=_ from rfl,← Matrix.mul_assoc,eigen_lift d n,Matrix.smul_mul]
  have v : G * std m ℂ= -(e • G) := by
    unfold G
    rw [lift,Matrix.mul_assoc (L d e*K),Matrix.mul_assoc,right_dual a n,
      Matrix.mul_neg,Matrix.mul_smul]
  have x := congrArg Matrix.transpose u
  have y := congrArg Matrix.transpose v
  rw [transpose_mul,std_transpose,Matrix.mul_neg,transpose_smul,neg_eq_iff_eq_neg] at x
  rw [transpose_mul,std_transpose,Matrix.neg_mul,transpose_neg,transpose_smul,neg_inj] at y
  have j : Balance (Gᵀ-G) := by
    rw [Balance,Matrix.sub_mul,transpose_sub,transpose_transpose,Matrix.mul_sub,u,v,x,y]
    abel
  simpa only [Orth,G,diagonal_transpose,transpose_mul,transpose_transpose] using j

theorem central_lift (n : e*e= -1) (k : Model d K) : central 0 (lift d e K) := by
  have g : lift d e K * (lift d e K)ᵀ=0 := by
    rw [gram_lift d n,k.2.1,Matrix.mul_neg,k.2.2,neg_zero,Matrix.mul_zero,Matrix.zero_mul]
  have w : (lift d e K)ᵀ * lift d e K=0 := by
    rw [lift,transpose_mul,transpose_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc (R d e)ᵀ Kᵀ,Matrix.mul_assoc _ (L d e)ᵀ,left_gram d n]
    simp
  have r : (lift d e K)ᵀ * std m ℂ * lift d e K=0 := by
    rw [Matrix.mul_assoc,eigen_lift d n,Matrix.mul_smul,w,smul_zero]
  have l : lift d e K * std m ℂ * (lift d e K)ᵀ=0 := by
    rw [lift,transpose_mul,Matrix.mul_assoc (L d e*K) (R d e),
      Matrix.mul_assoc (L d e*K),← Matrix.mul_assoc _ (R d e)ᵀ,right_iso d e]
    simp
  simp only [central,central_side_eq,transpose_transpose,r,l,residual,transpose_zero,
    zero_sub,transpose_neg,Matrix.neg_mul,w,g,Matrix.zero_mul,neg_zero,skew,and_self]

theorem direction_of_model (a : AlgebraicIndependent ℚ d) (n : e*e= -1) (k : Model d K) :
    Direction d (lift d e K) := by
  have r := right_orth a n k.2.1
  have l := left_orth a n K
  have b : ∀ i, lift d e K i i=0 := by
    have h (j : Fin m) : K j j=0 :=
      add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp
        (show K j j= -K j j from congrArg (fun M => M j j) k.2.1))
    rintro (i|i) <;> simp [blocks_lift d n,invB,h]
  have z : lift d e K≠0 := fun u =>
    k.1 ((core_lift a n K).symm.trans (by rw [u,core,show corner (0 : ComplexMat m)=0 from rfl,
      Matrix.mul_zero]))
  exact ⟨z,central_lift n k,r,l,b,zero_mate a r l,two_rows a r l b z⟩

theorem eigen_direction_iff (a : AlgebraicIndependent ℚ d) (n : e*e= -1) :
    (Direction d W ∧ std m ℂ * W=e • W) ↔ ∃ K, Model d K ∧ W=lift d e K := by
  constructor
  · rintro ⟨h,s⟩
    exact ⟨_,model_of_direction a n s h,(lift_core a n s h.left).symm⟩
  rintro ⟨K,k,rfl⟩
  exact ⟨direction_of_model a n k,eigen_lift d n K⟩

theorem rank_bound (a : AlgebraicIndependent ℚ d) (n : e*e= -1)
    (s : std m ℂ * W=e • W) (h : Direction d W) : 2 * W.rank ≤ m := by
  have k := model_of_direction a n s h
  have r := rank_add_rank_le_card_of_mul_eq_zero k.2.2
  have z : (diagonal (mass d)).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => mass_ne a i
  rw [rank_mul_eq_left_of_det_ne_zero _ _ z,Fintype.card_fin] at r
  have t : W.rank ≤ (core d W).rank := calc
    _ = (lift d e (core d W)).rank := by rw [lift_core a n s h.left]
    _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  omega

theorem rank_four {d : Idx 4 → ℂ} {W : ComplexMat 4} (a : AlgebraicIndependent ℚ d)
    (n : e*e= -1) (s : std 4 ℂ * W=e • W) (h : Direction d W) : W.rank=2 := by
  have := rank_bound a n s h
  have := h.lower
  omega

end SP03.Series.AlgBridge
end

