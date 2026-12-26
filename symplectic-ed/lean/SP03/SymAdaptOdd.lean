module
public import SP03.SymAdaptCyclic

/-! The compressed trace identity with both error matrices retained. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.Adapt
open Matrix
set_option maxHeartbeats 1300000
variable {K i : Type} [Field K] [Fintype i] [DecidableEq i]
  {A T U W B X C R S : Matrix i i K}

theorem commute_pow (h : T * U = U * W) (n : ℕ) : T^n * U = U * W^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ' W,Matrix.mul_assoc,ih,← Matrix.mul_assoc,h,Matrix.mul_assoc]

omit [DecidableEq i] in
theorem tr_pair (P X : Matrix i i K) (e : Pᵀ = P) :
    (Xᵀ * P).trace = (X * P).trace := by
  rw [← trace_transpose,transpose_mul,e,transpose_transpose,trace_mul_comm]

theorem even_tr (two : (2:K) ≠ 0) (sa : Aᵀ = A) (sb : Bᵀ = B)
    (ab : A * B = 0) (at' : A*T = Tᵀ*A) (tb : T*B = B*Tᵀ)
    (ub : U*B = -(B*Uᵀ)) (aw : A*W = -(Wᵀ*A))
    (us : Stable A U) (anti : Kills A (T*U+U*T)) (anti' : A*(T*W+W*T) = 0)
    (x : X = -(U*T) - Rᵀ*A) (c : C = T*W+B*S)
    (n : ℕ)
    (d : (W*T^(2*n+1)*U*T).trace - (W*U*T^(2*n+2)).trace =
      ((-(S+Sᵀ))*T^(2*n+1)*(U*B)).trace -
        (Wᵀ*A*T^(2*n+1)* (-(R+Rᵀ))).trace) :
    (C*T^(2*n)*X).trace = 0 := by
  let e := 2*n
  let a := e+1
  have odd : Odd a := ⟨n,rfl⟩
  have z : (T*U+U*T)*B = 0 := by
    obtain ⟨G,g⟩ := anti
    rw [g,Matrix.mul_assoc,ab,Matrix.mul_zero]
  have h1 : T*(U*B) = (U*B)*(-Tᵀ) := by
    rw [Matrix.add_mul,Matrix.mul_assoc T,Matrix.mul_assoc U,tb,← Matrix.mul_assoc U] at z
    rw [Matrix.mul_neg,eq_neg_iff_add_eq_zero]
    exact z
  have h2 : (-Tᵀ)*(A*W) = (A*W)*T := by
    rw [Matrix.mul_add,← Matrix.mul_assoc,at',Matrix.mul_assoc Tᵀ,← Matrix.mul_assoc A W] at anti'
    rw [Matrix.neg_mul,neg_eq_iff_add_eq_zero]
    exact anti'
  let P := T^a*(U*B)
  let Q := A*W*T^a
  have ps : Pᵀ = P := by
    unfold P
    rw [transpose_mul,transpose_mul,sb,transpose_pow,commute_pow h1,odd.neg_pow,
      Matrix.mul_neg,ub,Matrix.neg_mul,neg_neg]
  have qs : Qᵀ = Q := by
    unfold Q
    rw [transpose_mul,transpose_mul,sa,transpose_pow,← commute_pow h2,odd.neg_pow,
      Matrix.neg_mul,aw,Matrix.mul_neg,neg_neg]
  have shift := trace_shift (show Stable A T from ⟨Tᵀ,at'⟩)
    (show Stable A W from ⟨-Wᵀ, by rw [Matrix.neg_mul,aw]⟩) us anti anti'
  have both := shift a 1
  rw [pow_one,odd.neg_pow,one_pow,neg_one_mul] at both
  have sq := shift e 2
  rw [show (-1:K)^e = 1 by unfold e; rw [pow_mul,neg_one_sq,one_pow],one_mul,pow_two] at sq
  have tm : (T*W*T^e*(U*T)).trace = (W*U*T^(e+2)).trace := by
    rw [Matrix.mul_assoc T,Matrix.mul_assoc T,trace_mul_comm T,← sq]
    simp only [Matrix.mul_assoc]
  have bl : (B*S*T^e*(U*T)).trace = -(S*P).trace := by
    rw [Matrix.mul_assoc B,Matrix.mul_assoc B,trace_mul_comm B]
    have v : T^e*(U*T)*B = -P := by
      unfold P a
      rw [Matrix.mul_assoc,eq_neg_of_add_eq_zero_right (show T*U*B + U*T*B = 0 by
        rw [← Matrix.add_mul,z]),pow_succ]
      simp only [Matrix.mul_neg,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S,Matrix.mul_assoc S,Matrix.mul_assoc S,v,Matrix.mul_neg,trace_neg,Matrix.mul_assoc S]
  have ar : (T*W*T^e*(Rᵀ*A)).trace = -(R*Q).trace := by
    rw [← Matrix.mul_assoc,trace_mul_comm _ A]
    rw [Matrix.mul_add,eq_neg_iff_add_eq_zero.symm] at anti'
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,anti',Matrix.neg_mul,Matrix.neg_mul,
      trace_neg,trace_mul_comm _ Rᵀ,← tr_pair Q R qs]
    unfold Q a
    simp only [pow_succ',Matrix.mul_assoc]
  have null : (B*S*T^e*(Rᵀ*A)).trace = 0 := by
    rw [← Matrix.mul_assoc,trace_mul_comm _ A,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,ab,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul,trace_zero]
  change (C * T^e * X).trace = 0
  rw [x,c,Matrix.add_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_neg,
    Matrix.mul_neg,trace_add,trace_sub,trace_sub,trace_neg,trace_neg,tm,bl,ar,null]
  change (W*T^a*U*T).trace - (W*U*T^(a+1)).trace =
      ((-(S+Sᵀ))*T^a*(U*B)).trace - (Wᵀ*A*T^a* (-(R+Rᵀ))).trace at d
  rw [both,Matrix.mul_assoc (-(S+Sᵀ)),Matrix.neg_mul,trace_neg,
    ← neg_eq_iff_eq_neg.mpr aw,Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_neg,
    neg_neg,trace_mul_comm _ (R+Rᵀ)] at d
  change -(W*U*T^(e+2)).trace - (W*U*T^(e+2)).trace =
    -((S+Sᵀ)*P).trace - ((R+Rᵀ)*Q).trace at d
  rw [Matrix.add_mul,Matrix.add_mul,trace_add,trace_add,tr_pair P S ps,tr_pair Q R qs] at d
  apply mul_left_cancel₀ two
  rw [mul_zero,two_mul]
  rw [← sub_eq_zero] at d
  exact (show _ = _ from by abel_nf at d ⊢; exact d)

end SP03.SymmetricCut.Place.Adapt
end
