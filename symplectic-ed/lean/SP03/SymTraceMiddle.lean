module
public import SP03.OrbitRing

/-! The middle block in the valuation argument. The quotient of the Gram
product by the scale t is an integral matrix H. The two error matrices
are arbitrary. Neither a discrete valuation nor a bound on the order of
the individual Gram factors is needed. -/
@[expose] public section
noncomputable section
namespace SP03.SymTraceMiddle
open Matrix
set_option maxHeartbeats 1500000
variable {ι O k : Type} [Fintype ι] [DecidableEq ι]
  [CommRing O] [IsDomain O] [Field k] {t : O}
  {A B U W H E F : Matrix ι ι O}

theorem transport (ht : t ≠ 0) (a : Aᵀ = A) (b : Bᵀ = B)
    (h : B * A = t • H) (n : ℕ) :
    A * H^n * B = t • (H^(n+1))ᵀ := by
  have j := congrArg Matrix.transpose h
  rw [transpose_mul,a,b,transpose_smul] at j
  have r : A * H = Hᵀ * A := by
    apply smul_right_injective _ ht
    change t • (A * H) = t • (Hᵀ * A)
    rw [← Matrix.mul_smul,← Matrix.smul_mul,← h,← j,Matrix.mul_assoc]
  induction n with
  | zero => simpa using j
  | succ n ih =>
    rw [pow_succ' H n,← Matrix.mul_assoc,r,Matrix.mul_assoc,Matrix.mul_assoc,
        ← Matrix.mul_assoc A,ih,Matrix.mul_smul,← transpose_mul,← pow_succ]

theorem divide (ht : t ≠ 0) (a : Aᵀ = A) (b : Bᵀ = B)
    (h : B * A = t • H) (u : U * B + B * Uᵀ = t • E)
    (w : A * W + Wᵀ * A = t • F) (n : ℕ) :
    (W * H^n * U * H).trace - (W * U * H^(n+1)).trace =
      (F * H^n * (U * B)).trace - (Wᵀ * A * H^n * E).trace := by
  have l : (A * W * H^n * (U * B)).trace = t * (W * H^n * U * H).trace := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm A]
    simp only [Matrix.mul_assoc,h,Matrix.mul_smul,trace_smul,smul_eq_mul]
  have r : (Wᵀ * A * H^n * (B * Uᵀ)).trace = t * (W * U * H^(n+1)).trace := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc A,← Matrix.mul_assoc (A * H^n),
      transport ht a b h,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
      ← transpose_mul,← transpose_mul,trace_transpose,trace_mul_comm,Matrix.mul_assoc]
  have e := congrArg (fun M => (M * H^n * (U * B)).trace) w
  have f := congrArg (fun M => (Wᵀ * A * H^n * M).trace) u
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    trace_add,trace_smul,smul_eq_mul,l,r] at e f
  apply mul_left_cancel₀ ht
  rw [mul_sub,mul_sub,← e,← f]
  abel

theorem vanish (ρ : O →+* k) (odd : (2 : k) ≠ 0)
    (ht : t ≠ 0) (a : Aᵀ = A) (b : Bᵀ = B)
    (h : B * A = t • H) (u : U * B + B * Uᵀ = t • E)
    (w : A * W + Wᵀ * A = t • F)
    (a₀ : ρ.mapMatrix A = 0) (b₀ : ρ.mapMatrix B = 0)
    (anti : ρ.mapMatrix H * ρ.mapMatrix U = -(ρ.mapMatrix U * ρ.mapMatrix H))
    (n : ℕ) :
    (ρ.mapMatrix W * ρ.mapMatrix H^(2*n+2) * ρ.mapMatrix U).trace = 0 := by
  let f : Matrix ι ι O →+* Matrix ι ι k := ρ.mapMatrix
  have mapTr (P : Matrix ι ι O) : ρ P.trace = (f P).trace := AddMonoidHom.map_trace ρ P
  have eq := congrArg ρ (divide ht a b h u w (2*n+1))
  change f A = 0 at a₀
  change f B = 0 at b₀
  change f H * f U = -(f U * f H) at anti
  simp only [map_sub,mapTr,map_mul,map_pow,a₀,b₀,zero_mul,mul_zero,trace_zero,sub_zero,
    sub_eq_zero] at eq
  have ev : Commute (f H ^ 2) (f U) := by
    show _ * _ = _ * _
    rw [pow_two,Matrix.mul_assoc,anti,Matrix.mul_neg,← Matrix.mul_assoc,anti,
      Matrix.neg_mul,neg_neg,Matrix.mul_assoc]
  have k' := ev.pow_left n
  rw [← pow_mul] at k'
  have en : (f H)^(2*n+1)*f U = -(f U * (f H)^(2*n+1)) := by
    rw [pow_succ,Matrix.mul_assoc,anti,Matrix.mul_neg,← Matrix.mul_assoc,k'.eq,
        Matrix.mul_assoc]
  rw [Matrix.mul_assoc (f W) _ (f U),en,Matrix.mul_neg,Matrix.neg_mul,
    ← Matrix.mul_assoc (f W), Matrix.mul_assoc (f W * f U), ← pow_succ,trace_neg] at eq
  have z := neg_eq_iff_add_eq_zero.mp eq
  rw [← two_mul] at z
  have even' := ev.pow_left (n+1)
  rw [← pow_mul, Nat.mul_add, Nat.mul_one] at even'
  change (f W * f H^(2*n+2) * f U).trace = 0
  rw [Matrix.mul_assoc, even'.eq, ← Matrix.mul_assoc]
  exact (mul_eq_zero.mp z).resolve_left odd

#print axioms vanish
end SP03.SymTraceMiddle
end
