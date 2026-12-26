module
public import SP03.SymSpectrumRank
public import SP03.SymTraceUnitLaw

/-! Remove the complementary nilpotent summand when the total rank is
at most three. The trace on the invertible summand rules out rank one. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole.Spectrum
open Matrix Module PrimeFiber PrimeLift Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 1400000
variable {m : ℕ} {K : Type} [Field K] {D Y P Q N : Mat m K}

structure Part (N P : Mat m K) : Prop where
  comm : P * N = N * P
  unit : ∃ A, A * N * P = P
  kill : ∃ n : ℕ, N^n * (1-P) = 0

theorem Part.compl (e : Part N P) : (1-P)*N = N*(1-P) := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,e.comm]

theorem Part.inj (e : Part N P) (k : N * (P*Y) = 0) : P*Y = 0 := by
  obtain ⟨A,a⟩ := e.unit
  conv => lhs; rw [← a]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,k,Matrix.mul_zero]

theorem Joint.direct (j : Joint Y P Q) (s : Side Y)
    (r : P * spectral D Y = spectral D Y * P) :
    spectral D Y * (P * Y) = P*Y * Dᵀ * (P*Y) := by
  rw [← Matrix.mul_assoc,← r,Matrix.mul_assoc,spectral_action s.1,j.action s.1 r]

theorem Joint.ortho (j : Joint Y P Q) (a : (P*Y)ᵀ * (P*Y) = 0) :
    Yᵀ * (P*Y) = 0 := by
  rw [transpose_mul,j.ps,Matrix.mul_assoc,j.fixed] at a
  exact a

theorem Joint.cross (j : Joint Y P Q) (a : (P*Y)ᵀ * (P*Y) = 0)
    (anti : spectral D Y * J₀ m K = -(J₀ m K * spectral D Y))
    (comm : P * spectral D Y = spectral D Y * P) :
    (1-P)*Y * Dᵀ * J₀ m K * (P*Y) = 0 := by
  have r : P*Y + (1-P)*Y = Y := by rw [Matrix.sub_mul,Matrix.one_mul,add_sub_cancel]
  apply SymTraceResidual.cross (P:=1-P) (N:=spectral D Y) _ _ j.compl.pj anti _ jsq _
  · rw [r]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,comm,Matrix.mul_assoc,j.fixed,sub_self]
  · rw [r,transpose_transpose]
    rfl
  rw [r,j.ortho a]

theorem Joint.kill_signed (j : Joint Y P Q) (a : (P*Y)ᵀ * (P*Y) = 0)
    (anti : spectral D Y * J₀ m K = -(J₀ m K * spectral D Y))
    (kill : spectral D Y * (P*Y) = 0) :
    Y * Dᵀ * J₀ m K * (P*Y) = 0 := by
  have b : spectral D Y * J₀ m K * (P*Y) = 0 := by
    rw [anti,neg_mul,Matrix.mul_assoc,kill,Matrix.mul_zero,neg_zero]
  rw [spectral,Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc _ (J₀ m K) (J₀ m K),
    jsq,Matrix.mul_neg,Matrix.mul_one,neg_mul,Matrix.mul_assoc _ Yᵀ,j.ortho a,
    Matrix.mul_zero,neg_zero,add_zero] at b
  exact b

theorem sandwich (D : Mat m K) (a : Y.rank ≤ 1) :
    Y * D * Y = (Y * D).trace • Y := by
  obtain ⟨A,B,rfl⟩ := Y.exists_eq_mul_of_rank_le a
  rw [Matrix.mul_assoc A B D,trace_mul_comm A,Matrix.mul_assoc A,← Matrix.mul_assoc (B * D)]
  ext i j
  simp [Matrix.mul_apply,trace]
  ring

theorem zero_of_rank (a : Y.rank ≤ 0) : Y = 0 := by
  obtain ⟨A,B,rfl⟩ := Y.exists_eq_mul_of_rank_le a
  ext i j
  simp [Matrix.mul_apply]

theorem nil_block {W : Mat m K} (a : N * W = W*D*W) (b : ∃ n : ℕ, N^n * W = 0) :
    IsNilpotent (W * D) := by
  obtain ⟨n,e⟩ := b
  have s (j : ℕ) : (W*D)^(j+1) = N^j * W * D := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ _ (j+1),ih,pow_succ N,Matrix.mul_assoc _ N,a]
      simp only [Matrix.mul_assoc]
  exact ⟨n+1,by rw [s,e,Matrix.zero_mul]⟩

theorem Part.nil (j : Joint Y P Q) (s : Side Y) (e : Part (spectral D Y) P) :
    IsNilpotent ((1-P)*Y*Dᵀ) := by
  obtain ⟨n,h⟩ := e.kill
  exact nil_block (j.compl.direct s e.compl) ⟨n,by rw [← Matrix.mul_assoc,h,Matrix.zero_mul]⟩

theorem Part.small (j : Joint Y P Q) (s : Side Y) (e : Part (spectral D Y) P)
    (a : ((1-P)*Y).rank ≤ 1) : spectral D Y * ((1-P)*Y) = 0 := by
  have z := (isNilpotent_trace_of_isNilpotent (e.nil j s)).eq_zero
  rw [j.compl.direct s e.compl,sandwich _ a,z,zero_smul]

theorem auxiliary (j : Joint Y P Q) (s : Side Y)
    (e : Part (spectral D Y) P) (a : ((1-P)*Y).rank ≤ 1) :
    Y*Dᵀ*((1-P)*Y) = 0 ∧ (1-P)*Y*Dᵀ*Y = 0 := by
  have z := e.small j s a
  constructor
  · rw [j.compl.matchZ,← Matrix.mul_assoc,← spectral_action s.1,Matrix.mul_assoc,
      ← j.compl.matchZ,z]
  · rw [Matrix.mul_assoc (1-P),Matrix.mul_assoc (1-P),← spectral_action s.1,
      ← Matrix.mul_assoc,e.compl,Matrix.mul_assoc,z]

theorem opposite_zero {V : Mat m K} (a : Yᵀ * D * J₀ m K * Vᵀ = 0) :
    V * J₀ m K * Dᵀ * Y = 0 := by
  have h := congrArg Matrix.transpose a
  simpa only [transpose_mul,transpose_transpose,transpose_zero,jtr,mul_neg,neg_mul,
    neg_eq_zero,Matrix.mul_assoc] using h

theorem opposite_cross {V : Mat m K} (a : Vᵀ * D * J₀ m K * Yᵀ = 0) :
    Y * J₀ m K * Dᵀ * V = 0 := opposite_zero a

def Remains (D Y W : Mat m K) : Prop :=
  ∃ R, Y = W + R ∧ W * Dᵀ * R = 0 ∧ R * Dᵀ * W = 0 ∧ R * Dᵀ * R = 0 ∧
    R * J₀ m K * Dᵀ * (W + R) = 0 ∧
    (R * Dᵀ * J₀ m K * W = 0 ∨ W * J₀ m K * Dᵀ * R = 0)

theorem residual (two : IsUnit (2:K)) (j : Joint Y P Q)
    (s : Side Y) (v : Side Yᵀ) (c : Y * Yᵀ * Y = 0) (r : Y.rank ≤ 3)
    (e : Part (spectral D Y) P) (f : Part (spectral Dᵀ Yᵀ) Q)
    (l : spectral D Y * J₀ m K = -(J₀ m K * spectral D Y))
    (k : spectral Dᵀ Yᵀ * J₀ m K = -(J₀ m K * spectral Dᵀ Yᵀ))
    (t : (P*Y*Dᵀ).trace = 0) : IsNilpotent (Y*Dᵀ) ∨ Remains D Y (P*Y) := by
  by_cases w : (P*Y).rank ≤ 1
  · have g : P * Y = 0 := e.inj (by rw [j.direct s e.comm,sandwich _ w,t,zero_smul])
    have u := e.nil j s
    rw [Matrix.sub_mul,Matrix.one_mul,g,sub_zero] at u
    exact Or.inl u
  have m' := j.rank_sum
  have g : ((1-P)*Y).rank ≤ 1 := by omega
  have h' : P*Y + (1-P)*Y = Y := by rw [Matrix.sub_mul,Matrix.one_mul,add_sub_cancel]
  by_cases z : ((1-P)*Y).rank ≤ 0
  · rw [zero_of_rank z,add_zero] at h'
    exact Or.inr ⟨0,by rw [add_zero,h'],by simp⟩
  obtain ⟨u,t⟩ := auxiliary j s e g
  have n : (1-Q)*Yᵀ = ((1-P)*Y)ᵀ := j.compl.tr.symm
  have y : ((1-Q)*Yᵀ).rank ≤ 1 := by rw [n,rank_transpose]; exact g
  have rg := small_gram two (j.rev.compl.side v) ((rank_mul_le_right _ _).trans y)
  have sj := j.rev.compl.kill_signed rg k (f.small j.rev v y)
  rw [n,transpose_transpose] at sj
  refine Or.inr ⟨(1-P)*Y,h'.symm,?_,?_,?_,?_,?_⟩
  · rw [Matrix.mul_assoc P,Matrix.mul_assoc P,u,Matrix.mul_zero]
  · rw [j.matchZ,← Matrix.mul_assoc,t,Matrix.zero_mul]
  · rw [Matrix.mul_assoc (1-P),Matrix.mul_assoc (1-P),u,Matrix.mul_zero]
  · rw [h']
    exact opposite_zero sj
  rcases gram_or two (j.side s) (by omega)
      (by rw [j.cubic,c,Matrix.mul_zero]) with h₁|h₂
  · exact Or.inl (j.cross h₁ l e.comm)
  right
  have a' := j.rev.cross (D:=Dᵀ) (by rw [← j.tr,transpose_transpose,h₂]) k f.comm
  rw [← j.tr,n,transpose_transpose] at a'
  exact opposite_cross a'

variable {O : Type} [CommRing O] [IsDomain O] {ρ : O →+* K}

theorem decomposition (two : IsUnit (2:K)) (j : Joint Y P Q)
    (s : Side Y) (v : Side Yᵀ) (c : Y * Yᵀ * Y = 0) (r : Y.rank ≤ 3)
    (e : Part (spectral D Y) P) (f : Part (spectral Dᵀ Yᵀ) Q)
    (l : spectral D Y * J₀ m K = -(J₀ m K * spectral D Y))
    (k : spectral Dᵀ Yᵀ * J₀ m K = -(J₀ m K * spectral Dᵀ Yᵀ))
    {a b d : ℕ} (h : TraceUnit.Schur ρ (Fin a) (Fin b) (Fin d) (J₀ m K) (P*Y) D) :
    TraceUnit.Decomposition ρ D Y := by
  rcases residual two j s v c r e f l k (h.traces two.ne_zero).1 with u|⟨R,g,w⟩
  · exact TraceUnit.of_nil _ u
  exact Or.inr ⟨P*Y,R,a,b,d,g,⟨h⟩,w⟩

#print axioms residual
#print axioms decomposition
end SP03.SymmetricCut.Place.TracePole.Spectrum
end
