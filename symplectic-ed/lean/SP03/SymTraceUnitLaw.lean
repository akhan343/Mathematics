module
public import SP03.SymTraceUnitLift
public import SP03.SymTraceResidual

/-! Deriving the moment law from a decomposition of every normalized pole.
The existence of such decompositions remains a hypothesis. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TraceUnit
open Matrix Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 1000000
variable {O K : Type} [CommRing O] [Field K] {m : ℕ}
    {ρ : O →+* K} {D Y : Mat m K}

/-- Either the first three required ordinary traces or an adapted half-rank factor
with the contractions needed to remove a residual summand.
The residual summand may be zero. -/
def Decomposition (ρ : O →+* K) (D Y : Mat m K) : Prop :=
  ((Y * Dᵀ).trace = 0 ∧ ((Y * Dᵀ)^2).trace = 0 ∧ ((Y * Dᵀ)^4).trace = 0) ∨
  ∃ (W R : Mat m K) (a b c : ℕ),
    Y = W + R ∧
    Nonempty (Schur ρ (Fin a) (Fin b) (Fin c) (J₀ m K) W D) ∧
    W * Dᵀ * R = 0 ∧ R * Dᵀ * W = 0 ∧ R * Dᵀ * R = 0 ∧
    R * J₀ m K * Dᵀ * (W + R) = 0 ∧
    (R * Dᵀ * J₀ m K * W = 0 ∨ W * J₀ m K * Dᵀ * R = 0)

theorem Schur.decomposition {a b c : ℕ}
    (h : Schur ρ (Fin a) (Fin b) (Fin c) (J₀ m K) Y D) :
    Decomposition ρ D Y :=
  Or.inr ⟨Y, 0, a, b, c, by simp, ⟨h⟩, by simp⟩

theorem of_nil (ρ : O →+* K) (h : IsNilpotent (Y * Dᵀ)) : Decomposition ρ D Y := by
  have power (n : ℕ) (hn : n ≠ 0) : IsNilpotent ((Y * Dᵀ) ^ n) := by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, by rw [← pow_mul, Nat.mul_comm, pow_mul, ha, zero_pow hn]⟩
  exact Or.inl ⟨(isNilpotent_trace_of_isNilpotent h).eq_zero,
      (isNilpotent_trace_of_isNilpotent (power 2 (by decide))).eq_zero,
      (isNilpotent_trace_of_isNilpotent (power 4 (by decide))).eq_zero⟩

theorem Decomposition.moments [IsDomain O] (h : Decomposition ρ D Y)
    (two : (2 : K) ≠ 0) : TracePole.Moments D Y := by
  rcases h with nil | ⟨W, R, _, _, _, rfl, ⟨d⟩, a, b, c, l, s⟩
  · exact ⟨nil.1, Or.inl nil.2⟩
  have z : (R * Dᵀ).trace = 0 := by
    have e : IsNilpotent (R * Dᵀ) :=
      ⟨2, by rw [pow_two, ← Matrix.mul_assoc, c, Matrix.zero_mul]⟩
    exact (isNilpotent_trace_of_isNilpotent e).eq_zero
  obtain ⟨lin, all⟩ := d.traces two
  obtain ⟨q₁, q₃⟩ := SymTraceResidual.delete a b c l s
  unfold SymTraceResidual.moment at q₁ q₃
  rw [pow_one, pow_one] at q₁
  refine ⟨by rw [Matrix.add_mul, trace_add, lin, z, add_zero], Or.inr ⟨?_, ?_⟩⟩
  · exact q₁.trans (by simpa only [Nat.mul_zero, Nat.zero_add, pow_one] using all 0)
  · exact q₃.trans (all 1)

private theorem rotate (A B : Mat m K) (n : ℕ) :
    (A * B) ^ n * A = A * (B * A) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ' (B * A), Matrix.mul_assoc, ih]
    simp only [Matrix.mul_assoc]

private theorem tr_power (Y D : Mat m K) (n : ℕ) :
    ((Yᵀ * D) ^ (n+1)).trace = ((Y * Dᵀ) ^ (n+1)).trace := by
  rw [← trace_transpose, transpose_pow, transpose_mul, transpose_transpose,
    pow_succ, ← Matrix.mul_assoc, rotate, trace_mul_comm, ← Matrix.mul_assoc,
    ← pow_succ']

private theorem tr_cross (Y D : Mat m K) (n : ℕ) :
    (J₀ m K * Yᵀ * J₀ m K * D * (Yᵀ * D) ^ n).trace =
      (J₀ m K * Y * J₀ m K * Dᵀ * (Y * Dᵀ) ^ n).trace := by
  rw [← trace_transpose]
  simp only [transpose_mul, transpose_pow, transpose_transpose, jtr,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc]
  rw [rotate]
  simpa only [Matrix.mul_assoc] using
    trace_mul_comm (Dᵀ * (Y * Dᵀ) ^ n) (J₀ m K * Y * J₀ m K)

theorem transpose_moments (h : TracePole.Moments Dᵀ Yᵀ) : TracePole.Moments D Y := by
  unfold TracePole.Moments at h ⊢
  have q := tr_power Y D 0
  have r := tr_cross Y D 1
  simp only [Nat.zero_add, pow_one] at q r
  simpa only [transpose_transpose, q, tr_power Y D 1, tr_power Y D 3, r, tr_cross Y D 3] using h

open PrimeFiber PrimeLift
variable {p : ℕ} [Fact p.Prime]

/-- An alternative sufficient hypothesis for TracePole.Law expressed entirely
in terms of factorizations, ordinary traces and matrix equations. -/
theorem law {D : Mat m (PrimeFiber.k p)} (two : (2 : PrimeFiber.k p) ≠ 0)
    (blocks : ∀ (U Z : Mat m (PrimeFiber.O p)) (t : PrimeFiber.O p)
      (X : Mat m ℂ_[p]), (red p).mapMatrix U = D →
      TracePole.Normalized U Z t X → Decomposition (red p) D ((red p).mapMatrix Z)) :
    TracePole.Law D :=
  fun U Z t X e z => (blocks U Z t X e z).moments two

theorem oriented_law {D : Mat m (PrimeFiber.k p)} (two : (2 : PrimeFiber.k p) ≠ 0)
    (blocks : ∀ (U Z : Mat m (PrimeFiber.O p)) (t : PrimeFiber.O p)
      (X : Mat m ℂ_[p]), (red p).mapMatrix U = D → TracePole.Normalized U Z t X →
        Decomposition (red p) D ((red p).mapMatrix Z) ∨
        Decomposition (red p) Dᵀ ((red p).mapMatrix Z)ᵀ) : TracePole.Law D := by
  intro U Z t X e h
  rcases blocks U Z t X e h with a|b
  · exact a.moments two
  · exact transpose_moments (b.moments two)

#print axioms law
#print axioms oriented_law
end SP03.SymmetricCut.Place.TraceUnit
end
