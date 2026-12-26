module
public import SP03.SymTraceUnitAssembly
public import SP03.SymTraceMiddle
public import SP03.SymTracePlaceLeading

/-! Combine the integral middle block and two reduced unit blocks into
the trace condition for an SP03 leading matrix. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TraceUnit
open Matrix Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 1000000

variable {O K i j k r : Type} [CommRing O] [Field K]
  [Fintype i] [Fintype j] [Fintype k] [Fintype r]
  [DecidableEq i] [DecidableEq j] [DecidableEq k] [DecidableEq r]

/-- Integral middle block. Its reduced anticommutation identity and the
two commutator errors suffice, with no trace hypothesis. -/
structure Lift (ρ : O →+* K) (p : Layer j K) where
  t : O
  ne : t ≠ 0
  A : Matrix j j O
  B : Matrix j j O
  U : Matrix j j O
  W : Matrix j j O
  H : Matrix j j O
  E : Matrix j j O
  F : Matrix j j O
  symA : Aᵀ = A
  symB : Bᵀ = B
  product : B * A = t • H
  left : U * B + B * Uᵀ = t • E
  right : A * W + Wᵀ * A = t • F
  smallA : ρ.mapMatrix A = 0
  smallB : ρ.mapMatrix B = 0
  inv : IsUnit (ρ.mapMatrix U)
  anti : p.T * ρ.mapMatrix U = -(ρ.mapMatrix U * p.T)
  reduced : p.T = ρ.mapMatrix H
  x : p.X = p.T * ρ.mapMatrix U
  c : p.C = -(ρ.mapMatrix W * p.T)

/-- The linear-algebra data from the three adapted subquotients of the
factorization in SYM_FOUR.md. Here D is the original datum. -/
structure Schur (ρ : O →+* K) (i j k : Type)
    [Fintype i] [Fintype j] [Fintype k]
    [DecidableEq i] [DecidableEq j] [DecidableEq k]
    (J Y D : Matrix r r K) where
  L : Matrix r (i ⊕ (j ⊕ k)) K
  R : Matrix (i ⊕ (j ⊕ k)) r K
  factor : Y = L * R
  p : Layer (i ⊕ (j ⊕ k)) K
  t : p.T = R * Dᵀ * L
  c : p.C = R * J * Dᵀ * L
  x : p.X = R * Dᵀ * J * L
  l : Layer i K
  m : Layer j K
  q : Layer k K
  rest : Layer (j ⊕ k) K
  top : Split p l rest
  bottom : Split rest m q
  U : Matrix i i K
  B : Matrix i i K
  W : Matrix k k K
  A : Matrix k k K
  first : First l U B
  mid : Lift ρ m
  last : Last q W A

variable [IsDomain O] {ρ : O →+* K}

theorem Lift.middle {p : Layer j K} (f : Lift ρ p) (two : (2 : K) ≠ 0) :
    Middle p (ρ.mapMatrix f.U) (ρ.mapMatrix f.W) := by
  refine ⟨f.inv, f.anti, f.x, f.c, ?_⟩
  have a := f.anti
  rw [f.reduced] at a ⊢
  exact SymTraceMiddle.vanish ρ two f.ne f.symA f.symB f.product f.left f.right
    f.smallA f.smallB a

theorem Schur.traces {J Y D : Matrix r r K} (h : Schur ρ i j k J Y D)
    (two : (2 : K) ≠ 0) :
    (Y * Dᵀ).trace = 0 ∧
      ∀ n : ℕ, (J * Y * J * Dᵀ * (Y * Dᵀ) ^ (2*n+1)).trace = 0 :=
  assembly (isUnit_iff_ne_zero.mpr two) h.factor h.t h.c h.x h.top h.bottom
    h.first (h.mid.middle two) h.last

theorem Schur.moments {m : ℕ} {Y D : Mat m K}
    (h : Schur ρ i j k (J₀ m K) Y D) (two : (2 : K) ≠ 0) :
    TracePole.Moments D Y := by
  obtain ⟨lin, all⟩ := h.traces two
  refine ⟨lin, Or.inr ⟨?_, ?_⟩⟩
  · simpa only [Nat.mul_zero, Nat.zero_add, pow_one] using all 0
  · exact all 1

#print axioms Schur.traces
#print axioms Schur.moments
end SP03.SymmetricCut.Place.TraceUnit
end
