module
public import SP03.SymTraceMiddle

/-! Reduce the trace difference with both commutator errors retained,
then transport the compressed traces to the ambient factorization. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.Adapt
open Matrix
set_option maxHeartbeats 800000
variable {i O K : Type} [Fintype i] [DecidableEq i] [Field K]
  [CommRing O] [IsDomain O] {t : O} {A B U W H E F : Matrix i i O}

theorem divide_reduced (ρ : O →+* K) (ht : t ≠ 0) (a : Aᵀ = A) (b : Bᵀ = B)
    (h : B * A = t • H) (u : U * B + B * Uᵀ = t • E)
    (w : A * W + Wᵀ * A = t • F) (n : ℕ) :
    (ρ.mapMatrix W * ρ.mapMatrix H^n * ρ.mapMatrix U * ρ.mapMatrix H).trace -
    (ρ.mapMatrix W * ρ.mapMatrix U * ρ.mapMatrix H^(n+1)).trace =
    (ρ.mapMatrix F * ρ.mapMatrix H^n * (ρ.mapMatrix U * ρ.mapMatrix B)).trace -
    ((ρ.mapMatrix W)ᵀ * ρ.mapMatrix A * ρ.mapMatrix H^n * ρ.mapMatrix E).trace := by
  have tr (M : Matrix i i O) : ρ M.trace = (ρ.mapMatrix M).trace :=
    AddMonoidHom.map_trace ρ M
  have v (M : Matrix i i O) : ρ.mapMatrix Mᵀ = (ρ.mapMatrix M)ᵀ := rfl
  have e := congrArg ρ (SymTraceMiddle.divide ht a b h u w n)
  simpa only [map_sub,tr,map_mul,map_pow,v] using e

variable {r : Type} [Fintype r] [DecidableEq r] {L R : Matrix i r K} {Y : Matrix i i K}

omit [DecidableEq i] [DecidableEq r] in
theorem factor_linear (D : Matrix i i K) (h : Y = L * Rᵀ) :
    (Y * Dᵀ).trace = (Rᵀ * Dᵀ * L).trace := by
  rw [h,Matrix.mul_assoc,trace_mul_comm L]

theorem factor_mixed (D J : Matrix i i K) (h : Y = L * Rᵀ) (n : ℕ) :
    (J * Y * J * Dᵀ * (Y * Dᵀ)^(2*n+1)).trace =
      (Rᵀ * J * Dᵀ * L * (Rᵀ * Dᵀ * L)^(2*n) * (Rᵀ * Dᵀ * J * L)).trace := by
  have e (a : ℕ) : (Y * Dᵀ)^(a+1) = L * (Rᵀ * Dᵀ * L)^a * Rᵀ * Dᵀ := by
    induction a with
    | zero => simp [h]
    | succ a ih =>
      rw [pow_succ _ (a+1),ih,pow_succ (Rᵀ * Dᵀ * L),h]
      simp only [Matrix.mul_assoc]
  rw [e,h]
  simpa only [Matrix.mul_assoc] using
    trace_mul_comm (J * L) (Rᵀ * J * Dᵀ * L * (Rᵀ * Dᵀ * L)^(2*n) * Rᵀ * Dᵀ)

#print axioms divide_reduced
#print axioms factor_mixed
end SP03.SymmetricCut.Place.Adapt
end
