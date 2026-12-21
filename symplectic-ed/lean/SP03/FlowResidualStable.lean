module
public import SP03.FlowResidualCoeff

/-! High order independent changes preserve any finite collection of Newton certificates. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.Residual
open Matrix DiagonalLoss PrimeLift FlowPole
set_option maxHeartbeats 2500000

open Polynomial
variable {P : FlowPole.Data} {L : M} {j k n : ℕ}

def changeEnd (P : FlowPole.Data) (n : ℕ) (A : M) := P + z^n • constant A
def trunc (m : ℕ) := Ideal.Quotient.mk (Ideal.span ({z^m} : Set Ring))

theorem same {x y : Ring} (h : trunc n x = trunc n y) {r : ℕ} (b : r<n) :
    x.coeff r=y.coeff r := by
  rw [← sub_eq_zero,← coeff_sub]
  have t : z^n ∣ x-y := by
    rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact h
  exact X_pow_dvd_iff.mp t _ b

theorem erase {a : ℕ} (h : a ≤ 12*n) (P : FlowPole.Data) (V : M) :
    (trunc a).mapMatrix (ramify (changeEnd P n V)) =
      (trunc a).mapMatrix (ramify P) := by
  have e : trunc a ((z^12)^n) = 0 := by
    rw [trunc,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,← pow_mul]
    exact pow_dvd_pow z h
  let φ := (Polynomial.aeval (z^12) : Ring →ₐ[ℂ] Ring).toRingHom
  have p : φ z=z^12 := aeval_X _
  change (trunc a).mapMatrix (φ.mapMatrix (P + z^n • constant V)) = _
  have g {K : Type} [CommRing K] (T : Mat 4 K) : (0:K) • T = 0 := zero_smul _ _
  rw [map_add,map_scaling,map_pow,p,map_add,map_scaling,e,g,add_zero]
  rfl

theorem keep_det {x y : Ring} (h : trunc (2*j+1) x = trunc (2*j+1) y)
    (v : ∀ i<j, y.coeff i=0) (r : y.coeff j ≠ 0) :
    (∀ i<j, x.coeff i=0) ∧ x.coeff j ≠ 0 := by
  exact ⟨fun i m => (same h (show i<2*j+1 by omega)).trans (v i m),
    (same h (show j<2*j+1 by omega)).trans_ne r⟩

theorem CoeffTest.stable (h : CoeffTest P L k) :
    ∃ N, ∀ n : ℕ, N ≤ n → ∀ V : M, CoeffTest (changeEnd P n V) L k := by
  obtain ⟨j,A,w,v,r⟩ := h
  refine ⟨2*j+1,fun n b V => ⟨j,A,?_⟩⟩
  have a : (trunc (2*j+1)).mapMatrix (ramify (changeEnd P n V)) =
      (trunc (2*j+1)).mapMatrix (ramify P) := erase (by omega) _ _
  have t : (trunc (2*j+1)).mapMatrix (homogenized (z^k) (ramify (changeEnd P n V)) (constant L + z • A)) =
      (trunc (2*j+1)).mapMatrix (homogenized (z^k) (ramify P) (constant L + z • A)) := by
    rw [homogenized_map,homogenized_map,a]
  have l : (trunc (2*j+1)) (jac (z^k • ramify (changeEnd P n V)) (constant L + z • A)).det =
      (trunc (2*j+1)) (jac (z^k • ramify P) (constant L + z • A)).det := by
    rw [RingHom.map_det,RingHom.map_det,jac_map,jac_map,map_scaling,map_scaling,a]
  constructor
  case right =>
    exact @keep_det j (jac (z^k • ramify (changeEnd P n V)) (constant L + z • A)).det
      (jac (z^k • ramify P) (constant L + z • A)).det l v r
  · intro i u m q
    have e : (trunc (2*j+1)) (homogenized (z^k) (ramify (changeEnd P n V)) (constant L + z • A) i u) =
        (trunc (2*j+1)) (homogenized (z^k) (ramify P) (constant L + z • A) i u) :=
      congrArg (fun B => B i u) t
    exact (@same (2*j+1) (homogenized (z^k) (ramify (changeEnd P n V)) (constant L + z • A) i u)
      (homogenized (z^k) (ramify P) (constant L + z • A) i u) e _ q).trans (w i u m q)

end SP03.Series.DiagPhase.Residual
end
