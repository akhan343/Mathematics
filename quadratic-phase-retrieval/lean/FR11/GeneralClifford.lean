module

public import FR11.GeneralOptimal
public import Mathlib.LinearAlgebra.Trace

/-!
# The divisibility constraint for a system of anticommuting involutions

The elementary proof builds a sequence of simultaneous spectral projectors.
Each new pair of generators halves the trace.
-/

@[expose] public section

noncomputable section

open Matrix Complex

namespace FR11.Stability

open Pauli

variable {d m n : ℕ}

structure Involutions (G : Family ℂ d n) : Prop where
  squares : ∀ i, G i * G i = 1
  anti : ∀ i j, i ≠ j → G i * G j = -(G j * G i)

theorem idempotent_trace {P : Mat d} (hp : P*P = P) : ∃ r : ℕ, trace P = r := by
  have he : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P ∘ₗ Matrix.toLin' P = Matrix.toLin' P
    rw [← Matrix.toLin'_mul, hp]
  refine ⟨Module.finrank ℂ (Matrix.toLin' P).range, ?_⟩
  rw [← Matrix.trace_toLin'_eq]
  exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he).trace

def halfProjector (J : Mat d) : Mat d := ((1 / 2 : ℂ) • (1 + J))

theorem half_idempotent {J : Mat d} (hJ : J*J = 1) :
    halfProjector J * halfProjector J = halfProjector J := by
  have h : (1 + J) * (1 + J) = (2 : ℂ) • (1 + J) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hJ,
      two_smul, add_comm J (1 : Mat d)]
  rw [halfProjector, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul]
  norm_num

theorem half_comm {J T : Mat d} (h : T * J = J * T) :
    T * halfProjector J = halfProjector J * T := by
  rw [halfProjector, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    h, Matrix.one_mul, Matrix.mul_one]

theorem double_neg {J X Y : Mat d} (hx : J * X = -(X * J))
    (hy : J * Y = -(Y * J)) : J * (X * Y) = (X * Y) * J := by
  rw [← mul_assoc, hx, neg_mul, mul_assoc, hy, mul_neg, neg_neg, mul_assoc]

theorem anti_trace {X Y : Mat d} (hx : X * X = 1) (ha : X * Y = -(Y * X)) :
    trace Y = 0 := by
  have h : trace Y = -trace Y := by
    calc
      _ = trace (Y * X * X) := by rw [mul_assoc, hx, mul_one]
      _ = trace (X * Y * X) := trace_mul_cycle _ _ _
      _ = _ := by rw [ha, neg_mul, mul_assoc, hx, mul_one, trace_neg]
  linear_combination h / 2

theorem pair_projector {X Y P : Mat d}
    (hx : X * X = 1) (hy : Y * Y = 1) (ha : X * Y = -(Y * X))
    (hp : P * P = P) (hxp : X * P = P * X) (hyp : Y * P = P * Y) :
    let Q := halfProjector (I • (X * Y)) * P
    Q * Q = Q ∧ 2 * trace Q = trace P := by
  let J := I • (X * Y)
  have hj : J * J = 1 := by
    unfold J
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    have hxy : Y * X = -(X * Y) := by rw [ha, neg_neg]
    rw [← mul_assoc, mul_assoc X Y X, hxy, mul_neg, neg_mul, ← mul_assoc, hx,
      one_mul, hy, neg_neg]
  have hc : P * J = J * P := by
    unfold J
    rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, ← hxp, mul_assoc, ← hyp, mul_assoc]
  have ht : trace (J * P) = 0 := by
    apply anti_trace hx
    have hxj : X * J = -(J * X) := by
      unfold J
      rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, hx, one_mul, ha, neg_mul,
        mul_assoc, hx, mul_one, smul_neg, neg_neg]
    rw [← mul_assoc, hxj, neg_mul, mul_assoc, hxp, mul_assoc]
  change halfProjector J * P * (halfProjector J * P) = halfProjector J * P ∧ _
  constructor
  · rw [← mul_assoc, mul_assoc _ P _, half_comm hc, ← mul_assoc, half_idempotent hj,
      mul_assoc, hp]
  · change 2 * trace (halfProjector J * P) = trace P
    rw [halfProjector, Matrix.smul_mul, Matrix.add_mul, one_mul, trace_smul,
      trace_add, ht, smul_eq_mul]
    ring

theorem even_of_generator {X : Mat d} (hx : X*X = 1) (ht : trace X = 0) :
    2 ∣ d := by
  obtain ⟨r,hr⟩ := idempotent_trace (half_idempotent hx)
  refine ⟨r, Nat.cast_injective (R := ℂ) ?_⟩
  rw [Nat.cast_mul, Nat.cast_ofNat, ← hr, halfProjector, trace_smul,
    trace_add, ht, trace_one, Fintype.card_fin, smul_eq_mul]
  ring

/-- The auxiliary commutation statement lets the induction consume a
fresh pair of generators at every step. -/
theorem Involutions.projector {G : Family ℂ d n} (hG : Involutions G)
    (k : ℕ) (hn : 2*k ≤ n) :
    ∃ P : Mat d, P*P = P ∧ 2^k * trace P = (d : ℂ) ∧
      ∀ T : Mat d, ((∀ i, T * G i = G i * T) ∨
        (∀ i, T * G i = -(G i * T))) → T * P = P * T := by
  induction k generalizing n with
  | zero =>
    exact ⟨1, one_mul _, by simp, fun T _ => by rw [mul_one, one_mul]⟩
  | succ k ih =>
    match n with
    | 0 | 1 => omega
    | n+2 =>
      let B : Family ℂ d n := fun i => G i.succ.succ
      have hb : Involutions B := by
        refine ⟨fun _ => hG.squares _, ?_⟩
        intro i j hij
        exact hG.anti _ _ (by simpa using hij)
      obtain ⟨P,hp,ht,hc⟩ := ih hb (by omega)
      have h0 : G 0 * P = P * G 0 := by
        apply hc
        right
        intro i
        exact hG.anti _ _ (Ne.symm (Fin.succ_ne_zero _))
      have h1 : G 1 * P = P * G 1 := by
        apply hc
        right
        intro i
        exact hG.anti _ _ (by simp [Fin.ext_iff])
      have hr := pair_projector (hG.squares 0) (hG.squares 1)
        (hG.anti 0 1 (by simp)) hp h0 h1
      refine ⟨halfProjector (I • (G 0 * G 1)) * P, hr.1, ?_, ?_⟩
      · rw [pow_succ, mul_assoc, hr.2, ht]
      · intro T hT
        have hTP : T * P = P * T :=
          hc T (hT.imp (fun h i => h i.succ.succ) (fun h i => h i.succ.succ))
        have hTQ : T * (G 0 * G 1) = (G 0 * G 1) * T := by
          rcases hT with h | h
          · rw [← mul_assoc, h 0, mul_assoc, h 1, mul_assoc]
          · exact double_neg (h 0) (h 1)
        have hTJ : T * (I • (G 0 * G 1)) = (I • (G 0 * G 1)) * T := by
          rw [Matrix.mul_smul, hTQ, Matrix.smul_mul]
        rw [← mul_assoc, half_comm hTJ, mul_assoc, hTP, mul_assoc]

theorem Involutions.divisor {G : Family ℂ d n} (hG : Involutions G)
    (k : ℕ) (hn : 2*k ≤ n) : 2^k ∣ d := by
  obtain ⟨P,hp,ht,_⟩ := hG.projector k hn
  obtain ⟨r,hr⟩ := idempotent_trace hp
  refine ⟨r, Nat.cast_injective (R := ℂ) ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hr, ht]

end FR11.Stability
