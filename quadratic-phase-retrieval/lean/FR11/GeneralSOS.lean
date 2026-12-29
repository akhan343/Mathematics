module

public import FR11.GeneralSpin

/-!
# A trace identity controlling the energy in a Clifford system

For H = xx* - yy*, K = xx* + yy* and D = 2H - tr(H)I, one has
DK + KD = 2 tr(K)H. When B² = tr(BH) I this gives the desired bound
by expanding the nonnegative quantity tr((D-B)² K).
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped ComplexConjugate ComplexOrder

namespace FR11.Stability

open Pauli

variable {d n : ℕ}

theorem trace_cast {H : Mat d} (h : H.IsHermitian) : ((trace H).re : ℂ) = trace H := by
  apply Complex.conj_eq_iff_re.mp
  rw [starRingEnd_apply, ← trace_conjTranspose, h.eq]

theorem trace_mul_cast {X H : Mat d} (hx : X.IsHermitian) (hh : H.IsHermitian) :
    ((trace (X*H)).re : ℂ) = trace (X*H) := by
  apply Complex.conj_eq_iff_re.mp
  rw [starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, hh.eq, hx.eq, trace_mul_comm]

theorem trace_normSq {X H : Mat d} (hx : X.IsHermitian) (hh : H.IsHermitian) :
    normSq (trace (X*H)) = (trace (X*H)).re ^ 2 := by
  calc
    _ = normSq ((trace (X*H)).re : ℂ) := by rw [trace_mul_cast hx hh]
    _ = _ := by rw [normSq_ofReal,sq]

theorem lift_square (x : Fin d → ℂ) : lift x * lift x = trace (lift x) • lift x := by
  rw [lift, vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_vecMulVec, dotProduct_comm x]

def center (H : Mat d) := (2 : ℂ) • H - trace H • 1

theorem center_hermitian {H : Mat d} (h : H.IsHermitian) : (center H).IsHermitian := by
  apply (h.smul (show IsSelfAdjoint (2 : ℂ) by simp [IsSelfAdjoint])).sub
  exact isHermitian_one.smul (Complex.conj_eq_iff_re.mpr (trace_cast h))

theorem anticommutator {X Y : Mat d} (hx : X * X = trace X • X)
    (hy : Y * Y = trace Y • Y) :
    center (X-Y) * (X+Y) + (X+Y) * center (X-Y) = (2 * trace (X+Y)) • (X-Y) := by
  have he : (X-Y) * (X+Y) + (X+Y) * (X-Y) =
      (2 : ℂ) • (trace X • X - trace Y • Y) := by
    simp only [sub_mul, mul_sub, add_mul, mul_add, hx, hy, two_smul]
    abel
  rw [center, sub_mul, mul_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, one_mul, mul_one, sub_add_sub_comm, ← smul_add, he, trace_sub,
    trace_add, mul_smul]
  simp only [two_smul, add_smul, smul_sub, sub_smul, smul_add]
  abel

theorem anticommutator_trace {D K H : Mat d}
    (he : D*K + K*D = (2*trace K) • H) (Z : Mat d) :
    trace (D*Z*K) + trace (Z*D*K) = (2*trace K) * trace (Z*H) := by
  have hh := congrArg trace (congrArg (fun X => Z * X) he)
  simp only [mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul] at hh
  rw [trace_mul_cycle, trace_mul_cycle, mul_assoc, mul_assoc, add_comm]
  exact hh

theorem sos_identity {D K H B : Mat d} (he : D*K + K*D = (2*trace K) • H)
    (hb : B*B = trace (B*H) • 1) :
    trace ((D-B)*(D-B)*K) = trace K * (trace (D*H) - trace (B*H)) := by
  have hd := anticommutator_trace he D
  have hbd := anticommutator_trace he B
  rw [sub_mul, mul_sub, mul_sub, sub_mul, sub_mul, sub_mul, hb, Matrix.smul_mul, one_mul,
    trace_sub, trace_sub, trace_sub, trace_smul, smul_eq_mul]
  linear_combination hd/2 - hbd

theorem sos_term {C : Mat d} (hc : C.IsHermitian) (x : Fin d → ℂ) :
    trace (C*C*lift x) = star (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
  rw [lift, mul_vecMulVec, trace_vecMulVec, dotProduct_comm, star_mulVec, hc.eq,
    ← dotProduct_mulVec, mulVec_mulVec]

theorem trace_lift_nonneg (x : Fin d → ℂ) : 0 ≤ (trace (lift x)).re := by
  rw [lift, trace_vecMulVec, dotProduct_comm]
  exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg x)).1

theorem trace_lift_pos {x : Fin d → ℂ} (hx : x ≠ 0) : 0 < (trace (lift x)).re := by
  refine lt_of_le_of_ne (trace_lift_nonneg x) ?_
  intro he
  have hh := trace_cast (lift_hermitian x)
  rw [← he, ofReal_zero, lift, trace_vecMulVec, dotProduct_comm] at hh
  exact hx (dotProduct_star_self_eq_zero.mp hh.symm)

theorem sos_nonneg {C : Mat d} (hc : C.IsHermitian) (x y : Fin d → ℂ) :
    0 ≤ (trace (C*C*(lift x + lift y))).re := by
  rw [mul_add, trace_add, add_re, sos_term hc, sos_term hc]
  exact add_nonneg (nonneg_iff.mp (dotProduct_star_self_nonneg _)).1
    (nonneg_iff.mp (dotProduct_star_self_nonneg _)).1

theorem center_trace {H : Mat d} (hh : H.IsHermitian) :
    (trace (center H * H)).re = 2 * frob H - (trace H).re ^ 2 := by
  rw [center, sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, trace_sub, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, frob_trace hh, sub_re]
  have he : (trace H * trace H).re = (trace H).re ^ 2 := by
    rw [← Complex.ofReal_re ((trace H).re ^ 2), ofReal_pow, trace_cast hh, sq]
  rw [he]
  simp

/-- The sum-of-squares estimate applies to every difference, including the origin. -/
theorem trace_bound {H B : Mat d} (hH : H ∈ differenceCone ℂ d)
    (hB : B.IsHermitian) (hb : B * B = trace (B*H) • 1) :
    (trace H).re ^ 2 + (trace (B*H)).re ≤ 2 * frob H := by
  obtain ⟨x,y,rfl⟩ := hH
  by_cases hz : x = 0 ∧ y = 0
  · have h0 : lift x - lift y = 0 := by rw [hz.1,hz.2,sub_self]
    simp [h0, frob_eq_zero.mpr (rfl : (0 : Mat d) = 0)]
  have hp : 0 < (trace (lift x + lift y)).re := by
    rw [trace_add, add_re]
    by_cases hx : x = 0
    · exact add_pos_of_nonneg_of_pos (trace_lift_nonneg x)
        (trace_lift_pos (fun hy => hz ⟨hx,hy⟩))
    · exact add_pos_of_pos_of_nonneg (trace_lift_pos hx) (trace_lift_nonneg _)
  have hh := (lift_hermitian x).sub (lift_hermitian y)
  have hk := (lift_hermitian x).add (lift_hermitian y)
  have hn := sos_nonneg ((center_hermitian hh).sub hB) x y
  rw [sos_identity (anticommutator (lift_square x) (lift_square y)) hb, mul_re,
    Complex.conj_eq_iff_im.mp (Complex.conj_eq_iff_re.mpr (trace_cast hk)),
    zero_mul, sub_zero, sub_re, center_trace hh] at hn
  linarith [nonneg_of_mul_nonneg_right hn hp]

namespace Spin

variable {G : Family ℂ d n}

def combination (G : Family ℂ d n) (g : Fin n → ℝ) : Mat d := ∑ i, g i • G i

theorem combination_hermitian (h : Spin G) (g : Fin n → ℝ) :
    (combination G g).IsHermitian := by
  unfold IsHermitian combination
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl (fun i _ => ((h.herm i).smul (IsSelfAdjoint.all _)).eq)

theorem combination_square (h : Spin G) (g : Fin n → ℝ) :
    combination G g * combination G g = (∑ i, g i ^ 2) • (1 : Mat d) := by
  let T := fun i j => (g i • G i) * (g j • G j)
  have anti (i j : Fin n) (hne : i ≠ j) : T i j = -(T j i) := by
    simp only [T, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h.anti i j hne,
      smul_neg, mul_comm (g i) (g j)]
  have diag (i : Fin n) : T i i = g i ^ 2 • (1 : Mat d) := by
    simp only [T, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h.squares, sq]
  have hs (i : Fin n) :
      ∑ j, (T i j + T j i) = g i ^ 2 • (1 : Mat d) + g i ^ 2 • (1 : Mat d) := by
    rw [Finset.sum_eq_single i, diag]
    · intro j _ hne
      rw [anti j i hne, add_neg_cancel]
    · simp
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hs i)
  simp only [Finset.sum_add_distrib, ← Finset.sum_smul] at he
  rw [Finset.sum_comm (f := fun i j => T j i), ← two_smul ℝ, ← two_smul ℝ] at he
  apply smul_right_injective _ (two_ne_zero (α := ℝ))
  simp only [combination, Matrix.sum_mul, Matrix.mul_sum]
  rw [Finset.sum_comm]
  exact he

def coefficients (G : Family ℂ d n) (H : Mat d) (i : Fin n) :=
  (trace (G i * H)).re

theorem combination_trace (h : Spin G) {H : Mat d} (hh : H.IsHermitian) :
    trace (combination G (coefficients G H) * H) =
      ((∑ i, coefficients G H i ^ 2 : ℝ) : ℂ) := by
  rw [combination, Matrix.sum_mul, trace_sum, ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul, trace_smul, Complex.real_smul, ofReal_pow, sq]
  exact congrArg ((coefficients G H i : ℂ) * ·) (trace_mul_cast (h.herm i) hh).symm

theorem bound (h : Spin G) {H : Mat d} (he : H ∈ differenceCone ℂ d) :
    (trace H).re ^ 2 + ∑ i, coefficients G H i ^ 2 ≤ 2 * frob H := by
  have hh : H.IsHermitian := by
    obtain ⟨x,y,rfl⟩ := he
    exact (lift_hermitian x).sub (lift_hermitian y)
  have hb := h.combination_hermitian (coefficients G H)
  have hs := h.combination_square (coefficients G H)
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hs
  have ht := h.combination_trace hh
  have hr := trace_bound he hb (hs.trans (congrArg (· • (1 : Mat d)) ht.symm))
  rwa [ht, ofReal_re] at hr

end Spin

end FR11.Stability
