module

public import MF31.SevenGraph
public import Mathlib.LinearAlgebra.Trace
import all MF31.FiveRows
import all MF31.Dsmall

/-!
# A repeated conjugate pair in order seven

An annihilating cubic and its first two trace moments specify a
semisimple spectral pattern. The inverse-square diagonal gives a
lower bound on the diagonal of A. Projection onto the real root gives
the rank hypothesis required for the five-row obstruction.
-/
@[expose] public section

namespace MF31
open Matrix
noncomputable section

namespace SevenRepeated
open SevenGraph

private abbrev M := Matrix (Fin 7) (Fin 7) ℝ

private theorem mass_eq (A : M) : mass A = A.trace^2 - (A*A).trace := by
  simp only [mass, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => A j j * A i i)]

private theorem mass_pos (A : M) (h : IsP A) : 0 < mass A := by
  have hnn (i j : Fin 7) : 0 ≤ A i i * A j j - A i j * A j i := by
    by_cases hij : i = j
    · simp [hij]
    exact (sub_pos.mpr (FiveRows.pair h hij)).le
  exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j))
    ⟨0,Finset.mem_univ _,Finset.sum_pos' (fun j _ => hnn 0 j)
      ⟨1,Finset.mem_univ _,sub_pos.mpr (FiveRows.pair h (by decide : (0 : Fin 7) ≠ 1))⟩⟩

private theorem inverse_diag (A : M) (h : IsP A) (i : Fin 7) : 0 < A⁻¹ i i := by
  have ha : 0 < A.adjugate i i := by
    rw [adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul]
    simp only [neg_one_sq, one_pow, one_mul]
    exact DSmall.minor_pos h (⟨i.succAbove, Fin.succAbove_right_injective⟩ : Fin 6 ↪ Fin 7)
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
  exact mul_pos (inv_pos.mpr (DSmall.full_pos h)) ha

private theorem diagonal_bound (A : M) (h : IsP2 A) (r u : ℝ)
    (hr : 1 ≤ r) (hu : 1 ≤ u)
    (hc : (A - r • 1) * (A*A + u • A + 1) = 0) (i : Fin 7) :
    r-u < A i i := by
  have ha : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr
    (DSmall.full_pos h.1).ne')
  have hcancel (B : M) : B * A * A⁻¹ = B := by rw [Matrix.mul_assoc,ha,mul_one]
  have h0 := congrArg (fun X : M => X * A⁻¹ * A⁻¹) hc
  simp only [sub_mul,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    mul_one,one_mul,← Matrix.mul_assoc, hcancel,ha,zero_mul] at h0
  have hi := congrArg (fun X : M => X i i) h0
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply_eq, Matrix.zero_apply] at hi
  have hb := inverse_diag A h.1 i
  have hd := inverse_diag (A*A) h.2 i
  rw [Matrix.mul_inv_rev] at hd
  have hp := mul_pos (by linarith : 0 < r) hd
  have hq := mul_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hr hu)) hb.le
  linarith only [hp,hq,hi]

private theorem rank_trace (P : M) (hp : P*P=P) : P.trace = (P.rank : ℝ) := by
  have hi : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin.comp P.mulVecLin = P.mulVecLin
    rw [← Matrix.mulVecLin_mul, hp]
  have he := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  rw [Matrix.finrank_range_mulVecLin, ← Matrix.toLin'_apply', Matrix.trace_toLin'_eq] at he
  exact he

private theorem rank_bound (A : M) (r u : ℝ) (hr : 1 ≤ r) (hu : 1 ≤ u)
    (hc : (A - r • 1) * (A*A + u • A + 1) = 0)
    (ht : A.trace = 3*r - 2*u) (ht' : (A*A).trace = 3*r^2 + 2*(u^2-2)) :
    (A - r • 1).rank ≤ 4 := by
  let d := r^2 + u*r + 1
  have hd : 0 < d := by
    have : 0 < r := by linarith
    have : 0 < u := by linarith
    unfold d
    positivity
  let P := d⁻¹ • (A*A + u • A + 1)
  have h0 : (A - r • 1) * P = 0 := by
    rw [show P = _ from rfl,Matrix.mul_smul,hc,smul_zero]
  have hap : A * P = r • P := by
    rw [sub_mul,Matrix.smul_mul,one_mul,sub_eq_zero] at h0
    exact h0
  have hp : P * P = P := by
    have h1 : (A*A + u • A + 1) * P = d • P := by
      rw [add_mul,add_mul, Matrix.smul_mul, Matrix.mul_assoc, hap, Matrix.mul_smul, hap, one_mul,
        smul_smul r r P,smul_smul u r P,← add_smul]
      rw [show d = r*r + u*r + 1 from by simp [d,sq],add_smul (r*r + u*r) 1 P,one_smul]
    change (d⁻¹ • (A*A + u • A + 1)) * P = P
    rw [Matrix.smul_mul, h1, inv_smul_smul₀ hd.ne']
  have htr : P.trace = 3 := by
    unfold P
    rw [trace_smul,trace_add,trace_add,trace_smul,trace_one,ht,ht',
      Fintype.card_fin,smul_eq_mul,smul_eq_mul]
    norm_num
    field_simp
    unfold d
    ring
  have hrank : P.rank = 3 := by
    rw [rank_trace P hp] at htr
    exact_mod_cast htr
  have hbound := rank_mul_ge (A - r • 1) P
  rw [h0, rank_zero, hrank, Fintype.card_fin] at hbound
  omega

end SevenRepeated

open SevenRepeated

theorem seven_repeated_ge_one (A : Matrix (Fin 7) (Fin 7) ℝ) (h : IsP2 A) (r u : ℝ)
    (hr : 1 ≤ r) (hu : 1 ≤ u) (hu' : u < 2)
    (hc : (A - r • 1) * (A*A + u • A + 1) = 0)
    (ht : A.trace = 3*r - 2*u) (ht' : (A*A).trace = 3*r^2 + 2*(u^2-2)) : False := by
  have hm : SevenGraph.mass A = 6*(r-u)^2 + 4*(1-u^2) := by
    rw [mass_eq,ht,ht']
    ring
  have hd : 0 < r-u := by
    by_contra! hle
    have hp := mass_pos A h.1
    rw [hm] at hp
    have hsq : (r-u)^2 ≤ (1-u)^2 := by nlinarith
    have hnn : (u-1)*(5-u) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact SevenGraph.impossible A h.1 r (r-u) (by linarith) hd (rank_bound A r u hr hu hc ht ht')
    (diagonal_bound A h r u hr hu hc) (by linarith) (by rw [hm]; nlinarith)

theorem IsP.inv {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (h : IsP A) :
    IsP A⁻¹ := by
  have ha := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (DSmall.full_pos h).ne')
  refine IsP.of_sign fun x hx => ?_
  have hi : A *ᵥ (A⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec,ha,one_mulVec]
  have hn : A⁻¹ *ᵥ x ≠ 0 := by
    intro h0
    rw [h0,mulVec_zero] at hi
    exact hx hi.symm
  obtain ⟨i,he⟩ := h.sign _ hn
  rw [hi,mul_comm] at he
  exact ⟨i,he⟩

theorem IsP2.inv {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (h : IsP2 A) :
    IsP2 A⁻¹ :=
  ⟨h.1.inv, by rw [← Matrix.mul_inv_rev]; exact h.2.inv⟩

namespace SevenRepeated
private theorem reverse (A : M) (h : IsP A) (r u : ℝ) (hr : 0 < r)
    (hc : (A - r • 1) * (A*A + u • A + 1) = 0)
    (ht : A.trace = 3*r - 2*u) (ht' : (A*A).trace = 3*r^2 + 2*(u^2-2)) :
    (A⁻¹ - r⁻¹ • 1) * (A⁻¹*A⁻¹ + u • A⁻¹ + 1) = 0 ∧
    (A⁻¹).trace = 3*r⁻¹ - 2*u ∧
    (A⁻¹*A⁻¹).trace = 3*(r⁻¹)^2 + 2*(u^2-2) := by
  have ha : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (DSmall.full_pos h).ne')
  have hcancel (B : M) : B * A * A⁻¹ = B := by rw [Matrix.mul_assoc,ha,mul_one]
  have h1 := congrArg (fun X : M => X * A⁻¹) hc
  have h2 := congrArg (fun X : M => X * A⁻¹ * A⁻¹) hc
  have h3 := congrArg (fun X : M => X * A⁻¹ * A⁻¹ * A⁻¹) hc
  simp only [sub_mul,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    mul_one,one_mul,← Matrix.mul_assoc, hcancel,ha,zero_mul] at h1 h2 h3 ⊢
  have t1 := congrArg Matrix.trace h1
  have t2 := congrArg Matrix.trace h2
  simp only [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,
    Matrix.trace_zero,Fintype.card_fin,smul_eq_mul,ht,ht',Nat.cast_ofNat] at t1 t2
  refine ⟨?_,?_,?_⟩
  · ext i j
    have hi := congrArg (fun X : M => X i j) h3
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.zero_apply] at hi ⊢
    field_simp
    linarith
  · field_simp
    linarith
  · field_simp
    linarith [congrArg (r * ·) t2,congrArg ((r*u-1) * ·) t1]
end SevenRepeated

/-- An annihilating cubic excludes nontrivial Jordan blocks. The two
trace identities encode multiplicities three, two and two. -/
theorem seven_repeated (A : Matrix (Fin 7) (Fin 7) ℝ) (h : IsP2 A) (r u : ℝ)
    (hr : 0 < r) (hu : 1 ≤ u) (hu' : u < 2)
    (hc : (A - r • 1) * (A*A + u • A + 1) = 0)
    (ht : A.trace = 3*r - 2*u) (ht' : (A*A).trace = 3*r^2 + 2*(u^2-2)) : False := by
  rcases le_total 1 r with hle | hle
  · exact seven_repeated_ge_one A h r u hle hu hu' hc ht ht'
  obtain ⟨hi,ht1,ht2⟩ := SevenRepeated.reverse A h.1 r u hr hc ht ht'
  exact seven_repeated_ge_one A⁻¹ h.inv r⁻¹ u
    (one_le_inv₀ hr |>.mpr hle) hu hu' hi ht1 ht2

end
end MF31

#print axioms MF31.seven_repeated
