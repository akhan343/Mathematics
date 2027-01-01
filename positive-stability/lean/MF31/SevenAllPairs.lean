module
public import MF31.SevenSquare
public import MF31.SevenBudget
public import MF31.SevenBalance
import all MF31.Dsmall

/-! # Exclusion of every repeated unstable conjugate pair under the cubic hypothesis -/
@[expose] public section
namespace MF31
open Matrix Finset
noncomputable section
local notation "V" => Fin 7
local notation "M" => Matrix V V ℝ

namespace SevenGraph

private theorem friendly_false (A : M) (h : IsP A) (r d : ℝ) (hd : 0 < d)
    (hrank : (A - r • 1).rank ≤ 4) (ha : ∀ i, d < A i i) (ht : A.trace = r+2*d)
    (hf : Friendly A) : False := by
  obtain ⟨J,j,k,hc,hj,hp,hn,hh⟩ := hf
  exact no_cover A h r d hrank hd ha (by linarith) J hc
    (fun i hi l hl => (hp i hi l hl).le) j k hj hn hh

private theorem switched (B : M) (h : IsP B) (r d g : ℝ) (hr : 0 < r) (hd : 0 < d)
    (hrank : (B - r • 1).rank ≤ 4) (ha : ∀ i, d < B i i) (ht : B.trace = r+2*d)
    (hm : mass B < 10*d^2) (he : B*B = d • B + r • B⁻¹ + g • 1)
    (hgood : ∀ i j, ¬bad B i j → 0 < B i j) : False := by
  have hc := Charge.few h hd ha hm hgood hr he
  rcases cover B (fun i => hd.trans (ha i)) hgood (Charge.no_three h hd ha hm hgood hr he hc)
    (Charge.no_four hd ha hc) with hf|hf
  · exact friendly_false B h r d hd hrank ha ht hf
  have hp : IsP Bᵀ := by
    intro S hs
    have hh := h S hs
    rw [Matrix.principalMinor_def] at hh ⊢
    rw [← Matrix.det_transpose] at hh
    exact hh
  refine friendly_false Bᵀ hp r d hd ?_ ha (by rw [trace_transpose]; exact ht) hf
  have heq : Bᵀ - r • 1 = (B - r • 1)ᵀ := by
    rw [transpose_sub,transpose_smul,transpose_one]
  rw [heq, rank_transpose]
  exact hrank

/-- The sign graph and the inverse identity rule out a larger range of
second coefficients than the five-row test alone. -/
theorem inverse_obstruction (A : M) (h : IsP A) (r d g : ℝ) (hr : 0 < r) (hd : 0 < d)
    (hrank : (A - r • 1).rank ≤ 4) (ha : ∀ i, d < A i i) (ht : A.trace = r+2*d)
    (hm : mass A < 10*d^2) (he : A*A = d • A + r • A⁻¹ + g • 1) : False := by
  obtain ⟨s,hs,hsg⟩ := balance A h d hd ha hm
  let D := diagonal s
  let B := D * A * D
  have hi : D * D = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [D,Matrix.one_apply,hij,hs]
  have entry (i j : V) : B i j = s i * A i j * s j := by
    simp [B,D,mul_diagonal,diagonal_mul]
  have diag (i : V) : B i i = A i i := by rw [entry,mul_right_comm,hs,one_mul]
  have prod (i j : V) : B i j * B j i = A i j * A j i := by
    rw [entry,entry]
    linear_combination A i j * A j i * s j^2 * hs i + A i j * A j i * hs j
  have hp : IsP B := by
    refine h.of_intertwining D ?_ ?_ ?_
    · intro x y hxy
      simpa only [mulVec_mulVec,hi,one_mulVec] using congrArg D.mulVec hxy
    · intro i j l hij hil
      simp [D,diagonal_apply] at hij hil
      grind
    · unfold B
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,one_mul]
  refine switched B hp r d g hr hd ?_ (fun i => by rw [diag];exact ha i) ?_ ?_ ?_ ?_
  · have eq : B - r • 1 = D * (A - r • 1) * D := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul,hi]
    rw [eq]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hrank)
  · exact (show B.trace = A.trace from sum_congr rfl (fun i _ => diag i)).trans ht
  · simpa only [mass,diag,prod] using hm
  · have hex (X Y : M) : (D * X * D) * (D * Y * D) = D * (X*Y) * D := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D D,hi,one_mul]
    have hb : B⁻¹ = D * A⁻¹ * D := by
      apply Matrix.inv_eq_right_inv
      unfold B
      rw [hex,Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (DSmall.full_pos h).ne'),
        mul_one,hi]
    rw [hb]
    unfold B
    rw [hex,he]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,mul_one,hi]
  · intro i j hne
    rw [entry]
    apply hsg
    simpa only [bad,prod] using hne

end SevenGraph

/-- A repeated unstable conjugate pair and a triple real eigenvalue are
impossible for an order-seven P²-matrix annihilated by the given cubic. -/
theorem seven_all_repeated (A : M) (h : IsP2 A) (r u : ℝ)
    (hr : 0 < r) (hu : 0 < u) (hu' : u < 2)
    (hc : (A - r • 1) * (A*A + u • A + 1) = 0)
    (ht : A.trace = 3*r - 2*u) (ht' : (A*A).trace = 3*r^2 + 2*(u^2-2)) : False := by
  obtain ⟨B,s,d,g,hb,hs,hd,rk,ha,htb,hm,he⟩ :=
    SevenGraph.reduce_repeated A h r u hr hu hu' hc ht ht'
  exact SevenGraph.inverse_obstruction B hb s d g hs hd rk ha htb hm he

end
end MF31

#print axioms MF31.seven_all_repeated
