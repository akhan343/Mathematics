import KE01.Reference

noncomputable section
open Matrix Finset
namespace KE01.Cubic

theorem dim_le_nnz {n : ℕ} {A : Mat n} (ha : IsUnit A.det) : n ≤ nnz A := by
  rw [← nnz_trans, nnz]
  have h (i : Fin n) : 1 ≤ rowWidth Aᵀ i := by
    apply card_pos.mpr
    by_contra hn
    have he : A *ᵥ Pi.single i 1 = 0 := by
      rw [mulVec_single_one]
      ext j
      by_contra h
      exact hn ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have hx := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr ha)
      (he.trans (mulVec_zero _).symm)
    simpa using congrFun hx i
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem round_bound {n d j : ℕ} {κ ε : ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ κ) (hn : κ ≤ n) (he : 0 < ε)
    (hj : 64*d*(n:ℝ)^2 ≤ (2:ℝ)^j * ε^2) :
    sufficient 1 d κ ε (2*d*⌈κ⌉₊*j) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hk' : 0 ≤ κ := by linarith
  have hq : quality 1 d κ ≤ 8 * d * κ^2 := by
    have : (1:ℝ) ≤ d*κ^2 := one_le_mul_of_one_le_of_one_le hd' (one_le_pow₀ hk)
    unfold quality
    push_cast
    linarith
  have hp : 0 < quality 1 d κ := by unfold quality; positivity
  have hb : 8*quality 1 d κ ≤ 64*d*(n:ℝ)^2 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk' hn 2)
      (Nat.cast_nonneg (α := ℝ) d)
    linarith
  have hlog : Real.log (8*quality 1 d κ / ε^2) ≤ (j : ℝ) := by
    refine (Real.log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mpr (hb.trans hj))).trans ?_
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    simpa [show (2:ℝ) - 1 = 1 by norm_num] using mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) j)
  have hs : Real.sqrt (2*quality 1 d κ) ≤ 4*d*κ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have := mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ (d:ℝ)^2 by nlinarith) (sq_nonneg κ)
    linarith
  have hr : (Real.sqrt (2*quality 1 d κ) + 1)/4 ≤ 2*d*(⌈κ⌉₊:ℝ) := by
    have hg := one_le_mul_of_one_le_of_one_le hd' hk
    have hl := mul_le_mul_of_nonneg_left (Nat.le_ceil κ) (Nat.cast_nonneg (α := ℝ) d)
    linarith
  unfold sufficient
  push_cast
  exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
    (mul_le_mul_of_nonneg_right hr (by positivity))

theorem total_uniform {n N d k c j : ℕ} (hn : 1 ≤ n) (hN : n ≤ N)
    (hd : 1 ≤ d) (hc : 1 ≤ c) (hk : c ≤ k) (hj : 1 ≤ j) :
    total n N d k (2*d*c*j) ≤ 256*d^3*j*(k^3 + N*c) := by
  have hk1 := hc.trans hk
  let X := d^3*j*k^3
  let Y := d^3*j*(N*c)
  have h1 : 1 ≤ X := by unfold X; exact Nat.succ_le_of_lt (by positivity)
  have h2 : N ≤ Y := by
    unfold Y
    exact le_trans (Nat.le_mul_of_pos_right N hc) (Nat.le_mul_of_pos_left _ (by positivity))
  have hd3 : d ≤ d^3 := by simpa using (pow_le_pow_right₀ hd (show 1 ≤ 3 by decide))
  have hk3 : k ≤ k^3 := by simpa using (pow_le_pow_right₀ hk1 (show 1 ≤ 3 by decide))
  have h3 : d*k ≤ X := by
    unfold X
    calc
      _ ≤ d^3*k^3 := by gcongr
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hj)
  have h4 : d^2*k^2 ≤ X := by
    unfold X
    calc
      _ ≤ d^3*k^3 := by gcongr <;> omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hj)
  have h5 : d^3*k^3 ≤ X :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hj)
  have h6 : n*d^2 ≤ Y := by
    calc
      _ ≤ N*d^3 := by gcongr; omega
      _ ≤ N*d^3*j*c := le_trans (Nat.le_mul_of_pos_right _ hj) (Nat.le_mul_of_pos_right _ hc)
      _ = _ := by unfold Y; ring
  have h7 : n*d ≤ Y := (Nat.mul_le_mul_left _ (show d ≤ d^2 by nlinarith)).trans h6
  have h8 : d*c*j*N ≤ Y := by unfold Y; rw [show d*c*j*N = d*j*(N*c) by ring]; gcongr
  have h9 : d*c*j*n ≤ Y := (Nat.mul_le_mul_left _ hN).trans h8
  have h10 : d*c*j ≤ Y := (Nat.le_mul_of_pos_right _ hn).trans h9
  have h11 : d^2*c*j*n ≤ Y := by
    unfold Y
    rw [show d^2*c*j*n = d^2*j*(n*c) by ring]
    gcongr; omega
  have h12 : d^3*c*j*k^2 ≤ X := by
    unfold X
    calc
      _ ≤ d^3*k*j*k^2 := by gcongr
      _ = _ := by ring
  unfold total inverseCost stepCost workBound
  dsimp only
  unfold X Y at *
  linarith


def doublings (n : ℕ) (ε : ℝ) := ⌈Real.log (n / ε) / Real.log 2⌉₊

theorem doubling_spec {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (he : 0 < ε) (he' : ε < 1/2) :
    n ≤ (2:ℝ)^(doublings n ε) * ε ∧
    (doublings n ε : ℝ) ≤ 1 + 2 * Real.log (n/ε) ∧
    ∀ j : ℕ, n ≤ (2:ℝ)^j * ε → doublings n ε ≤ j := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 < (n:ℝ)/ε := (lt_div_iff₀ he).mpr (by linarith)
  have hl := Real.log_pos hx
  have h₂ : 0 < Real.log 2 := by exact Real.log_pos (by norm_num)
  have heq (j : ℕ) : doublings n ε ≤ j ↔ n ≤ (2:ℝ)^j * ε := by
    rw [doublings, Nat.ceil_le, div_le_iff₀ h₂, ← Real.log_pow,
      Real.log_le_log_iff (by linarith) (by positivity), div_le_iff₀ he]
  refine ⟨(heq _).mp le_rfl, ?_, fun j => (heq j).mpr⟩
  have ht := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
  have hb : Real.log (n/ε) / Real.log 2 ≤ 2 * Real.log (n/ε) := by
    rw [div_le_iff₀ h₂]
    linarith [mul_le_mul_of_nonneg_left ht hl.le]
  exact (Nat.ceil_lt_add_one (div_nonneg hl.le h₂.le)).le.trans (by linarith)

def steps (n d : ℕ) (κ ε : ℝ) := 2*d*⌈κ⌉₊*(6+3*doublings n ε)

theorem steps_sufficient {n d : ℕ} {κ ε : ℝ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hk : 1 ≤ κ) (hkn : κ ≤ n) (he : 0 < ε) (he' : ε < 1/2) :
    sufficient 1 d κ ε (steps n d κ ε) := by
  let u := (2:ℝ)^(doublings n ε)
  have hn : (n:ℝ) ≤ u*ε := (doubling_spec (hd.trans hdn) he he').1
  have hu : 0 ≤ u := by unfold u; positivity
  have hj : (d:ℝ) ≤ u :=
    (Nat.cast_le.mpr hdn).trans (hn.trans (mul_le_of_le_one_right hu (by linarith)))
  apply round_bound hd hk hkn he
  rw [pow_add, mul_comm 3, pow_mul]
  change 64 * (d:ℝ) * (n:ℝ)^2 ≤ 2^6 * u^3 * ε^2
  calc
    _ ≤ 64 * u * (u*ε)^2 := by gcongr
    _ = _ := by ring

/-- A uniform deterministic arithmetic theorem in the column-sparse regime.
The charge y.ops covers selection arithmetic, sparse Gram accumulation, actual
cubic inversion, all CG iterations and reconstruction. Computing the control
integers takes a separate doubling and ceiling loop, as detailed in the paper. -/
theorem sparse_solver {n k d : ℕ} {A : Mat n} {κ ε : ℝ}
    (hA : IsUnit A.det) (hd : Thin A d) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hkn : k < n) (hk : 1 ≤ κ) (hκ : κ ≤ k)
    (htail : sv A k ≤ κ * sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2)
    (b : Vec n) :
    let y := reference A b d k (steps n d κ ε)
    len2 (A *ᵥ y.val - b) ≤ ε^2 * len2 b ∧
    (y.ops:ℝ) ≤ 4608 * d^3 * (1 + Real.log (n / ε)) * ((k:ℝ)^3 + nnz A * κ) := by
  have hn := hd1.trans hdn
  have ht := steps_sufficient hd1 hdn hk (hκ.trans (Nat.cast_le.mpr hkn.le)) he he'
  obtain ⟨hm,hcost⟩ := reference_spec hA hd htail he ht b
  refine ⟨hm, ?_⟩
  have hck : 1 ≤ ⌈κ⌉₊ := Nat.ceil_le.mp (show ⌈(1:ℝ)⌉₊ ≤ ⌈κ⌉₊ from Nat.ceil_mono hk)
    |> (fun h => by exact_mod_cast h)
  have hu := hcost.trans (total_uniform hn (dim_le_nnz hA) hd1 hck
    (Nat.ceil_le.mpr hκ) (by omega))
  refine (Nat.cast_le (α := ℝ) |>.mpr hu).trans ?_
  push_cast
  have hj := (doubling_spec hn he he').2.1
  have hc : (⌈κ⌉₊:ℝ) ≤ 2*κ := (Nat.ceil_lt_add_one (by linarith : 0 ≤ κ)).le.trans (by linarith)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by rw [le_div_iff₀ he]; linarith)
  have hp : 0 ≤ 1 + Real.log (n / ε) := by linarith [Nat.cast_nonneg (α := ℝ) (doublings n ε)]
  calc
    _ ≤ 256 * (d:ℝ)^3 * (9 * (1 + Real.log (n / ε))) *
         (2 * ((k:ℝ)^3 + nnz A * κ)) := by
      gcongr
      · linarith
      · linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (nnz A)),
          (by positivity : 0 ≤ (k:ℝ)^3)]
    _ = _ := by ring

end KE01.Cubic
