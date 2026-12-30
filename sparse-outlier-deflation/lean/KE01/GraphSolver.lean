import KE01.Layered

/-! Automatic choice of a plan. Only zero patterns and integer controls
are needed to check each candidate, as shown by plan_test. -/
noncomputable section
open Matrix Finset
namespace KE01.Peel
variable {n t l : ℕ}

theorem trivial_density (A : Mat n) : Density A n := by
  intro R C
  have he (i : Fin n) (hi : i ∉ R) : rowWidth (cut A R C) i = 0 := by
    simp [rowWidth, cut_apply, hi]
  unfold nnz
  rw [← sum_subset (subset_univ R) (fun i _ hi => he i hi)]
  calc
    _ ≤ ∑ _i ∈ R, n := sum_le_sum fun _ _ => (card_le_univ _).trans_eq (Fintype.card_fin _)
    _ = n*R.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left n (Nat.le_add_right _ _)

def hits (p : Plan n l) (i j : Fin n) : ℕ :=
  (univ.filter fun b => i ∈ p.rows b ∧ j ∈ p.cols b).card

theorem plan_test (p : Plan n l) (A : Mat n) (d : ℕ) :
    p.Valid A d ↔ (∀ i j, A i j ≠ 0 → hits p i j = 1) ∧
      ∀ b, Thin (p.block A b) d := by
  have he (i j : Fin n) :
      (∑ b, orient (p.flip b) (p.block A b)) i j = (hits p i j:ℝ) * A i j := by
    have h (b : Fin l) : orient (p.flip b) (p.block A b) i j =
        if i ∈ p.rows b ∧ j ∈ p.cols b then A i j else 0 := by
      rw [← cut_apply]
      cases e : p.flip b <;> simp [Plan.block, orient, e, cut, colCut]
    rw [Matrix.sum_apply]
    simp_rw [h]
    rw [← sum_filter]
    simp [hits]
  unfold Plan.Valid
  refine and_congr_left' ⟨fun h i j hij => ?_, fun h => ?_⟩
  · have hh := congrArg (fun M : Mat n => M i j) h
    rw [he] at hh
    exact_mod_cast (mul_right_cancel₀ hij (hh.symm.trans (one_mul _).symm))
  · ext i j
    rw [he]
    by_cases hij : A i j = 0
    · simp [hij]
    · simp [h i j hij]

open scoped Classical

def acceptable (A : Mat n) (t i : ℕ) :=
  (run A (2^i) t univ univ).Valid A (4*2^i)

def exponent (A : Mat n) (t : ℕ) :=
  if h : ∃ i, acceptable A t i then Nat.find h else 0

theorem auto_plan (A : Mat n) {a : ℕ} (ha : 1 ≤ a) (hd : Density A a)
    (ht : 2*n < 2^t) :
    acceptable A t (exponent A t) ∧ 2^(exponent A t) ≤ 2*a := by
  have he : ∃ i, a ≤ 2^i := ⟨a, (Nat.lt_two_pow_self (n := a)).le⟩
  let j := Nat.find he
  have hj : a ≤ 2^j := Nat.find_spec he
  have hu : 2^j ≤ 2*a := by
    cases h : j with
    | zero => simp; omega
    | succ m =>
      have hlt : m < Nat.find he := by change m < j; omega
      have := Nat.find_min he hlt
      rw [pow_succ]
      omega
  have hc : acceptable A t j :=
    plan_valid A (2^j) (ha.trans hj)
      (fun R C => (hd R C).trans (Nat.mul_le_mul_right _ hj)) ht
  have hx : ∃ i, acceptable A t i := ⟨j,hc⟩
  rw [exponent, dite_eq_left hx]
  exact ⟨Nat.find_spec hx, (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.find_min' hx hc)).trans hu⟩

end KE01.Peel

namespace KE01.Cubic
open Peel
variable {n k a : ℕ} {A : Mat n} {κ ε : ℝ}

def graphSolve (A : Mat n) (b : Vec n) (k : ℕ) (κ ε : ℝ) : Work (Vec n) :=
  let m := doublings n ε
  let e := 2^(exponent A m)
  let p := run A e m univ univ
  layered p A b (4*e) k (steps n ((2*m)^2*(4*e)) κ ε)

theorem log_work {d op : ℕ} (hn : 1 ≤ n) (hA : IsUnit A.det) (hd1 : 1 ≤ d)
    (hk : 1 ≤ κ) (hκ : κ ≤ k) (he : 0 < ε) (he' : ε < 1/2)
    (hcost : op ≤ 4 * total n (nnz A) d k (steps n d κ ε)) :
    (op:ℝ) ≤ 18432 * (d:ℝ)^3 * (1 + Real.log (n/ε)) * ((k:ℝ)^3 + nnz A * κ) := by
  have hck : 1 ≤ ⌈κ⌉₊ := Nat.ceil_le.mp (show ⌈(1:ℝ)⌉₊ ≤ ⌈κ⌉₊ from Nat.ceil_mono hk)
    |> (fun h => by exact_mod_cast h)
  have hu := hcost.trans (Nat.mul_le_mul_left 4 (total_uniform hn (dim_le_nnz hA) hd1 hck
    (Nat.ceil_le.mpr hκ) (by omega)))
  refine (Nat.cast_le (α := ℝ) |>.mpr hu).trans ?_
  push_cast
  have hj := (doubling_spec hn he he').2.1
  have hc : (⌈κ⌉₊:ℝ) ≤ 2*κ := (Nat.ceil_lt_add_one (by linarith : 0 ≤ κ)).le.trans (by linarith)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by rw [le_div_iff₀ he]; linarith)
  have hp : 0 ≤ 1 + Real.log (n / ε) := by linarith [Nat.cast_nonneg (α := ℝ) (doublings n ε)]
  calc
    _ ≤ 4 * (256 * (d:ℝ)^3 * (9 * (1 + Real.log (n / ε))) *
         (2 * ((k:ℝ)^3 + nnz A * κ))) := by
      gcongr
      · linarith
      · linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (nnz A)),
          (by positivity : 0 ≤ (k:ℝ)^3)]
    _ = _ := by ring


/-- No plan, sparsity parameter, factor or spectral data supplied to the solver.
The density witness enters only the analysis. -/
theorem graph_solver (hA : IsUnit A.det) (hkn : k < n)
    (hk : 1 ≤ κ) (hκ : κ ≤ k) (htail : sv A k ≤ κ * sv A (n-1))
    (he : 0 < ε) (he' : ε < 1/2) (b : Vec n) (ha : 1 ≤ a) (hd : Density A a) :
    let y := graphSolve A b k κ ε
    len2 (A *ᵥ y.val - b) ≤ ε^2 * len2 b ∧
    (y.ops:ℝ) ≤ (18432 * 128^3) * (a:ℝ)^3 * (1 + Real.log (n/ε))^7 *
        ((k:ℝ)^3 + nnz A * κ) := by
  have hn : 1 ≤ n := by omega
  let m := doublings n ε
  obtain ⟨hscale,hlog,-⟩ := doubling_spec hn he he'
  have hm : 2*n < 2^m := by
    have heps := mul_lt_mul_of_pos_left he' (by positivity : 0 < (2:ℝ)^m)
    have : 2*(n:ℝ) < 2^m := by linarith
    exact_mod_cast this
  have hm1 : 1 ≤ m := by
    by_contra! h
    rw [show m = 0 by omega, pow_zero] at hm
    omega
  let e := 2^(exponent A m)
  obtain ⟨hp,hb⟩ := auto_plan A ha hd hm
  have hdim : 1 ≤ 4*e := by unfold e; exact Nat.succ_le_of_lt (by positivity)
  have hl : 1 ≤ 2*m := by omega
  let p := run A e m univ univ
  obtain ⟨hv,hw⟩ := layered_spec p hn hA hdim hl hp hkn hk hκ htail he he' b
  refine ⟨hv, (log_work hn hA (by exact Nat.succ_le_of_lt (by positivity))
    hk hκ he he' hw).trans ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by rw [le_div_iff₀ he]; linarith)
  have hex : (e:ℝ) ≤ 2*a := by exact_mod_cast hb
  have hm2 : (m:ℝ) ≤ 2 * (1 + Real.log (n/ε)) := by linarith
  have hD : (((2*m)^2*(4*e):ℕ):ℝ) ≤ 128*a*(1 + Real.log (n/ε))^2 := by
    push_cast
    calc
      _ ≤ (2 * (2 * (1 + Real.log (n/ε))))^2 * (4 * (2*(a:ℝ))) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ 18432 * (128*a*(1 + Real.log (n/ε))^2)^3 * (1 + Real.log (n/ε)) *
        ((k:ℝ)^3 + nnz A * κ) := by gcongr
    _ = _ := by ring

end KE01.Cubic
