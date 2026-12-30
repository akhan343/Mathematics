import KE01.Result
import KE01.Invert

/-! Whole-solver arithmetic reference for column-sparse inputs. Dense products use
the classical algorithm. Counts are field operation slots, not comparisons or
memory accesses. Row norms and sorted row order are shared by all uses of keep. -/
noncomputable section
open Matrix Finset
namespace KE01.Cubic
variable {n r : ℕ}

def positions (U : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :=
  univ.filter fun j => U i j ≠ 0

/-- Each incidence (i,j,k) from the row support square adds Uij Uik
to a single accumulator. The formula groups these terms by destination. -/
def gram (U : Matrix (Fin n) (Fin r) ℝ) : Work (Mat r) :=
  ⟨Matrix.of fun j k =>
      ∑ i ∈ univ.filter (fun i => (j,k) ∈ positions U i ×ˢ positions U i), U i j * U i k,
   2 * ∑ i, (positions U i ×ˢ positions U i).card⟩

theorem gram_spec (U : Matrix (Fin n) (Fin r) ℝ) :
    (gram U).val = Uᵀ * U ∧ (gram U).ops = 2 * gramTerms U := by
  constructor
  · ext j k
    change (∑ i ∈ univ.filter (fun i => (j,k) ∈ positions U i ×ˢ positions U i),
      U i j * U i k) = ∑ i, U i j * U i k
    refine sum_subset (subset_univ _) fun i _ h => ?_
    by_cases hj : U i j = 0
    · simp [hj]
    · simp [positions,hj] at h
      simp [h]
  · simp [gram, gramTerms, positions, rowWidth, sq]

/-- The narrow reference branch uses one rectangle. A dense solve handles
the case in which all n coordinates could be retained. -/
def reference (A : Mat n) (b : Vec n) (d k t : ℕ) : Work (Vec n) :=
  if n ≤ 2*d*k then
    let u := invert A
    let v := dense u.val b
    ⟨v.val, u.ops + v.ops⟩
  else
    let s := keep A (2*d*k)
    let G := packed A s
    let β := (d:ℝ) * peak (remainder A (2*d*k))
    let H := gram Gᵀ
    let K := invert (β • (1 : Mat s.card) + H.val)
    let y := solve A G K.val β⁻¹ b t
    ⟨y.val, 2 * nnz A + 2 + H.ops + s.card + K.ops + y.ops⟩

theorem inverseCost_mono {a b : ℕ} (h : a ≤ b) : inverseCost a ≤ inverseCost b := by
  unfold inverseCost stepCost
  gcongr

def total (n N d k t : ℕ) : ℕ :=
  let r := 2*d*k
  2*N + 2 + 2*(n*d^2) + r + inverseCost r + workBound n N (n*d) r t

set_option maxHeartbeats 900000 in
theorem reference_spec {A : Mat n} {d k t : ℕ} {κ ε : ℝ} (hA : IsUnit A.det)
    (hd : Thin A d) (htail : sv A k ≤ κ * sv A (n-1)) (hε : 0 < ε)
    (ht : sufficient 1 d κ ε t) (b : Vec n) :
    let y := reference A b d k t
    len2 (A *ᵥ y.val - b) ≤ ε^2 * len2 b ∧ y.ops ≤ total n (nnz A) d k t := by
  have hu := (isUnit_iff_isUnit_det A).mpr hA
  dsimp only [reference]
  split
  next hn =>
    obtain ⟨hv,hw⟩ := invert_correct hu
    simp only [hv, hw, dense, dense_branch hA]
    refine ⟨mul_nonneg (sq_nonneg _) (len2_nonneg b), ?_⟩
    have hq := inverseCost_mono hn
    have he := Nat.pow_le_pow_left hn 2
    simp only [total, workBound]
    omega
  next hn =>
    let p := single n
    let s := keep A (2*d*k)
    let G := packed A s
    let β := p.shift A d k
    have h := single_valid hd
    have hr : p.width A d k < n := (p.width_bound A d k).trans_lt (by simpa using lt_of_not_ge hn)
    have hp : 0 < β := p.pos_shift A d k hA h hr
    have he (M : Mat n) : restrictRows M univ = M := by ext; simp [restrictRows]
    have hs : (d:ℝ) * peak (remainder A (2*d*k)) = β := by
      simp [β, p, single, Plan.shift, Plan.small, Plan.block, orient, he]
    have hf : p.approx A d k = selector s * G := by
      simpa [p, single, Plan.approx, Plan.chosen, Plan.block, orient, he, s, G]
        using rows_factor A s
    have hc : IsUnit (β • (1 : Mat s.card) + G * Gᵀ) := by
      simpa only [selector_gram, Matrix.one_mul] using core_isUnit (selector s) G hp
    have hK : coreMap β (selector s) G = (β • (1 : Mat s.card) + G * Gᵀ)⁻¹ := by
      simp [coreMap, selector_gram]
    obtain ⟨hv,hw⟩ := invert_correct hc
    obtain ⟨hgv,hgo⟩ := gram_spec Gᵀ
    rw [transpose_transpose] at hgv
    rw [hs, hgv, hgo, hv, hw, ← hK, solve_ops, solve_spec hf hp]
    have hg : ∀ i, rowWidth Gᵀ i ≤ d := fun i => (packed_width A s i).trans (hd i)
    have hg' := nnz_bound hg
    rw [nnz_trans] at hg'
    have hb : s.card ≤ 2*d*k := keep_card A _
    constructor
    · have hq : 2 ≤ quality 1 d κ := by unfold quality; simp; positivity
      exact dual_bound_eps hA (shifted_gram_pos _ hp) (C := quality 1 d κ)
        (by linarith) (fun x => (p.sandwich A d k h htail x).1)
        (fun x => (p.sandwich A d k h htail x).2) b t (by linarith) hε ht
    · have hgram := gramTerms_le hg
      have hcost := inverseCost_mono hb
      dsimp only [total, workBound]
      gcongr

end KE01.Cubic
