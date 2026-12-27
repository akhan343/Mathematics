module
public import RA18.Pressure
public import RA18.DerivativeLongDefs
@[expose] public section
/-! Transfer two linear functionals of the coefficients along contractions. -/
open Matrix Finset
noncomputable section
namespace RA18.Volume
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

private lemma slice_zero (A : Frame ι r) (d : ι → ℝ) (i : ι) (hi : A i = 0) :
    slice A d i = 0 := by
  ext j
  exact sum_eq_zero fun _ hS => zero_sqmass A d hi (mem_filter.mp hS).2

private lemma functional_step (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (A : Frame ι (r+1)) (ha : isotropic A d)
    (L : Finset ι) (hl : ∀ i, i ∉ L → A i = 0)
    (b : ℝ) (hs : Budget d L (r+1) b)
    (F : (ℕ → ℝ) → ℝ) (hz : F 0 = 0)
    (hm : ∀ (s : ℝ) (M : ℕ → ℝ), F (fun k => s * M k) = s * F M)
    (hpos : ∀ B : Frame ι r, isotropic B d → ∀ S : Finset ι,
      (∀ i, i ∉ S → B i = 0) → Budget d S r b → 0 < F (coeff B d)) :
    0 < ∑ i, F (slice A d i) := by
  have key (i : ι) (hi : A i ≠ 0) : 0 < F (slice A d i) := by
    obtain ⟨B,hB,hc⟩ := contraction ι r A d ha i hi
    have hmem : i ∈ L := by by_contra h; exact hi (hl i h)
    rw [show slice A d i = fun j => (d i * (A i ⬝ᵥ A i)^2) * coeff B d j
      from funext (slice_eq A B i hc d),hm]
    refine mul_pos (mul_pos (hd i) (pow_pos (self_pos hi) 2)) (hpos B hB (L.erase i) ?_ ?_)
    · intro j hj
      by_cases he : j = i
      · exact he.symm ▸ hc.1
      exact kills A B i hi hc j (hl j (fun hm' => hj (mem_erase.mpr ⟨he,hm'⟩)))
    · by_cases hr : 3 ≤ r
      · exact budget_step hr hs hmem
      intro T _ hT
      have he : T = ∅ := card_eq_zero.mp (by omega)
      rw [he,sdiff_empty]
      have hsum := hs ∅ (empty_subset L) (by simp; omega)
      rw [sdiff_empty] at hsum
      exact (sum_le_sum_of_subset_of_nonneg (erase_subset i L)
        (fun j _ _ => (hd j).le)).trans hsum
  have hn : ∃ i, A i ≠ 0 := by
    by_contra! he
    have H := congrArg (fun X : Matrix (Fin (r+1)) (Fin (r+1)) ℝ => X 0 0) ha
    simp [Matrix.sum_apply,vecMulVec,he] at H
  obtain ⟨i,hi⟩ := hn
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,key i hi⟩
  by_cases hj : A j = 0
  · rw [slice_zero A d j hj,hz]
  exact (key j hj).le

private def F3 (r : ℕ) (x c : ℝ) (M : ℕ → ℝ) :=
  desc3 r M x + c * 6 * M (r-2)/((r:ℝ)*(r-1))

private lemma sum_F3 (hr : 3 ≤ r) (A : Frame ι (r+1)) (d : ι → ℝ) (x c : ℝ) :
    (∑ i, F3 r x c (slice A d i)) = ((r:ℝ)+1)*F3 (r+1) x c (coeff A d) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have h0 : (0:ℝ) < r := by linarith
  have h1 : 0 < (r:ℝ)-1 := by linarith
  have h2 : 0 < (r:ℝ)-2 := by linarith
  simp only [F3,desc3,sum_add_distrib,sum_sub_distrib,← sum_div,
    ← Finset.mul_sum,sum_slice]
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_sub (by omega : 2 ≤ r),
      Nat.cast_sub hr,show r-1+1 = r+1-1 by omega,show r-2+1 = r+1-2 by omega,
      show r-3+1 = r+1-3 by omega]
  push_cast
  rw [add_sub_cancel_right,show (r:ℝ) + 1 - 2 = r - 1 by ring]
  field_simp
  ring

theorem desc_support (hr : 3 ≤ r) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (A : Frame ι r) (ha : isotropic A d) (L : Finset ι) (hl : ∀ i, i ∉ L → A i = 0)
    (b x c : ℝ) (hs : Budget d L r b)
    (h : ∀ B : Frame ι 3, isotropic B d → ∀ S : Finset ι,
      (∀ i, i ∉ S → B i = 0) → (∑ i ∈ S, d i) ≤ b → 0 < poly B d x + c * coeff B d 1) :
    0 < desc3 r (coeff A d) x + c * 6 * coeff A d (r-2)/((r:ℝ)*(r-1)) := by
  induction r, hr using Nat.le_induction generalizing L with
  | base =>
    have hb := hs ∅ (empty_subset L) rfl
    rw [sdiff_empty] at hb
    convert h A ha L hl hb using 1
    norm_num [poly,desc3,sum_range_succ]
    ring
  | succ r hr ih =>
    have hpos := functional_step d hd A ha L hl b hs (F3 r x c)
      (by simp [F3,desc3]) (fun s M => by unfold F3 desc3; ring) ih
    rw [sum_F3 hr] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)

private lemma one_support (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (A : Frame ι 1) (ha : isotropic A d) (L : Finset ι) (hl : ∀ i, i ∉ L → A i = 0)
    (b : ℝ) (hs : Budget d L 1 b) (hb : 0 < b) :
    1 ≤ b * coeff A d 1 := by
  have hsum := hs ∅ (empty_subset L) rfl
  rw [sdiff_empty] at hsum
  have hL : ∑ i ∈ L, d i * (A i ⬝ᵥ A i) = 1 := by
    rw [sum_subset (subset_univ L) (fun i _ hi => by rw [hl i hi,zero_dotProduct,mul_zero])]
    have H := congrArg (fun X : Matrix (Fin 1) (Fin 1) ℝ => X 0 0) ha
    simpa [Matrix.sum_apply,vecMulVec,dotProduct] using H
  have hv (i : ι) : slice A d i 0 = d i * (A i ⬝ᵥ A i)^2 := by
    by_cases hi : A i = 0
    · rw [slice_zero _ _ _ hi,hi]; simp
    obtain ⟨B,_,hc⟩ := contraction ι 0 A d ha i hi
    rw [slice_eq A B i hc,coeff_zero,mul_one]
  have h0 : coeff A d 1 = ∑ i ∈ L, d i * (A i ⬝ᵥ A i)^2 := by
    rw [sum_subset (subset_univ L) (fun i _ hi => by rw [hl i hi,zero_dotProduct]; ring)]
    simpa [hv] using (sum_slice A d 0).symm
  have hh : 0 ≤ ∑ i ∈ L, d i * (b^2 * (A i ⬝ᵥ A i)^2 - 2*b*(A i ⬝ᵥ A i) + 1) := by
    apply sum_nonneg
    intro i _
    apply mul_nonneg (hd i).le
    nlinarith only [sq_nonneg (b * (A i ⬝ᵥ A i) - 1)]
  have eq (i : ι) : d i * (b^2 * (A i ⬝ᵥ A i)^2 - 2*b*(A i ⬝ᵥ A i) + 1) =
      b^2 * (d i * (A i ⬝ᵥ A i)^2) - 2*b * (d i*(A i ⬝ᵥ A i)) + d i := by ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,hL,← h0] at hh
  apply le_of_mul_le_mul_left _ hb
  linarith only [hh,hsum]

private theorem first_aux (hr : 1 ≤ r) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (A : Frame ι r) (ha : isotropic A d) (L : Finset ι) (hl : ∀ i, i ∉ L → A i = 0)
    (b x : ℝ) (hs : Budget d L r b) (hb : 0 < b) (hu : x ≤ 7/(8*b)) :
    0 < coeff A d r - x * coeff A d (r-1)/r := by
  induction r, hr using Nat.le_induction generalizing L with
  | base =>
    have h := one_support d hd A ha L hl b hs hb
    rw [le_div_iff₀ (by positivity)] at hu
    apply pos_of_mul_pos_right _ hb.le
    norm_num [coeff_zero]
    linarith
  | succ r hr ih =>
    let F (M : ℕ → ℝ) := M r - x*M (r-1)/r
    have hpos := functional_step d hd A ha L hl b hs F
      (by simp [F]) (fun s M => by unfold F; ring) ih
    simp only [F,sum_sub_distrib,← sum_div,← Finset.mul_sum,sum_slice] at hpos
    rw [Nat.cast_sub hr,Nat.cast_one,sub_add_cancel,Nat.sub_add_cancel hr,
        mul_comm ((r:ℝ)) (coeff A d r),← mul_assoc] at hpos
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    rw [mul_div_cancel_right₀ _ hp.ne'] at hpos
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one, sub_pos,div_lt_iff₀ (by positivity)]
    linarith only [hpos]

theorem first_support (hr : 3 ≤ r) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (A : Frame ι r) (ha : isotropic A d) (L : Finset ι) (hl : ∀ i, i ∉ L → A i = 0)
    (b x : ℝ) (hs : Budget d L r b) (hb : 0 < b) (_hx : 0 ≤ x) (hu : x ≤ 7/(8*b)) :
    0 < coeff A d r - x * coeff A d (r-1)/r :=
  first_aux (by omega) d hd A ha L hl b x hs hb hu

#print axioms desc_support
#print axioms first_support
end RA18.Volume
