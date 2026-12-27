module
public import RA18.FlagsBudget
public import RA18.FlagsBox
@[expose] public section

/-! The five-degree truncation gives a lower bound. -/
noncomputable section
open Finset
namespace RA18.Volume.Flags
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ℕ}

private lemma alternating (f : ℕ → ℝ) (n i : ℕ) (hi : 6 ≤ i) (he : Even i)
    (hr : i+n ≤ r+1) (h₁ : ∀ j, 6 ≤ j → Even j → j ≤ r → 0 ≤ f j)
    (h₂ : ∀ j, 6 ≤ j → Even j → j < r → 0 ≤ f j + f (j+1)) :
    0 ≤ ∑ j ∈ range n, f (i+j) := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simpa using h₁ i hi he (by omega)
    | t+2 =>
      have he' : Even (i+2) := he.add (by decide)
      have hh := ih t (by omega) (i+2) (by omega) he' (by omega)
      rw [sum_range_succ',sum_range_succ']
      have eq : (∑ j ∈ range t, f (i+(j+1+1))) = ∑ j ∈ range t, f (i+2+j) :=
        sum_congr rfl fun j _ => congrArg f (by omega)
      rw [eq,add_zero,zero_add]
      linarith only [hh,h₂ i hi he (by omega)]

theorem truncation (hk : 1 ≤ k) (hr : r ≤ Fintype.card ι) (h5 : 5 ≤ r)
    (A : Frame ι r) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (ha : isotropic A d) {b : ℝ} (hb : 0 < b) (hs : Budget d univ (r-k+3) b)
    {x : ℝ} (hx : 0 ≤ x) (hu : x * r * b ≤ 4) :
    (∑ i ∈ range 6, (-x)^i * coeff A d (r-i)) ≤ poly A d x := by
  let f (i : ℕ) := (-x)^i * coeff A d (r-i)
  have hp (j : ℕ) : 0 ≤ coeff A d j := sum_nonneg fun _ _ =>
    mul_nonneg (prod_nonneg fun i _ => (hd i).le) (sq_nonneg _)
  have he (j : ℕ) (_ : 6 ≤ j) (hj : Even j) (_ : j ≤ r) : 0 ≤ f j := by
    rw [show f j = x^j * coeff A d (r-j) from by simp [f,hj.neg_pow]]
    exact mul_nonneg (by positivity) (hp _)
  have ho (i : ℕ) (hi : 6 ≤ i) (hi' : Even i) (hir : i < r) :
      0 ≤ f i + f (i+1) := by
    let j := r-(i+1)
    have h := adjacent hk hr A d hd ha hb hs (show j < r by unfold j; omega)
    have hj : j + 1 = r-i := by unfold j; omega
    rw [hj] at h
    have hn : (0:ℝ) < (r-j:ℕ) := by exact_mod_cast (by unfold j; omega : 0 < r-j)
    have hm : x * b * ((j:ℝ)+1) ≤ ((r-j:ℕ):ℝ) := by
      have ha' : (j:ℝ)+1 ≤ r := by exact_mod_cast (by omega : j+1 ≤ r)
      have ht : (4:ℝ) ≤ (r-j:ℕ) := by exact_mod_cast (by unfold j; omega : 4 ≤ r-j)
      rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' hx) hb.le).trans
        (hu.trans ht)
    have hg : x * coeff A d j ≤ coeff A d (r-i) := by
      apply le_of_mul_le_mul_left _ hn
      linarith only [mul_le_mul_of_nonneg_left h hx,mul_le_mul_of_nonneg_right hm (hp (r-i))]
    unfold f
    rw [pow_succ,hi'.neg_pow]
    change 0 ≤ x^i * coeff A d (r-i) + x^i * -x * coeff A d j
    linarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ x^i by positivity)]
  have hv := alternating (r := r) f (r+1-6) 6 le_rfl (by decide) (by omega) he ho
  have hl : poly A d x = ∑ i ∈ range (r+1), f i := by
    rw [← sum_range_reflect f]
    apply sum_congr rfl
    intro i h
    rw [mem_range] at h
    simp [f,Nat.sub_sub_self (by omega : i ≤ r)]
  rw [hl,show r+1=6+(r+1-6) by omega,sum_range_add]
  exact le_add_of_nonneg_right hv

theorem Valid.positive {R : ℕ} {z : ℝ} (hv : Valid k R z) (hR : R ≤ r)
    (hr : r ≤ Fintype.card ι) (A : Frame ι r) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (ha : isotropic A d) {b : ℝ} (hb : 0 < b) (hs : Budget d univ (r-k+3) b) :
    ∀ x ≤ z/(r*b), 0 < poly A d x := by
  have hk := hv.1
  have hkr := hv.2.1
  have hz := hv.2.2.1
  have hz' := hv.2.2.2.1
  have hr' : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  intro x hx
  rcases le_or_gt x 0 with hx'|hx'
  · exact poly_left laws A d ha hd x hx'
  rw [le_div_iff₀ (by positivity),← mul_assoc] at hx
  let ρ := x * r / z
  have hp : 0 < ρ := by unfold ρ; positivity
  have he : ρ * b ≤ 1 := by
    rw [show ρ * b = x * r * b / z by unfold ρ; ring]
    exact (div_le_one hz).mpr hx
  have ht := transfer hk (by omega : k < r) hp he _ (hv.compare hR) A d hd ha hs
  rw [top_test (by omega),show z * ρ / r = x by unfold ρ; field_simp] at ht
  exact ht.trans_le (truncation (by omega) hr (by omega) A d hd ha hb hs hx'.le (hx.trans hz'))

#print axioms Valid.positive
end RA18.Volume.Flags
