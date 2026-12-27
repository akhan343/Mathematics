module
public import RA18.AllRanks
@[expose] public section
/-! Passing a relaxed cubic inequality through the first contraction.
This module is parameterized by the cubic and univariate inputs. -/
open Matrix Finset
noncomputable section
namespace RA18.Volume
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

def Relax (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (A : Frame ι 3) (d : ι → ℝ), isotropic A d → (∀ i, 0 < d i) →
    ∀ L : Finset ι, (∀ i, i ∉ L → A i = 0) →
    ∀ x : ℝ, 0 ≤ x → x * (∑ i ∈ L, d i) ≤ 11/12 → 0 < poly A d x + 3/4*x^3

def FourTransfer : Prop :=
  ∀ (M : ℕ → ℝ) (b : ℝ), 0 < b →
    (∀ z : ℂ, z.im ≠ 0 → (∑ j ∈ range (4+1), (-z)^(4-j) * (M j : ℂ)) ≠ 0) →
    (∀ x : ℝ, x ≤ 0 → 0 < ∑ j ∈ range (4+1), (-x)^(4-j) * M j) →
    (∀ x : ℝ, 0 ≤ x → x ≤ 7/(8*b) →
      0 < ∑ j ∈ range (4+1), (j:ℝ) * (-x)^(4-j) * M j) →
    (∀ x : ℝ, 0 ≤ x → x ≤ 11/(12*b) →
      0 < (∑ j ∈ range (4+1), (j:ℝ) * (-x)^(4-j) * M j) + (3/4)*x^3*M 1) →
    ∀ x : ℝ, x ≤ 11/(16*b) → 0 < ∑ j ∈ range (4+1), (-x)^(4-j)*M j

lemma coeff_zero (A : Frame ι r) (d : ι → ℝ) : coeff A d 0 = 1 := by
  simp [coeff,sqmass]

lemma lower_pressure (A : Frame ι (r+1)) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (ha : isotropic A d) (x δ : ℝ)
    (hrec : ∀ i, A i ≠ 0 → ∀ B : Frame ι r, isotropic B d → Contracts A B i →
      0 < poly B d x + δ) : 0 < lower A d x + δ*coeff A d 1 := by
  have he : coeff A d 1 = ∑ i, slice A d i 0 := by simpa using (sum_slice A d 0).symm
  rw [split_sum,he,Finset.mul_sum,← sum_add_distrib]
  have hpos (i : ι) (hi : A i ≠ 0) : 0 < part A d x i + δ * slice A d i 0 := by
    obtain ⟨B,hb,h⟩ := contraction ι r A d ha i hi
    rw [part_eq A B i h,slice_eq A B i h,coeff_zero]
    convert mul_pos (mul_pos (hd i) (pow_pos (self_pos hi) 2)) (hrec i hi B hb h) using 1
    ring
  have hn : ∃ i, A i ≠ 0 := by
    by_contra! he
    have H := congrArg (fun M : Matrix (Fin (r+1)) (Fin (r+1)) ℝ => M 0 0) ha
    simp [Matrix.sum_apply,vecMulVec,he] at H
  obtain ⟨i,hi⟩ := hn
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,hpos i hi⟩
  by_cases h : A j = 0
  · have hz : slice A d j 0 = 0 :=
      sum_eq_zero fun S hS => zero_sqmass A d h (mem_filter.mp hS).2
    simp [part_zero A d x j h,hz]
  exact (hpos j h).le

theorem four_pressure (hh : Relax ι) (hf : FourTransfer) (A : Frame ι 4) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (ha : isotropic A d) (b : ℝ) (hb : 0 < b)
    (L : Finset ι) (hl : ∀ i, i ∉ L → A i = 0) (hs : Budget d L 4 b) :
    ∀ x : ℝ, x ≤ 11/(16*b) → 0 < poly A d x := by
  have hrec (i : ι) (hi : A i ≠ 0) (B : Frame ι 3) (hc : Contracts A B i) :
      (∀ j, j ∉ L.erase i → B j = 0) ∧ (∑ j ∈ L.erase i, d j) ≤ b := by
    have hmem : i ∈ L := by by_contra h; exact hi (hl i h)
    constructor
    · intro j hj
      by_cases he : j = i
      · exact he.symm ▸ hc.1
      exact kills A B i hi hc j (hl j (fun hm => hj (mem_erase.mpr ⟨he,hm⟩)))
    simpa using budget_step (r := 3) le_rfl hs hmem ∅ (empty_subset _) rfl
  apply hf (coeff A d) b hb (poly_rooted laws A d ha hd) (poly_left laws A d ha hd)
  · intro x hx hu
    refine lower_pos A d hd ha x ?_ (contraction ι 3)
    intro i hi B hB hc
    obtain ⟨hL,hb'⟩ := hrec i hi B hc
    apply base_support laws B d hB hd (L.erase i) hL x hx
    apply (mul_le_mul_of_nonneg_left hb' hx).trans
    rw [le_div_iff₀ (by positivity)] at hu
    linarith
  intro x hx hu
  refine lower_pressure A d hd ha x _ ?_
  intro i hi B hB hc
  obtain ⟨hL,hb'⟩ := hrec i hi B hc
  apply hh B d hB hd (L.erase i) hL x hx
  apply (mul_le_mul_of_nonneg_left hb' hx).trans
  rw [le_div_iff₀ (by positivity)] at hu
  linarith

def RootEstimate (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) (q : ℝ) : Prop :=
  ∀ (d : ι → ℝ), (∀ i, 0 < d i) → ∀ b : ℝ, 0 < b →
    ∀ A : Frame ι r, isotropic A d → ∀ L : Finset ι, (∀ i, i ∉ L → A i = 0) →
    Budget d L r b → ∀ x : ℝ, x ≤ q/(r*b) → 0 < poly A d x

theorem RootEstimate.next {q : ℝ} (h : RootEstimate ι r q) (hr : 3 ≤ r) :
    RootEstimate ι (r+1) q := by
  intro d hd b hb A ha L hl hs
  have hz : ((↑(r+1):ℝ)-1) / ↑(r+1) * (q/(r*b)) = q/(↑(r+1)*b) := by
    have h : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
    push_cast
    field_simp
    ring
  rw [← hz]
  apply derivative_transfer (r+1) (by omega) (coeff A d) (q/(r*b))
    (poly_rooted laws A d ha hd) (poly_left laws A d ha hd)
  intro x _ hx
  refine lower_pos A d hd ha x ?_ (contraction ι r)
  intro i hi B hB hc
  have hmem : i ∈ L := by by_contra he; exact hi (hl i he)
  refine h d hd b hb B hB (L.erase i) ?_ (budget_step hr hs hmem) x hx
  intro j hj
  by_cases he : j = i
  · exact he.symm ▸ hc.1
  exact kills A B i hi hc j (hl j (fun hm => hj (mem_erase.mpr ⟨he,hm⟩)))

theorem pressure (hh : Relax ι) (hf : FourTransfer) (hr : 4 ≤ r) :
    RootEstimate ι r (11/4) := by
  induction r, hr using Nat.le_induction with
  | base =>
    intro d hd b hb A ha L hl hs
    rw [show (11/4:ℝ) / (↑(4:ℕ)*b) = 11/(16*b) by push_cast; field_simp; ring]
    exact four_pressure hh hf A d hd ha b hb L hl hs
  | succ r hr ih => exact ih.next (by omega)

end RA18.Volume
