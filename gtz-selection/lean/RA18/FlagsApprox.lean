module
public import RA18.FlagsCubic
@[expose] public section

/-! A uniform lower approximation that permits one fixed list
of integer tests for an unbounded range of input ranks. -/
noncomputable section
open Finset
namespace RA18.Volume.Flags

def top (r : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  (r.choose i : ℝ) * (-z/r)^i / i.factorial

def low (R : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  (-z)^i / ((i.factorial : ℝ)^2) - if i = 2 then z^2/(4*R) else 0

private lemma second {r R : ℕ} (hr : 5 ≤ r) (hR : 0 < R) (hh : R ≤ r) (z : ℝ) :
    low R z 2 ≤ top r z 2 := by
  have hp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hp' : (0:ℝ) < R := by exact_mod_cast hR
  have hc : (R:ℝ) ≤ r := by exact_mod_cast hh
  rw [top,choose_ratio (by omega : 2 ≤ r)]
  norm_num [low,Nat.factorial,Nat.descFactorial,Nat.cast_sub (by omega : 1 ≤ r)]
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hc)]

private lemma third {r : ℕ} (hr : 5 ≤ r) (R : ℕ) {z : ℝ} (hz : 0 < z) :
    low R z 3 + z^3/(18*r) ≤ top r z 3 := by
  have hp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [top,choose_ratio (by omega : 3 ≤ r)]
  norm_num [low,Nat.factorial,Nat.descFactorial,Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_sub (by omega : 2 ≤ r)]
  field_simp
  have hc : (5:ℝ) ≤ r := by exact_mod_cast hr
  nlinarith

private lemma fourth {r : ℕ} (hr : 5 ≤ r) (R : ℕ) {z : ℝ}
    (hz : 0 < z) (hu : z ≤ 4) :
    low R z 4 ≤ top r z 4 + z^3/(18*r) := by
  have hp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  apply le_trans (b := top r z 4 + z^4/(96*r))
  · rw [top,choose_ratio (by omega : 4 ≤ r)]
    norm_num [low,Nat.factorial,Nat.descFactorial,Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_sub (by omega : 2 ≤ r),Nat.cast_sub (by omega : 3 ≤ r)]
    field_simp
    have hc : (5:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  apply add_le_add_right
  field_simp
  linarith

private lemma fifth {r : ℕ} (hr : 5 ≤ r) (R : ℕ) {z : ℝ} (hz : 0 < z) :
    low R z 5 ≤ top r z 5 := by
  have hp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [top,choose_ratio hr]
  have hh : (r.descFactorial 5 : ℝ) ≤ (r:ℝ)^5 := by exact_mod_cast Nat.descFactorial_le_pow r 5
  generalize (r.descFactorial 5:ℝ) = w at hh ⊢
  norm_num [low,Nat.factorial]
  field_simp
  linarith

lemma ratio_mono {l k : ℕ} (hl : l ≤ k) (hk : 5 ≤ k) :
    (l.choose 4 : ℝ) / k.choose 4 ≤ (l.choose 3 : ℝ) / k.choose 3 := by
  have h₃ : 0 < (k.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ k)
  have h₄ : 0 < (k.choose 4 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 4 ≤ k)
  rw [div_le_div_iff₀ h₄ h₃]
  have h (n : ℕ) : (n.choose 4 : ℝ) * 4 = ((n-3:ℕ):ℝ) * n.choose 3 := by
    have e := Nat.descFactorial_succ n 3
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose] at e
    norm_num [Nat.factorial] at e
    have e' : (24:ℝ) * n.choose 4 = ((n-3:ℕ):ℝ) * (6 * n.choose 3) := by exact_mod_cast e
    linarith
  have hc : ((l-3:ℕ):ℝ) ≤ ((k-3:ℕ):ℝ) := by exact_mod_cast (by omega : l-3 ≤ k-3)
  have he := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ (l.choose 3 : ℝ) * k.choose 3 by positivity)
  linear_combination he/4 + (k.choose 3 : ℝ) * h l / 4 - (l.choose 3 : ℝ) * h k / 4

theorem compare_top {k r R : ℕ} (hk : 5 ≤ k) (hr : k < r) (hR : 0 < R)
    (hRr : R ≤ r) {z : ℝ} (hz : 0 < z) (hu : z ≤ 4)
    (hc : compare k (fun i => low R z i - cubic k i)) :
    compare k (fun i => top r z i - cubic k i) := by
  intro l hl
  apply (hc l hl).trans
  have hr' : 5 ≤ r := by omega
  have hp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h0 : top r z 0 = low R z 0 := by simp [top,low]
  have h1 : top r z 1 = low R z 1 := by
    simp [top,low]
    field_simp
  let p (i : ℕ) := (l.choose i : ℝ) / k.choose i
  have hn (i : ℕ) : 0 ≤ p i := by unfold p; positivity
  have hm : p 4 ≤ p 3 := ratio_mono hl hk
  have hi := mul_le_mul_of_nonneg_left hm (show 0 ≤ z^3/(18*r) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (second hr' hR hRr z) (hn 2)
  have h₃ := mul_le_mul_of_nonneg_right (third hr' R hz) (hn 3)
  have h₄ := mul_le_mul_of_nonneg_right (fourth hr' R hz hu) (hn 4)
  have h₅ := mul_le_mul_of_nonneg_right (fifth hr' R hz) (hn 5)
  simp only [sum_range_succ,sum_range_zero,h0,h1]
  unfold p at hi h₂ h₃ h₄ h₅
  linear_combination h₂ + h₃ + h₄ + h₅ + hi

theorem top_test {r : ℕ} (hr : 5 ≤ r) (ρ z : ℝ) (M : ℕ → ℝ) :
    test r ρ (top r z) M = ∑ i ∈ range 6, (-(z*ρ / r))^i * M (r-i) := by
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have hp : (0:ℝ) < (r.choose i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : i ≤ r)
  have hf : (0:ℝ) < (i.factorial : ℝ) := by positivity
  rw [top,show -(z*ρ / r) = (-z/r)*ρ by ring,mul_pow]
  field_simp

#print axioms compare_top
#print axioms top_test
end RA18.Volume.Flags
