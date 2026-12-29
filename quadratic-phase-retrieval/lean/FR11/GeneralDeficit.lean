module

public import FR11.GeneralSlack

/-!
# Improved bilinear ceiling from an off-diagonal deficit
-/

@[expose] public section
noncomputable section

open Matrix
namespace FR11.RealStability

variable {d m : ℕ} {A : Family ℝ d m}

def deficit (A : Family ℝ d m) (g : ℝ) (i j : Fin d) : ℝ :=
  (∑ k, (A k i i-A k j j)^2) - (4*g - if i=j then 4*g else 0)

theorem deficit_nonneg {g : ℝ} (hs : BilinearGain A g) (ha : ∀ i, (A i).IsHermitian)
    (i j : Fin d) : 0 ≤ deficit A g i j := by
  by_cases he : i = j
  · simp [deficit,he]
  simp only [deficit,ite_eq_right he,sub_zero]
  linarith [margin_diagonal hs ha he]

theorem deficit_lower {g : ℝ} (hs : BilinearGain A g) (i j : Fin d) :
    deficit A g i j + (2*((d:ℝ)+2)*g - if i=j then 2*((d:ℝ)+2)*g else 0)
      ≤ ∑ k, contribution (A k) i j := by
  by_cases he : i = j
  · simp [deficit,he,contribution]
  simp only [deficit,contribution,ite_eq_right he,sub_zero,Finset.sum_add_distrib,← Finset.mul_sum]
  linear_combination 2*d * margin_basic hs i j

theorem deficit_sum_le {g : ℝ} (hs : BilinearGain A g) (ha : ∀ i, (A i).IsHermitian)
    (hr : ∀ j, frob (A j) ≤ 1) :
    (∑ i, ∑ j, deficit A g i j) ≤ 2*d*((m:ℝ)-((d:ℝ)-1)*((d:ℝ)+2)*g) := by
  have he : ∑ i : Fin d, ∑ j : Fin d, (2*((d:ℝ)+2)*g - if i = j then 2*((d:ℝ)+2)*g else 0) =
      2*d*(((d:ℝ)-1)*((d:ℝ)+2)*g) := by
    simp [Finset.sum_sub_distrib]
    ring
  have hu (k : Fin m) : (∑ i, ∑ j,contribution (A k) i j) ≤ 2*d := by
    rw [contribution_sum (ha k)]
    nlinarith [hr k,Nat.cast_nonneg (α := ℝ) d,sq_nonneg (trace (A k))]
  have hsum (i : Fin d) : ∑ j, ∑ k,contribution (A k) i j =
      ∑ k, ∑ j,contribution (A k) i j := Finset.sum_comm
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => deficit_lower hs i j))
  simp only [Finset.sum_add_distrib,he,hsum] at h
  rw [Finset.sum_comm (f := fun i k => ∑ j,contribution (A k) i j)] at h
  have h2 := h.trans (Finset.sum_le_sum (s := Finset.univ) (fun k _ => hu k))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h2
  linear_combination h2

theorem weighted_vanish {f h : Fin d → ℝ} (ht : ∑ i, f i = 0)
    (hk : ∑ i, f i*h i = 0) :
    (∑ i, ∑ j, f i*f j*(h i-h j)^2) = 0 := by
  have he (i j : Fin d) : f i*f j*(h i-h j)^2 =
      (f i*h i^2)*f j + f i*(f j*h j^2) - (2*(f i*h i))*(f j*h j) := by ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ht,hk,mul_zero,zero_add,sub_zero,← Finset.sum_mul,zero_mul]

theorem weighted_deficit {f : Fin d → ℝ} (ht : ∑ i, f i = 0)
    (hk : ∀ k, ∑ i, f i * A k i i = 0) (g : ℝ) :
    (∑ i, ∑ j, f i*f j * deficit A g i j) = 4*g*(∑ i, f i^2) := by
  have he (i : Fin d) : (∑ j, f i*f j * deficit A g i j) =
      (∑ k, ∑ j, f i*f j*(A k i i-A k j j)^2) + 4*g*f i^2 := by
    simp only [deficit,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,← Finset.sum_mul,
      ← Finset.mul_sum,ht]
    rw [Finset.sum_comm]
    simp [Finset.mul_sum]
    ring
  rw [show (∑ i, ∑ j, f i*f j * deficit A g i j) =
      ∑ i, ((∑ k, ∑ j, f i*f j*(A k i i-A k j j)^2) + 4*g*f i^2)
      from Finset.sum_congr rfl (fun i _ => he i), Finset.sum_add_distrib,Finset.sum_comm]
  simp only [weighted_vanish (h := fun i => A _ i i) ht (hk _), Finset.sum_const_zero,
    zero_add,← Finset.mul_sum]

/-- The ceiling is strictly lower than the unweighted average for positive
margin and at most ambient dimension minus two rows. -/
theorem margin_deficit (hd : 3 ≤ d) (hm : m + 1 < ambient d)
    {g : ℝ} (hg : Attainable d m g) :
    (((d:ℝ)-2)*((d:ℝ)-1)*((d:ℝ)+2)+4)*g ≤ ((d:ℝ)-2)*m := by
  obtain ⟨B,f,hb,hr,hs,ht,hp,hk⟩ := ker_diagonalize hg hm
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hi (i j : Fin d) : 2*d*(f i*f j*deficit B g i j) ≤
      (((d:ℝ)-2)*(∑ k,f k^2))*deficit B g i j := by
    by_cases hne : i = j
    · simp [deficit,hne]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pair_bound ht hne) (deficit_nonneg hs hb _ _)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hi i j))
  simp only [← Finset.mul_sum,weighted_deficit ht hk] at h
  have hd2 : 0 < (d:ℝ)-2 := by linarith
  have h2 := h.trans (mul_le_mul_of_nonneg_left (deficit_sum_le hs hb hr)
    (mul_pos hd2 hp).le)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*d*(∑ i, f i^2) by positivity)).mp
  linear_combination h2

theorem seven_eleven_improved {g : ℝ} (hg : Attainable 7 11 g) : g ≤ 55/274 := by
  have h := margin_deficit (by decide) (by decide) hg
  norm_num at h
  linarith

theorem seven_twelve_improved {g : ℝ} (hg : Attainable 7 12 g) : g ≤ 30/137 := by
  have h := margin_deficit (by decide) (by decide) hg
  norm_num at h
  linarith

theorem eight_twelve_improved {g : ℝ} (hg : Attainable 8 12 g) : g ≤ 9/53 := by
  have h := margin_deficit (by decide) (by decide) hg
  norm_num at h
  linarith

end FR11.RealStability
