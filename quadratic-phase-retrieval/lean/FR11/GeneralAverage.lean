module

public import FR11.GeneralBilinear

/-!
# A universal count-dependent ceiling for the bilinear margin

A finite average of orthogonal test pairs gives a tight frame on
the traceless symmetric matrices. The estimate is useful for small
numbers of rows, where the exact optimum is unknown.
-/

@[expose] public section
noncomputable section

open Matrix
namespace FR11.RealStability

variable {d m : ℕ} {A : Family ℝ d m}

theorem row_bound (ha : ∀ i, (A i).IsHermitian) (hc : Contractive A) (j : Fin m) :
    frob (A j) ≤ 1 := by
  have he : frob (A j)^2 ≤ energy A (A j) :=
    Finset.single_le_sum (f := fun i => trace (A i * A j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [he.trans (hc _ (ha j))]

def e (i : Fin d) : Fin d → ℝ := Pi.single i 1

theorem basic (B : Mat d) (i j : Fin d) : e i ⬝ᵥ (B *ᵥ e j) = B i j := by
  simp [e]

theorem plus_minus {B : Mat d} (hb : B.IsHermitian) (i j : Fin d) :
    (e i+e j) ⬝ᵥ (B *ᵥ (e i-e j)) = B i i - B j j := by
  rw [mulVec_sub,add_dotProduct,dotProduct_sub,dotProduct_sub,basic,basic,basic,basic]
  have he : B j i = B i j := by simpa using hb.apply i j
  rw [he]
  ring

theorem margin_basic {g : ℝ} (hs : BilinearGain A g) (i j : Fin d) :
    g ≤ ∑ k, (A k i j)^2 := by
  have hh (k : Fin d) : e k ⬝ᵥ e k = 1 := by simp [e]
  simpa only [basic,hh,mul_one] using hs (e i) (e j)

theorem margin_diagonal {g : ℝ} (hs : BilinearGain A g)
    (ha : ∀ i, (A i).IsHermitian) {i j : Fin d} (hne : i ≠ j) :
    g * 4 ≤ ∑ k, (A k i i - A k j j)^2 := by
  have he := hs (e i+e j) (e i-e j)
  simp only [plus_minus (ha _)] at he
  have h0 : (e i+e j) ⬝ᵥ (e i+e j) = 2 := by
    norm_num [add_dotProduct,dotProduct_add,e,Pi.single_apply,hne,Ne.symm hne]
  have h1 : (e i-e j) ⬝ᵥ (e i-e j) = 2 := by
    norm_num [sub_dotProduct,dotProduct_sub,e,Pi.single_apply,hne,Ne.symm hne]
  rw [h0,h1] at he
  linarith

def contribution (B : Mat d) (i j : Fin d) : ℝ :=
  2*d*(B i j)^2 + (B i i-B j j)^2 - if i = j then 2*d*(B i i)^2 else 0

theorem contribution_lower {g : ℝ} (hs : BilinearGain A g)
    (ha : ∀ i, (A i).IsHermitian) (i j : Fin d) :
    (if i = j then 0 else 2*((d:ℝ)+2)*g) ≤ ∑ k, contribution (A k) i j := by
  by_cases he : i = j
  · simp [contribution,he]
  simp only [contribution,ite_eq_right he,sub_zero,Finset.sum_add_distrib,← Finset.mul_sum]
  linear_combination 2*d * margin_basic hs i j + margin_diagonal hs ha he

theorem diagonal_sum (f : Fin d → ℝ) :
    (∑ i, ∑ j, (f i-f j)^2) = 2*d*(∑ i, f i^2) - 2*(∑ i, f i)^2 := by
  have he (i j : Fin d) : (f i - f j)^2 = (f i)^2 - 2*f i*f j + (f j)^2 := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem contribution_sum {B : Mat d} (hb : B.IsHermitian) :
    (∑ i, ∑ j, contribution B i j) = 2*d*frob B - 2*(trace B)^2 := by
  have he : frob B = ∑ i, ∑ j, (B i j)^2 := by
    simp only [frob,trace,diag_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have h : B j i = B i j := by simpa using hb.apply i j
    rw [h,sq]
  simp only [contribution,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [diagonal_sum (fun i => B i i),he]
  simp [trace,← Finset.mul_sum]
  ring

theorem margin_count (hd : 0 < d) {g : ℝ} (hg : Attainable d m g) :
    ((d:ℝ)-1)*((d:ℝ)+2)*g ≤ m := by
  obtain ⟨A,ha,hc,hs⟩ := hg
  have hl (i j : Fin d) : 2*((d:ℝ)+2)*g -
      (if i = j then 2*((d:ℝ)+2)*g else 0) ≤ ∑ k,contribution (A k) i j := by
    refine le_trans ?_ (contribution_lower hs ha i j)
    split <;> simp
  have he : ∑ i : Fin d, ∑ j : Fin d, (2*((d:ℝ)+2)*g - if i = j then 2*((d:ℝ)+2)*g else 0) =
      2*d*(((d:ℝ)-1)*((d:ℝ)+2)*g) := by
    simp [Finset.sum_sub_distrib]
    ring
  have hu (k : Fin m) : (∑ i, ∑ j,contribution (A k) i j) ≤ 2*d := by
    rw [contribution_sum (ha k)]
    nlinarith [row_bound ha hc k,Nat.cast_nonneg (α := ℝ) d,sq_nonneg (trace (A k))]
  have hsum (i : Fin d) : ∑ j, ∑ k,contribution (A k) i j =
      ∑ k, ∑ j,contribution (A k) i j := Finset.sum_comm
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hl i j))
  simp only [he,hsum] at h
  rw [Finset.sum_comm] at h
  apply (mul_le_mul_iff_right₀ (show (0:ℝ)<2*d by positivity)).mp
  exact h.trans (by simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun k _ => hu k))

theorem seven_eleven {g : ℝ} (hg : Attainable 7 11 g) : g ≤ 11/54 := by
  have h := margin_count (by decide) hg
  norm_num at h
  linarith

theorem seven_twelve {g : ℝ} (hg : Attainable 7 12 g) : g ≤ 2/9 := by
  have h := margin_count (by decide) hg
  norm_num at h
  linarith

theorem eight_twelve {g : ℝ} (hg : Attainable 8 12 g) : g ≤ 6/35 := by
  have h := margin_count (by decide) hg
  norm_num at h
  linarith

end FR11.RealStability
