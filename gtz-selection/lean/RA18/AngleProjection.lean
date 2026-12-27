module
public import RA18.AngleTest
@[expose] public section

/-! The energy of the mixed term loses exactly the compressed
energy when the negative part annihilates the positive plane. -/
noncomputable section
open Matrix Finset Complex
namespace RA18.Angle.Circle
variable {ι : Type*} [Fintype ι] {x y : ι → ℝ} {N : Matrix ι ι ℝ} {L : ℝ}

theorem two_columns (h : Data x y N)
    (hL : ∀ v, v ⬝ᵥ N *ᵥ v ≤ L * (v ⬝ᵥ v)) (w : ι → ℝ) :
    (∑ i, ∑ j, w i*w j*plane x y i j*N i j) ≤ L *
      ((∑ i, w i^2*plane x y i i) -
       ∑ i, ∑ j, w i*w j*(plane x y i j)^2) := by
  have hx := projected h hL x w
  have hy := projected h hL y w
  have hxy := add_le_add hx hy
  rw [← mul_add,sub_add_sub_comm,← sum_add_distrib,← sum_add_distrib] at hxy
  simp only [← sum_add_distrib] at hxy
  refine le_trans ?_ (hxy.trans_eq ?_)
  · exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [plane_apply]; ring)
  congr 2
  · exact sum_congr rfl fun i _ => by rw [plane_apply]; ring
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [plane_apply]; ring

def mixed (P N : Matrix ι ι ℝ) (f : ι → ℂ) :=
  ∑ i, ∑ j, P i j * N i j * dp (f i) (f j)

theorem diagonal (h : Data x y N) : ∑ i, plane x y i i = 2 := by
  simp only [plane_apply,Finset.sum_add_distrib]
  change x ⬝ᵥ x + y ⬝ᵥ y = (2:ℝ)
  rw [h.x_norm,h.y_norm]
  norm_num

theorem mixed_le (h : Data x y N)
    (hL : ∀ v, v ⬝ᵥ N *ᵥ v ≤ L * (v ⬝ᵥ v)) (f : ι → ℂ)
    (hf : ∀ i, normSq (f i) = 1) :
    mixed (plane x y) N f ≤ L * (2 - energy (plane x y) f) := by
  have hxy := add_le_add (two_columns h hL (fun i => (f i).re))
    (two_columns h hL (fun i => (f i).im))
  rw [← mul_add,sub_add_sub_comm] at hxy
  simp only [← sum_add_distrib] at hxy
  refine le_trans ?_ (hxy.trans_eq ?_)
  · exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      unfold dp; ring)
  congr 2
  · rw [← diagonal h]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_mul,sq,sq,← normSq_apply,hf,one_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold dp; ring

theorem energy_nn (hn : N.PosSemidef) (f : ι → ℂ) : 0 ≤ energy N f := by
  have he := add_nonneg (psd_sum (hn.hadamard hn) (fun i => (f i).re))
    (psd_sum (hn.hadamard hn) (fun i => (f i).im))
  simp only [← sum_add_distrib,hadamard_apply] at he
  exact he.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold dp; ring)

theorem aggregate (h : Data x y N) (hL0 : 0 ≤ L)
    (hL : ∀ v, v ⬝ᵥ N *ᵥ v ≤ L * (v ⬝ᵥ v)) (g : ι → ℝ)
    (hn : ∀ i, 0 ≤ g i) (hg : ∀ i, g i ≤ plane x y i i) (hH : 1 ≤ ∑ i, g i)
    (hbad : ∀ i j, i ≠ j → g i*g j ≤ (plane x y i j - N i j)^2) :
    (∑ i, g i)^2 ≤ 1 + size N ^ 2 + 2*L := by
  obtain ⟨f,hf,he⟩ := circle_test h g hn hg hH
  have hu := mixed_le h hL f hf
  have ht : ∑ i, ∑ j, (plane x y i j)^2 = 2 := by
    simp only [h.proj,diagonal h]
  have hz : ∑ i, ∑ j, plane x y i j * N i j = 0 := by simp [h.cross]
  have hb : (∑ i, g i)^2 - normSq (mean g f) ≤
      (2 - 2*0 + size N ^ 2) -
        (energy (plane x y) f - 2*mixed (plane x y) N f + energy N f) := by
    conv_rhs => enter [1,1,1]; rw [← ht]
    rw [← hz,size_sq,mean_sq,sq]
    simp only [energy,mixed,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst j
      rw [dp_self,hf]
      ring_nf
      norm_num
    linear_combination mul_le_mul_of_nonneg_left (hbad i j hij)
      (sub_nonneg.mpr (dp_le _ _ (hf i) (hf j)))
  have hx := mul_le_mul_of_nonneg_left
    (le_trans (le_add_of_nonneg_right (normSq_nonneg _)) he) hL0
  linarith only [hb,hx,he,hu,energy_nn h.neg f]

#print axioms aggregate
end RA18.Angle.Circle
