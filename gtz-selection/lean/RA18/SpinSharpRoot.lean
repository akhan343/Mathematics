module
public import RA18.SpinBarrier
@[expose] public section
/-! The unique root of the icosahedral polynomial on the unit interval. -/
noncomputable section
namespace RA18.Fourth.Spin.Sharp
open Icosa (f)

theorem anti {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (h : x < y) : f y < f x := by
  unfold f
  nlinarith only [pow_le_pow_left₀ hx h.le 3,h,hy,mul_nonneg (sub_nonneg.mpr h.le)
    (show 0 ≤ 2-(y+x) by linarith)]

lemma exists_cut : ∃ t : ℝ, 910432/1000000 < t ∧ t < 910433/1000000 ∧ f t = 0 := by
  have hc : Continuous f := by unfold f; fun_prop
  have hl : 0 < f (910432/1000000) := by norm_num [f]
  have hu : f (910433/1000000) < 0 := by norm_num [f]
  obtain ⟨t,⟨ht₀,ht₁⟩,ht⟩ := intermediate_value_Icc' (by norm_num : (910432:ℝ)/1000000 ≤
    910433/1000000) hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hu.le,hl.le⟩)
  exact ⟨t,ht₀.lt_of_ne (fun h => hl.ne' (h ▸ ht : f (910432/1000000) = 0)),
    ht₁.lt_of_ne (fun h => hu.ne (h ▸ ht : f (910433/1000000) = 0)),ht⟩

def cut := Classical.choose exists_cut

theorem cut_spec : 910432/1000000 < cut ∧ cut < 910433/1000000 ∧ f cut = 0 :=
  Classical.choose_spec exists_cut

theorem cut_pos : 0 < cut := (show (0:ℝ) < 910432/1000000 by norm_num).trans cut_spec.1

theorem cut_upper : cut < 61/67 := cut_spec.2.1.trans (by norm_num)

theorem cut_lt_one : cut < 1 := cut_upper.trans (by norm_num)

theorem f_pos {t : ℝ} (ht : 0 ≤ t) (h : t < cut) : 0 < f t :=
  cut_spec.2.2 ▸ anti ht cut_lt_one.le h

theorem f_nonpos {t : ℝ} (ht : t ≤ 1) (h : cut ≤ t) : f t ≤ 0 := by
  rcases h.eq_or_lt with h|h
  · rw [← h,cut_spec.2.2]
  exact (anti cut_pos.le ht h).le.trans cut_spec.2.2.le

#print axioms cut_spec

end RA18.Fourth.Spin.Sharp
