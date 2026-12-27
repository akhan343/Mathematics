module
public import RA18.FlagVarAggregate
@[expose] public section

/-! Normalized moment ratios, with finite dimension errors retained. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar
open RA18.Volume.Flags (vol)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r n : ℕ}

def scale (n r : ℕ) : ℝ := r * (n-(r:ℝ))
def rho (n r : ℕ) : ℝ := n / scale n r

def C (A : Frame ι r) (j : ℕ) :=
  (j.factorial:ℝ)^2 * M A j / (scale (Fintype.card ι) r ^ j * M A 0)

theorem M_pos (A : Frame ι r) (ha : isotropic A (fun _ => 1)) :
    0 < M A 0 := by
  have hm := pmass_marginal A (fun _ => 1) ha ∅
  rw [det_isEmpty,prod_empty,one_mul] at hm
  simp only [empty_subset,filter_true] at hm
  have hex : ∃ B ∈ powersetCard r univ, 0 < pmass A (fun _ => 1) B := by
    by_contra! hn
    have he := sum_nonpos hn
    linarith
  obtain ⟨B,hB,hp⟩ := hex
  rw [pmass,prod_const_one,one_mul,gram_det_eq _ _ (mem_powersetCard.mp hB).2] at hp
  rw [M_eq,Nat.sub_zero]
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨B,hB,pow_pos hp 2⟩

theorem C_nn (A : Frame ι r) (hr : r ≤ Fintype.card ι) (j : ℕ) : 0 ≤ C A j := by
  have hs : 0 ≤ scale (Fintype.card ι) r := mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (by exact_mod_cast hr))
  exact div_nonneg (mul_nonneg (sq_nonneg _) (M_nn _ _))
    (mul_nonneg (pow_nonneg hs _) (M_nn _ _))

theorem scale_bounds (hr : 20 ≤ r) (hm : r+20 ≤ n) :
    1 ≤ scale n r ∧ 0 < rho n r ∧ rho n r ≤ 1 := by
  have h₁ : (20:ℝ) ≤ r := by exact_mod_cast hr
  have h₂ : (r:ℝ)+20 ≤ n := by exact_mod_cast hm
  have hp : 1 ≤ scale n r := by
    unfold scale
    nlinarith only [h₁,h₂]
  have hu : (n:ℝ) ≤ scale n r := by
    unfold scale
    nlinarith only [h₁,h₂]
  have hq : 0 < scale n r := by linarith
  exact ⟨hp,div_pos (by linarith only [h₁,h₂]) hq,(div_le_iff₀ hq).mpr (by simpa)⟩

theorem C_one_le (A : Frame ι r) (ha : isotropic A (fun _ => 1))
    (hr : 20 ≤ r) (hm : r+20 ≤ Fintype.card ι) : C A 1 ≤ 2 := by
  have hs := (scale_bounds hr hm).1
  have h : Control (Fintype.card ι) r 1 (2*scale (Fintype.card ι) r) :=
    ⟨hr,hm,by linarith,by simp [scale,mul_assoc]⟩
  have he := h.level A ha 1 (by omega)
  rw [energy_level] at he
  have hp := M_pos A ha
  have hn := lt_of_lt_of_le zero_lt_one hs
  rw [C,div_le_iff₀ (by positivity)]
  simpa [mul_assoc] using he

theorem choose_scale (hr : 20 ≤ r) (hm : r+20 ≤ n) (t : ℝ)
    (ht : 0 < t) (hu : t ≤ 2) :
    ∃ x : ℝ, 0 < x ∧ x^2*t = (scale n r)⁻¹ ∧ Control n r x (2/t) := by
  have hs := lt_of_lt_of_le zero_lt_one (scale_bounds hr hm).1
  let x := Real.sqrt ((scale n r)⁻¹/t)
  have hx : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have he : x^2 = (scale n r)⁻¹/t := Real.sq_sqrt (by positivity)
  refine ⟨x,hx,by rw [he,div_mul_cancel₀ _ ht.ne'],hr,hm,
    (le_div_iff₀ ht).mpr (by simpa),?_⟩
  rw [he,mul_assoc 2 (r:ℝ)]
  change 2*scale n r * _ ≤ _
  exact le_of_eq (by field_simp)

#print axioms M_pos
#print axioms C_one_le
#print axioms choose_scale
end RA18.Volume.FlagVar
