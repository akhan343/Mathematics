module
public import RA18.Pressure
public import RA18.Relaxed
public import RA18.DerivativeFour
@[expose] public section
/-! Strengthened bound in rank at least four, using the quartic transfer. -/
open Matrix Finset
noncomputable section
namespace RA18
namespace Volume
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem refined (hr : 4 ≤ r) : RootEstimate ι r (11/4) :=
  pressure (relaxed_base laws) four_transfer hr

theorem refined_selection (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (b : ℝ) (hb : 0 < b) (hr : 4 ≤ r)
    (A : Frame ι r) (ha : isotropic A d) (hs : Budget d univ r b) :
    ∃ S : Finset ι, S.card = r ∧
      (realGram A S - ((11/4:ℝ)/(r*b)) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  let c : ℝ := (11/4)/(r*b)
  have hc : 0 < c := by
    have : 0 < r := by omega
    unfold c
    positivity
  have hp (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) c) :
      0 < (profile A d x).re := by
    rw [profile_real laws _ _ ha,Complex.ofReal_re]
    exact refined hr d hd b hb A ha univ (by simp) hs x hx.2
  obtain ⟨S,hS,_,h⟩ := Volume.delete A _ (pmass_nn A d (fun i => (hd i).le))
    (pmass_hereditary A d hd) univ _ (by linarith : -1 < c) hp
  exact ⟨S,(mem_powersetCard.mp hS).2,h⟩

#print axioms refined
#print axioms refined_selection
end Volume

open Volume
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ℕ}

theorem refined_budget_strict (hr : 4 ≤ r) (A : Frame ι r) (hf : full A)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∀ T : Finset ι, T.card = r-3 → ∑ i ∈ Tᶜ, w i ≤ 11 / (4*r)) :
    ∃ S : Finset ι, S.card = r ∧
      (realGram A S - ∑ i, w i • vecMulVec (A i) (A i)).PosDef := by
  have hh : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hb : Budget w univ r (11 / (4*r)) := by
    intro T _ hc
    simpa only [Finset.compl_eq_univ_sdiff] using hs T hc
  obtain ⟨S,hS,hP⟩ := refined_selection w hw _ (by positivity : 0 < 11/ (4*(r:ℝ))) hr
    _ (iso_normalize A w hw hf) hb
  have he : (11/4:ℝ) / (r * (11/(4*r))) = 1 := by field_simp
  rw [he,one_smul] at hP
  exact ⟨S,hS,strict_of_normalized A hf w hw S hP⟩

#print axioms refined_budget_strict

/-- Total weight may exceed one. It suffices to bound every sum
remaining after removing any r−3 entries. -/
theorem refined_budget (hr : 4 ≤ r) (A : Frame ι r) (hf : full A)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∀ T : Finset ι, T.card = r-3 → ∑ i ∈ Tᶜ, w i ≤ 11 / (4*r)) :
    Weighted A w :=
  weighted_of_strict A w (refined_budget_strict hr A hf w hw hs)

theorem refined_min (hk : 4 ≤ k) (A : Frame ι r) (hf : full A)
    (hdim : r = k ∨ Fintype.card ι = r+k)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i < 1)
    (hs : ∀ T : Finset ι, T.card = k-3 → ∑ i ∈ Tᶜ, w i ≤ 11 / (4*k)) :
    Weighted A w := by
  rcases hdim with h|h
  · subst r
    exact refined_budget hk A hf w hw hs
  obtain ⟨N,hn,ho⟩ := kernel_frame A h.ge
  exact complement_at A N h hn ho w hw hl
    (refined_budget hk _ (full_rescale N hn w hw hl) w hw hs)

/-- The squared inverse spectral norm bound is (4/11) times the smaller
dimension times the larger dimension plus three inside the second factor. -/
theorem refined_inverse {n r : ℕ} (hr : r ≤ n) (hk : 4 ≤ min r (n-r))
    (U : Frame (Fin n) r) (ho : ortho U) :
    let k := min r (n-r)
    ∃ e : Fin r ↪ Fin n, (rows U e).det ≠ 0 ∧
      ∀ y, ((rows U e)⁻¹ *ᵥ y) ⬝ᵥ ((rows U e)⁻¹ *ᵥ y) ≤
        ((4:ℝ)/11 * k * (n-k+3:ℕ)) * (y ⬝ᵥ y) := by
  let k := min r (n-r)
  have hk' : 4 ≤ k := hk
  have hle : k ≤ n := by omega
  have hk3 : (4:ℝ) ≤ k := by exact_mod_cast hk'
  have hp : (3:ℝ) ≤ ((n-k+3:ℕ):ℝ) := by exact_mod_cast (by omega : 3 ≤ n-k+3)
  let c : ℝ := 4/11 * k * (n-k+3:ℕ)
  have hc : 1 < c := by unfold c; nlinarith [mul_le_mul hk3 hp (by norm_num) (by linarith)]
  have hc' : 0 < c := by linarith
  have hdim : r = k ∨ Fintype.card (Fin n) = r+k := by rw [Fintype.card_fin]; omega
  have hW := refined_min hk' U (ortho_full ho) hdim (fun _ => c⁻¹)
    (fun _ => inv_pos.mpr hc') (fun _ => inv_lt_one_of_one_lt₀ hc)
  have hsum (T : Finset (Fin n)) (hT : T.card = k-3) :
      ∑ _i ∈ Tᶜ, c⁻¹ ≤ 11 / (4*(k:ℝ)) := by
    rw [sum_const,card_compl,Fintype.card_fin,hT,nsmul_eq_mul,
      show n-(k-3) = n-k+3 by omega]
    have h1 : (0:ℝ) < k := by linarith
    have h2 : (0:ℝ) < ((n-k+3:ℕ):ℝ) := by linarith
    apply le_of_eq
    unfold c
    field_simp
  obtain ⟨S,hS,hx⟩ := hW hsum
  have hcap : Captures (signals U) r c⁻¹ :=
    ⟨S,hS,fun x => by rw [mul_sum]; exact hx x⟩
  obtain ⟨e,he⟩ := matrix_capture ho (by simpa using hr) hcap
  have floor (x) : x ⬝ᵥ x ≤ c * ((rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x)) :=
    (inv_mul_le_iff₀ hc').mp (he x)
  have hd : (rows U e).det ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hz⟩ := exists_mulVec_eq_zero_iff.mpr hz
    specialize floor x
    rw [hz,zero_dotProduct,mul_zero] at floor
    exact (self_pos hx).not_ge floor
  refine ⟨e,hd,fun y => ?_⟩
  change _ ≤ c * _
  simpa only [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
    using floor ((rows U e)⁻¹ *ᵥ y)

#print axioms refined_budget
#print axioms refined_min
#print axioms refined_inverse
end RA18
