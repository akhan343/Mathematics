module
public import RA18.FlagsTail
public import RA18.FlagsTable
public import RA18.DualEquality
@[expose] public section

/-! Weighted and uniform consequences of all eight finite moment tests. -/
noncomputable section
open Matrix Finset
namespace RA18
open Volume Volume.Flags

namespace Volume.Flags.Valid
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r n k m R : ℕ} {z : ℝ}

theorem strict (hv : Valid m R z) (hR : R ≤ r) (hr : r ≤ Fintype.card ι)
    (A : Frame ι r) (hf : full A) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∀ T : Finset ι, T.card = r-m → ∑ i ∈ Tᶜ, w i ≤ z/r) :
    ∃ S : Finset ι, S.card = r ∧
      (realGram A S - ∑ i, w i • vecMulVec (A i) (A i)).PosDef := by
  let B := A * (root (Three.scale w A))⁻¹
  have ha : isotropic B w := iso_normalize A w hw hf
  have hm := hv.1
  have hmr := hv.2.1
  have hz := hv.2.2.1
  have hp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hb : Budget w univ (r-m+3) (z/r) := by
    intro T _ hc
    rw [← compl_eq_univ_sdiff]
    exact hs _ (by omega)
  have he : z / ((r:ℝ) * (z/r)) = 1 := by field_simp
  have hpos (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) : 0 < (profile B w x).re := by
    rw [profile_real laws _ _ ha,Complex.ofReal_re]
    exact hv.positive hR hr B w hw ha (by positivity) hb x (he.symm ▸ hx.2)
  obtain ⟨S,hS,_,h⟩ := Volume.delete B _ (pmass_nn B w (fun i => (hw i).le))
    (pmass_hereditary B w hw) univ _ (by norm_num : (-1:ℝ) < 1) hpos
  rw [one_smul] at h
  exact ⟨S,(mem_powersetCard.mp hS).2,strict_of_normalized A hf w hw _ h⟩

theorem weighted (hv : Valid m R z) (hR : R ≤ r) (hr : r ≤ Fintype.card ι)
    (A : Frame ι r) (hf : full A) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∀ T : Finset ι, T.card = r-m → ∑ i ∈ Tᶜ, w i ≤ z/r) :
    Weighted A w := weighted_of_strict A w (hv.strict hR hr A hf w hw hs)

theorem weighted_min (hv : Valid m R z) (hR : R ≤ k) (hk : k ≤ Fintype.card ι)
    (A : Frame ι r) (hf : full A) (hdim : r = k ∨ Fintype.card ι = r+k)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i < 1)
    (hs : ∀ T : Finset ι, T.card = k-m → ∑ i ∈ Tᶜ, w i ≤ z/k) :
    Weighted A w := by
  rcases hdim with h|h
  · subst r
    exact hv.weighted hR hk A hf w hw hs
  obtain ⟨N,hn,ho⟩ := kernel_frame A h.ge
  exact complement_at A N h hn ho w hw hl
    (hv.weighted hR hk _ (full_rescale N hn w hw hl) w hw hs)

theorem inverse (hv : Valid m R z) (hk : R ≤ min r (n-r)) :
    let k := min r (n-r)
    GuaranteedInverseSq r n (k * (n-k+m:ℕ) / z) := by
  let k := min r (n-r)
  have hk' : R ≤ k := hk
  have hm := hv.1
  have hmR := hv.2.1
  have hz := hv.2.2.1
  have hz4 := hv.2.2.2.1
  have hle : k ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hk5 : (5:ℝ) ≤ k := by exact_mod_cast (by omega : 5 ≤ k)
  have hp : (5:ℝ) ≤ ((n-k+m:ℕ):ℝ) := by exact_mod_cast (by omega : 5 ≤ n-k+m)
  let c : ℝ := k * (n-k+m:ℕ) / z
  have hc : 1 < c := by
    rw [show c = k * (n-k+m:ℕ) / z by rfl,lt_div_iff₀ hz]
    linarith only [mul_le_mul hk5 hp (by norm_num) (by linarith),hz4]
  have hc' : 0 < c := by linarith
  have hdim : r = k ∨ Fintype.card (Fin n) = r+k := by rw [Fintype.card_fin]; omega
  dsimp only
  intro U ho
  have hW := hv.weighted_min hk' hle U (ortho_full ho) hdim (fun _ => c⁻¹)
    (fun _ => inv_pos.mpr hc') (fun _ => inv_lt_one_of_one_lt₀ hc)
  have hsum (T : Finset (Fin n)) (hT : T.card = k-m) :
      ∑ _i ∈ Tᶜ, c⁻¹ ≤ z / k := by
    rw [sum_const,card_compl,Fintype.card_fin,hT,nsmul_eq_mul,
      show n-(k-m) = n-k+m by omega]
    have h₁ : (0:ℝ) < k := by linarith
    have h₂ : (0:ℝ) < ((n-k+m:ℕ):ℝ) := by linarith
    apply le_of_eq
    unfold c
    field_simp
  obtain ⟨S,hS,hx⟩ := hW hsum
  have hcap : Captures (signals U) r c⁻¹ :=
    ⟨S,hS,fun x => by rw [mul_sum]; exact hx x⟩
  obtain ⟨e,he⟩ := matrix_capture ho (by simp; omega) hcap
  have floor (x) : x ⬝ᵥ x ≤ c * ((rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x)) :=
    (inv_mul_le_iff₀ hc').mp (he x)
  have hdet : (rows U e).det ≠ 0 := by
    intro hzero
    obtain ⟨x,hx,hzero⟩ := exists_mulVec_eq_zero_iff.mpr hzero
    specialize floor x
    rw [hzero,zero_dotProduct,mul_zero] at floor
    exact (self_pos hx).not_ge floor
  refine ⟨e,hdet,fun y => ?_⟩
  change _ ≤ c * _
  simpa only [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),one_mulVec]
    using floor ((rows U e)⁻¹ *ᵥ y)

theorem bound (hv : Valid m R z) (hk : R ≤ min r (n-r)) :
    let k := min r (n-r)
    (t r n)^2 ≤ k * ((n:ℝ)-k+m) / z := by
  have hm := hv.1
  have hmR := hv.2.1
  have hn : r < n := by omega
  have h := (t_sq_le_iff (by omega) hn _).mpr (hv.inverse hk)
  simpa only [Nat.cast_add,Nat.cast_sub (by omega : min r (n-r) ≤ n)] using h

#print axioms strict
#print axioms inverse
#print axioms bound
end Volume.Flags.Valid

variable {r n : ℕ}
theorem t_flags (hk : 34 ≤ min r (n-r)) :
    let k := min r (n-r)
    (t r n)^2 ≤ k * ((n:ℝ)-k+5) / 3 := by
  simpa using row34.bound hk

theorem t_flags_large (hk : 5000 ≤ min r (n-r)) :
    let k := min r (n-r)
    (t r n)^2 ≤ 33/106 * k * ((n:ℝ)-k+2048) := by
  have h := row5000.bound hk
  simp only [Nat.cast_ofNat] at h
  convert h using 1
  ring

#print axioms t_flags
#print axioms t_flags_large
end RA18
