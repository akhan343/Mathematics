module
public import RA18.DualEquality
public import RA18.LongSupport
public import RA18.Quadratic
public import RA18.DerivativeLong
@[expose] public section
/-! Strengthened bound in rank at least eight via the first and third derivatives. -/
open Matrix Finset
noncomputable section
namespace RA18
namespace Volume
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem long (hr : 8 ≤ r) : RootEstimate ι r (54/19) := by
  intro d hd b hb A ha L hl hs
  rw [show (54/19:ℝ)/(r*b) = 54/(19*r*b) by rw [div_div, mul_assoc]]
  apply long_transfer r hr _ b hb (poly_rooted laws A d ha hd) (poly_left laws A d ha hd)
  · exact fun x hx hu => first_support (by omega) d hd A ha L hl b x hs hb hx hu
  · intro x hx hu
    have h := desc_support (by omega) d hd A ha L hl b x 0 hs
    simp only [zero_mul,zero_div,add_zero] at h
    apply h
    intro B hB S hS hsb
    apply base_support laws B d hB hd S hS x hx
    apply (mul_le_mul_of_nonneg_left hsb hx).trans
    rw [le_div_iff₀ (by positivity)] at hu
    linarith
  intro x hx hu
  rw [show (1/5:ℝ)*6*x^2 = (1/5)*x^2*6 by ring]
  apply desc_support (by omega) d hd A ha L hl b x ((1/5)*x^2) hs
  intro B hB S hS hsb
  apply quadratic_base laws B d hB hd S hS x hx
  apply (mul_le_mul_of_nonneg_left hsb hx).trans
  rw [le_div_iff₀ (by positivity)] at hu
  linarith

theorem long_selection (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (b : ℝ) (hb : 0 < b) (hr : 8 ≤ r)
    (A : Frame ι r) (ha : isotropic A d) (hs : Budget d univ r b) :
    ∃ S : Finset ι, S.card = r ∧
      (realGram A S - ((54/19:ℝ)/(r*b)) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  let c : ℝ := (54/19)/(r*b)
  have hc : 0 < c := by
    have : 0 < r := by omega
    unfold c
    positivity
  have hp (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) c) :
      0 < (profile A d x).re := by
    rw [profile_real laws _ _ ha,Complex.ofReal_re]
    exact long hr d hd b hb A ha univ (by simp) hs x hx.2
  obtain ⟨S,hS,_,h⟩ := Volume.delete A _ (pmass_nn A d (fun i => (hd i).le))
    (pmass_hereditary A d hd) univ _ (by linarith : -1 < c) hp
  exact ⟨S,(mem_powersetCard.mp hS).2,h⟩

#print axioms long
#print axioms long_selection
end Volume

open Volume
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ℕ}

theorem long_budget_strict (hr : 8 ≤ r) (A : Frame ι r) (hf : full A)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∀ T : Finset ι, T.card = r-3 → ∑ i ∈ Tᶜ, w i ≤ 54 / (19*r)) :
    ∃ S : Finset ι, S.card = r ∧
      (realGram A S - ∑ i, w i • vecMulVec (A i) (A i)).PosDef := by
  have hh : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hb : Budget w univ r (54 / (19*r)) := by
    intro T _ hc
    simpa only [Finset.compl_eq_univ_sdiff] using hs T hc
  obtain ⟨S,hS,hP⟩ := long_selection w hw _ (by positivity : 0 < 54/ (19*(r:ℝ))) hr
    _ (iso_normalize A w hw hf) hb
  have he : (54/19:ℝ) / (r * (54/(19*r))) = 1 := by field_simp
  rw [he,one_smul] at hP
  exact ⟨S,hS,strict_of_normalized A hf w hw S hP⟩

#print axioms long_budget_strict

/-- Total weight may exceed one. It suffices to bound every sum
remaining after removing any r−3 entries. -/
theorem long_budget (hr : 8 ≤ r) (A : Frame ι r) (hf : full A)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∀ T : Finset ι, T.card = r-3 → ∑ i ∈ Tᶜ, w i ≤ 54 / (19*r)) :
    Weighted A w :=
  weighted_of_strict A w (long_budget_strict hr A hf w hw hs)

theorem long_min (hk : 8 ≤ k) (A : Frame ι r) (hf : full A)
    (hdim : r = k ∨ Fintype.card ι = r+k)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i < 1)
    (hs : ∀ T : Finset ι, T.card = k-3 → ∑ i ∈ Tᶜ, w i ≤ 54 / (19*k)) :
    Weighted A w := by
  rcases hdim with h|h
  · subst r
    exact long_budget hk A hf w hw hs
  obtain ⟨N,hn,ho⟩ := kernel_frame A h.ge
  exact complement_at A N h hn ho w hw hl
    (long_budget hk _ (full_rescale N hn w hw hl) w hw hs)

/-- The squared inverse spectral norm bound is (19/54) times the smaller
dimension times the larger dimension plus three inside the second factor. -/
theorem long_inverse {n r : ℕ} (hr : r ≤ n) (hk : 8 ≤ min r (n-r))
    (U : Frame (Fin n) r) (ho : ortho U) :
    let k := min r (n-r)
    ∃ e : Fin r ↪ Fin n, (rows U e).det ≠ 0 ∧
      ∀ y, ((rows U e)⁻¹ *ᵥ y) ⬝ᵥ ((rows U e)⁻¹ *ᵥ y) ≤
        ((19:ℝ)/54 * k * (n-k+3:ℕ)) * (y ⬝ᵥ y) := by
  let k := min r (n-r)
  have hk' : 8 ≤ k := hk
  have hle : k ≤ n := by omega
  have hk3 : (8:ℝ) ≤ k := by exact_mod_cast hk'
  have hp : (3:ℝ) ≤ ((n-k+3:ℕ):ℝ) := by exact_mod_cast (by omega : 3 ≤ n-k+3)
  let c : ℝ := 19/54 * k * (n-k+3:ℕ)
  have hc : 1 < c := by unfold c; nlinarith [mul_le_mul hk3 hp (by norm_num) (by linarith)]
  have hc' : 0 < c := by linarith
  have hdim : r = k ∨ Fintype.card (Fin n) = r+k := by rw [Fintype.card_fin]; omega
  have hW := long_min hk' U (ortho_full ho) hdim (fun _ => c⁻¹)
    (fun _ => inv_pos.mpr hc') (fun _ => inv_lt_one_of_one_lt₀ hc)
  have hsum (T : Finset (Fin n)) (hT : T.card = k-3) :
      ∑ _i ∈ Tᶜ, c⁻¹ ≤ 54 / (19*(k:ℝ)) := by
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

#print axioms long_budget
#print axioms long_min
#print axioms long_inverse
theorem t_long (hk : 8 ≤ min r (n-r)) :
    let k := min r (n-r)
    (t r n)^2 ≤ (19:ℝ)/54 * k * ((n:ℝ)-k+3) := by
  have hn : r < n := by omega
  have h := (t_sq_le_iff (by omega) hn _).mpr (long_inverse hn.le hk)
  simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub (by omega : min r (n-r) ≤ n)] using h

#print axioms t_long
end RA18

