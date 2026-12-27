module
public import RA18.Induct
public import RA18.FourthSupport
@[expose] public section
/-! A uniform improvement of the maximum-volume bound via the degree-three
volume polynomial. Keep only the mass remaining after r−3 deletions. -/
open Matrix Finset
noncomputable section
namespace RA18
namespace Volume

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
theorem all_positive (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (b : ℝ) (hb : 0 < b) (hr : 3 ≤ r)
    (A : Frame ι r) (ha : isotropic A d) (hs : Budget d univ r b) :
    ∀ x : ℝ, x ≤ cut r b → 0 < poly A d x :=
  propagate (base_support laws) d hd b hb hr A ha univ (by simp) hs

theorem all_selection (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (b : ℝ) (hb : 0 < b) (hr : 3 ≤ r)
    (A : Frame ι r) (ha : isotropic A d) (hs : Budget d univ r b) :
    ∃ S : Finset ι, S.card = r ∧
      (realGram A S - cut r b • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef :=
  select (base_support laws) d hd b hb hr A ha hs

omit [Fintype ι] [DecidableEq ι] in
lemma gram_sq (A : Frame ι r) (S : Finset ι) (x : Fin r → ℝ) :
    x ⬝ᵥ (realGram A S *ᵥ x) = ∑ i ∈ S, ((A *ᵥ x) i)^2 := by
  rw [realGram,sum_mulVec,dotProduct_sum]
  apply sum_congr rfl
  intro i _
  rw [vecMulVec_mulVec,dotProduct_smul,dotProduct_comm x (A i),sq]
  rfl

omit [DecidableEq ι] in
lemma iso_normalize (A : Frame ι r) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (ha : full A) :
    isotropic (A * (root (Three.scale d A))⁻¹) d := by
  let H := Three.scale d A
  let B := A * (root H)⁻¹
  have hf := Three.scale_full d hd _ ha
  have he : normalizeFrame H = Three.scale d B := by
    ext i j
    simp [normalizeFrame,B,H,Three.scale,Matrix.mul_apply,mul_assoc,mul_sum]
  have ho := normalized hf
  change (normalizeFrame H)ᵀ * normalizeFrame H = 1 at ho
  rw [he] at ho
  unfold isotropic
  rw [← ho]
  ext j k
  rw [Matrix.sum_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  change d i * (B i j * B i k) =
    (Real.sqrt (d i) * B i j) * (Real.sqrt (d i) * B i k)
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (hd i).le]

end Volume

open Volume
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ℕ}

omit [DecidableEq ι] in
lemma strict_of_normalized (A : Frame ι r) (hf : full A)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (S : Finset ι)
    (hp : (realGram (A * (root (Three.scale w A))⁻¹) S - 1).PosDef) :
    (realGram A S - ∑ i, w i • vecMulVec (A i) (A i)).PosDef := by
  let C := (root (Three.scale w A))⁻¹
  have hu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr
    (isUnit_iff_ne_zero.mpr (det_ne_zero_of_left_inverse
      (mul_nonsing_inv _ (root_unit (Three.scale_full w hw _ hf)))))
  have hc : Cᵀ * (∑ i, w i • vecMulVec (A i) (A i)) * C = 1 := by
    apply Eq.trans _ (iso_normalize A w hw hf)
    rw [Matrix.mul_sum,Matrix.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Matrix.mul_smul,Matrix.smul_mul,mul_vecMulVec,vecMulVec_mul,mulVec_transpose]
    rfl
  apply hu.posDef_star_left_conjugate_iff.mp
  rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,
      Matrix.sub_mul,hc,← Fourth.realGram_mul]
  exact hp

omit [DecidableEq ι] in
lemma weighted_of_strict (A : Frame ι r) (w : ι → ℝ)
    (h : ∃ S : Finset ι, S.card = r ∧
      (realGram A S - ∑ i, w i • vecMulVec (A i) (A i)).PosDef) : Weighted A w := by
  obtain ⟨S,hS,hp⟩ := h
  refine ⟨S,hS.le,fun x => ?_⟩
  have hx := hp.posSemidef.dotProduct_mulVec_nonneg x
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,gram_sq,sum_mulVec,dotProduct_sum] at hx
  refine le_trans (le_of_eq ?_) hx
  apply sum_congr rfl
  intro i _
  rw [smul_mulVec,vecMulVec_mulVec,dotProduct_smul,dotProduct_smul,
    dotProduct_comm x (A i),sq]
  rfl

theorem weighted_budget_strict (hr : 3 ≤ r) (A : Frame ι r) (hf : full A)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∀ T : Finset ι, T.card = r-3 → ∑ i ∈ Tᶜ, w i ≤ 21 / (8*r)) :
    ∃ S : Finset ι, S.card = r ∧
      (realGram A S - ∑ i, w i • vecMulVec (A i) (A i)).PosDef := by
  have hh : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hb : Budget w univ r (21 / (8*r)) := by
    intro T _ hc
    simpa only [Finset.compl_eq_univ_sdiff] using hs T hc
  obtain ⟨S,hS,hP⟩ := all_selection w hw _ (by positivity : 0 < 21/ (8*(r:ℝ))) hr
    _ (iso_normalize A w hw hf) hb
  have he : cut r (21/(8*r)) = 1 := by unfold cut; field_simp
  rw [he,one_smul] at hP
  exact ⟨S,hS,strict_of_normalized A hf w hw S hP⟩

#print axioms weighted_budget_strict
#print axioms weighted_of_strict

/-- Total weight may exceed one. It suffices to bound every sum
remaining after removing any r−3 entries. -/
theorem weighted_budget (hr : 3 ≤ r) (A : Frame ι r) (hf : full A)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∀ T : Finset ι, T.card = r-3 → ∑ i ∈ Tᶜ, w i ≤ 21 / (8*r)) :
    Weighted A w :=
  weighted_of_strict A w (weighted_budget_strict hr A hf w hw hs)

theorem weighted_min (hk : 3 ≤ k) (A : Frame ι r) (hf : full A)
    (hdim : r = k ∨ Fintype.card ι = r+k)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i < 1)
    (hs : ∀ T : Finset ι, T.card = k-3 → ∑ i ∈ Tᶜ, w i ≤ 21 / (8*k)) :
    Weighted A w := by
  rcases hdim with h|h
  · subst r
    exact weighted_budget hk A hf w hw hs
  obtain ⟨N,hn,ho⟩ := kernel_frame A h.ge
  exact complement_at A N h hn ho w hw hl
    (weighted_budget hk _ (full_rescale N hn w hw hl) w hw hs)

/-- The squared inverse spectral norm bound is (8/21) times the smaller
dimension times the larger dimension plus three inside the second factor. -/
theorem all_ranks {n r : ℕ} (hr : r ≤ n) (hk : 3 ≤ min r (n-r))
    (U : Frame (Fin n) r) (ho : ortho U) :
    let k := min r (n-r)
    ∃ e : Fin r ↪ Fin n, (rows U e).det ≠ 0 ∧
      ∀ y, ((rows U e)⁻¹ *ᵥ y) ⬝ᵥ ((rows U e)⁻¹ *ᵥ y) ≤
        ((8:ℝ)/21 * k * (n-k+3:ℕ)) * (y ⬝ᵥ y) := by
  let k := min r (n-r)
  have hk' : 3 ≤ k := hk
  have hle : k ≤ n := by omega
  have hk3 : (3:ℝ) ≤ k := by exact_mod_cast hk'
  have hp : (3:ℝ) ≤ ((n-k+3:ℕ):ℝ) := by exact_mod_cast (by omega : 3 ≤ n-k+3)
  let c : ℝ := 8/21 * k * (n-k+3:ℕ)
  have hc : 1 < c := by unfold c; nlinarith [mul_le_mul hk3 hp (by norm_num) (by linarith)]
  have hc' : 0 < c := by linarith
  have hdim : r = k ∨ Fintype.card (Fin n) = r+k := by rw [Fintype.card_fin]; omega
  have hW := weighted_min hk' U (ortho_full ho) hdim (fun _ => c⁻¹)
    (fun _ => inv_pos.mpr hc') (fun _ => inv_lt_one_of_one_lt₀ hc)
  have hsum (T : Finset (Fin n)) (hT : T.card = k-3) :
      ∑ _i ∈ Tᶜ, c⁻¹ ≤ 21 / (8*(k:ℝ)) := by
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

#print axioms weighted_budget
#print axioms weighted_min
#print axioms all_ranks
end RA18
