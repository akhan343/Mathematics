module
public import RA18.Ellipsoid
@[expose] public section

/-! A six-row projection criterion for the weighted three-column estimate,
including nonnegative masses, singular input and complementary rank. -/

open Matrix Finset
noncomputable section
namespace RA18.Three

def SixAt (mass : ℝ) : Prop := ∀ U : Frame (Fin 6) 3, ortho U → ∀ w : Fin 6 → ℝ,
  (∀ i, 0 < w i) → ∑ i, w i = (mass:ℝ) → ∃ e : Fin 3 ↪ Fin 6,
    ((rows U e * (rows U e)ᵀ) - diagonal (w ∘ e)).PosSemidef

def Six := SixAt 0.78

variable {ι : Type} [Fintype ι] {r : ℕ} {mass : ℝ}

lemma transfer (h : SixAt mass) (U : Frame ι 3) (ho : ortho U) (hn : Fintype.card ι = 6)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i,w i = mass) :
    ∃ e : Fin 3 ↪ ι, ((rows U e * (rows U e)ᵀ) - diagonal (w ∘ e)).PosSemidef := by
  let E := (Fintype.equivFinOfCardEq hn).symm
  let V := U.submatrix E id
  have hv : ortho V := by
    unfold ortho
    rw [← ho]
    ext i j
    exact E.sum_comp fun k => U k i * U k j
  obtain ⟨f,hf⟩ := h V hv (w ∘ E) (fun i => hw _) ((E.sum_comp w).trans hs)
  exact ⟨f.trans E.toEmbedding,hf⟩

def scale (w : ι → ℝ) (A : Frame ι r) : Frame ι r :=
  Matrix.of fun i j => Real.sqrt (w i) * A i j

omit [Fintype ι] in
lemma scale_eval (w : ι → ℝ) (A : Frame ι r) (x) (i) :
    (scale w A *ᵥ x) i = Real.sqrt (w i) * (A *ᵥ x) i := by
  simp [scale,mulVec,dotProduct,mul_assoc,mul_sum]

omit [Fintype ι] in
lemma scale_full (w : ι → ℝ) (hw : ∀ i, 0 < w i) (A : Frame ι r)
    (ha : full A) : full (scale w A) := by
  intro x y he
  apply ha
  ext i
  have h := congrFun he i
  rw [scale_eval,scale_eval] at h
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne' h

omit [Fintype ι] in
lemma unscale (B : Frame ι r) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (e : Fin r ↪ ι)
    (he : (rows (scale w B) e * (rows (scale w B) e)ᵀ - diagonal (w ∘ e)).PosSemidef) :
    floorAt 1 (rows B e) := by
  have hh : floorAt 1 (rows B e)ᵀ := by
    intro y
    let z := fun i => y i / Real.sqrt (w (e i))
    have hz : (rows (scale w B) e)ᵀ *ᵥ z = (rows B e)ᵀ *ᵥ y := by
      ext i
      unfold mulVec dotProduct
      refine sum_congr rfl fun j _ => ?_
      change (Real.sqrt (w (e j)) * B (e j) i) * (y j / Real.sqrt (w (e j))) =
        B (e j) i * y j
      field_simp [(Real.sqrt_pos.mpr (hw (e j))).ne']
    have hd : z ⬝ᵥ (diagonal (w ∘ e) *ᵥ z) = y ⬝ᵥ y := by
      unfold dotProduct
      refine sum_congr rfl fun i _ => ?_
      rw [mulVec_diagonal]
      simp only [Function.comp_apply,z]
      have h := Real.sqrt_pos.mpr (hw (e i))
      field_simp
      rw [Real.sq_sqrt (hw _).le]
    have H := (posSemidef_iff_dotProduct_mulVec.mp he).2 z
    rw [star_trivial,sub_mulVec,dotProduct_sub,hd,sub_nonneg,← mulVec_mulVec,
      dotProduct_mulVec,← mulVec_transpose,hz] at H
    simpa using H
  simpa using floor_transpose hh

lemma full_case (h : SixAt mass) (A : Frame ι 3) (hn : Fintype.card ι = 6) (ha : full A)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = mass) :
    Weighted A w := by
  let C := scale w A
  let B := A * (root C)⁻¹
  have hc : full C := scale_full w hw A ha
  have hu : normalizeFrame C = scale w B := by
    ext i j
    simp [normalizeFrame,B,C,scale,Matrix.mul_apply,mul_assoc,mul_sum]
  obtain ⟨e,he⟩ := transfer h _ (normalized hc) hn w hw hs
  rw [hu] at he
  have hf := unscale B w hw e he
  refine ⟨univ.map e,by simp,fun x => ?_⟩
  specialize hf (root C *ᵥ x)
  have hg : (root C *ᵥ x) ⬝ᵥ (root C *ᵥ x) = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    rw [← norm_eq (normalized hc),mulVec_mulVec,normalizeFrame,Matrix.mul_assoc,
      nonsing_inv_mul _ (root_unit hc),Matrix.mul_one]
  have hb : rows B e *ᵥ (root C *ᵥ x) = rows A e *ᵥ x := by
    have hB : rows B e = rows A e * (root C)⁻¹ :=
      submatrix_mul _ _ e id id Function.bijective_id
    rw [hB,mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul _ (root_unit hc),Matrix.mul_one]
  rw [hg,hb,Nat.cast_one,one_mul] at hf
  rw [sum_map]
  change _ ≤ ∑ i, ((rows A e *ᵥ x) i)^2
  simpa only [C,dotProduct,← sq,scale_eval,mul_pow,Real.sq_sqrt (hw _).le] using hf

lemma zero_row (A : Frame ι r) (hsize : Fintype.card ι ≤ r+3) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1) (i : ι) (hi : w i = 0) :
    Weighted A w := by
  classical
  have hh : ∑ j ∈ univ.erase i, w j ≤ 1 := by
    simpa [sum_erase_eq_sub (mem_univ i),hi] using hs
  obtain ⟨t,ht,he⟩ := small A (univ.erase i)
    (by rw [card_erase_of_mem (mem_univ i),card_univ]; omega) w (fun j _ => hw j) hh
  exact ⟨t,ht,fun x => by simpa [sum_erase_eq_sub (mem_univ i),hi] using he x⟩

lemma six_case (h : SixAt mass) (hmass : mass < 1) (A : Frame ι 3) (hn : Fintype.card ι = 6)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ mass) :
    Weighted A w := by
  classical
  by_cases hz : ∃ i, w i = 0
  · obtain ⟨i,hi⟩ := hz
    exact zero_row A (by omega) w hw (by linarith) i hi
  push Not at hz
  by_contra hbad
  have hD := (six_ellipsoid A hn w hw (by linarith) hbad).1
  have ha : full A := by
    intro x y hxy
    have hz : design A *ᵥ eval3 (x-y) = 0 := by
      ext i
      change mono3 (A i) ⬝ᵥ eval3 (x-y) = 0
      rw [square_eval]
      change ((A *ᵥ (x-y)) i)^2 = 0
      rw [mulVec_sub,hxy,sub_self]
      simp
    have he := hD (hz.trans (design A).mulVec_zero.symm)
    apply sub_eq_zero.mp
    ext i
    fin_cases i
    · simpa [eval3] using congrFun he 0
    · simpa [eval3] using congrFun he 1
    · simpa [eval3] using congrFun he 2
  let u := fun i => w i + (mass - ∑ j, w j) / 6
  have hle (i) : w i ≤ u i :=
    le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hs) (by norm_num))
  have hu (i) : 0 < u i := (lt_of_le_of_ne (hw i) (hz i).symm).trans_le (hle i)
  have ht : ∑ i, u i = mass := by
    simp only [u,sum_add_distrib,sum_const,card_univ,hn,nsmul_eq_mul]
    norm_num
    ring
  obtain ⟨t,ht',hx⟩ := full_case h A hn ha u hu ht
  exact hbad ⟨t,ht',fun x => (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)).trans (hx x)⟩

/-- Six normalized rows with strictly positive masses of a fixed total mass below one
suffice for arbitrary three-column matrices and nonnegative masses. -/
theorem weightedAt (h : SixAt mass) (hmass : mass < 1) (A : Frame ι 3) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ (mass:ℝ)) :
    Weighted A w := by
  obtain ⟨s,u,_,hc,hu,hm,he⟩ := compress (fun i => mono3 (A i)) univ w (fun i _ => hw i)
  have heq (x) : ∑ i ∈ s, u i * ((A *ᵥ x) i)^2 = ∑ i, w i * ((A *ᵥ x) i)^2 := by
    have hx (i) : ((A *ᵥ x) i)^2 = ∑ j, mono3 (A i) j * eval3 x j := (square_eval _ _).symm
    simp only [hx,moment,he]
  have hh : On A s u := by
    by_cases hn : s.card ≤ 5
    · exact small A s hn u hu (by linarith)
    apply On.extend
    apply six_case h hmass _ (by rw [Fintype.card_coe]; omega) _ (fun i => hu _ i.property)
    rw [sum_coe_sort]
    exact hm.trans hs
  obtain ⟨t,ht,hx⟩ := hh
  exact ⟨t,ht,fun x => (heq x).symm.le.trans (hx x)⟩

theorem corankAt (h : SixAt mass) (hmass : mass < 1) (A : Frame ι r) (hsize : Fintype.card ι = r+3) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ (mass:ℝ)) :
    Weighted A w := by
  by_cases hz : ∃ i, w i = 0
  · obtain ⟨i,hi⟩ := hz
    exact zero_row A hsize.le w hw (by linarith) i hi
  push Not at hz
  have hp (i) : 0 < w i := lt_of_le_of_ne (hw i) (hz i).symm
  have hl (i) : w i < 1 := by
    have hle : w i ≤ ∑ j, w j := single_le_sum (fun j _ => hw j) (mem_univ i)
    linarith
  obtain ⟨N,hN,ho⟩ := kernel_frame A hsize.ge
  exact complement_at A N hsize hN ho w hp hl (weightedAt h hmass _ _ hw hs)

theorem weighted (h : Six) (A : Frame ι 3) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ (0.78:ℝ)) :
    Weighted A w := weightedAt h (by norm_num) A w hw hs

theorem corank (h : Six) (A : Frame ι r) (hsize : Fintype.card ι = r+3) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i ≤ (0.78:ℝ)) :
    Weighted A w := corankAt h (by norm_num) A hsize w hw hs

/-- Conditional spectral estimate for rank or corank three. -/
theorem bound (h : Six) {n r : ℕ} (hr : r ≤ n) (hb : r = 3 ∨ n = r + 3)
    (U : Frame (Fin n) r) (ho : ortho U) :
    ∃ e : Fin r ↪ Fin n, ∀ x, x ⬝ᵥ x ≤ (50/39)*(n:ℝ) *
      ((rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let w := fun _ : Fin n => ((50/39)*(n:ℝ))⁻¹
  have hw (i) : 0 ≤ w i := by unfold w; positivity
  have hs : ∑ i, w i ≤ (0.78:ℝ) := by
    unfold w
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    norm_num
  have hh : Weighted U w := by
    rcases hb with h₁|h₂
    · subst r
      exact weighted h _ _ hw hs
    exact corank h _ (by simpa using h₂) _ hw hs
  obtain ⟨s,hs,hx⟩ := hh
  have hg : Captures (signals U) r ((50/39)*(n:ℝ))⁻¹ :=
    ⟨s,hs,fun x => by rw [mul_sum]; exact hx x⟩
  obtain ⟨e,he⟩ := matrix_capture ho (by simpa using hr) hg
  exact ⟨e,fun x => (inv_mul_le_iff₀ (by positivity : (0:ℝ) < (50/39)*n)).mp (he x)⟩

#print axioms weighted
#print axioms corank
#print axioms bound
end RA18.Three
