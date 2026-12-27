module
public import RA18.Cauchy
@[expose] public section
/-! A local exchange inequality for squared Plücker coordinates. -/
open Matrix Finset
noncomputable section
namespace RA18.Radial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

def weight (A : Frame ι r) (S : Finset ι) := (Volume.realGram A S).det

omit [Fintype ι] [DecidableEq ι] in
lemma weight_nn (A : Frame ι r) (S : Finset ι) : 0 ≤ weight A S :=
  (Volume.gram_psd A S).det_nonneg

omit [Fintype ι] [DecidableEq ι] in
lemma gram_map (A : Frame ι r) (f : Fin r ↪ ι) :
    Volume.realGram A (univ.map f) = (rows A f)ᵀ * rows A f := by
  ext i j
  simp [Volume.realGram,Finset.sum_map,Matrix.sum_apply,Matrix.mul_apply,
    vecMulVec,rows]

omit [Fintype ι] [DecidableEq ι] in
lemma weight_map (A : Frame ι r) (f : Fin r ↪ ι) :
    weight A (univ.map f) = (rows A f).det ^ 2 := by
  rw [weight,gram_map,det_mul,det_transpose,sq]

def move (S : Finset ι) (i j : ι) := insert j (S.erase i)

omit [Fintype ι] in
lemma weight_move (A : Frame ι r) (f : Fin r ↪ ι) (i : Fin r) (y : ι)
    (hy : y ∉ univ.map f) :
    weight A (move (univ.map f) (f i) y) =
      ((rows A f).updateRow i (A y)).det ^ 2 := by
  have hn (k : Fin r) : f k ≠ y := fun he => hy (mem_map.mpr ⟨k,mem_univ _,he⟩)
  let g : Fin r ↪ ι := ⟨fun k => if k = i then y else f k, by
    intro k l
    dsimp only
    split_ifs with h1 h2 h2
    · exact fun _ => h1.trans h2.symm
    · exact fun h => ((hn l) h.symm).elim
    · exact fun h => ((hn k) h).elim
    exact fun h => f.injective h⟩
  have hg' (k : Fin r) : g k = if k = i then y else f k := rfl
  have he : univ.map g = move (univ.map f) (f i) y := by
    ext z
    rw [move,mem_map,mem_insert,mem_erase,mem_map]
    constructor
    · rintro ⟨k,_,rfl⟩
      by_cases h : k = i
      · exact Or.inl (ite_eq_left h)
      exact Or.inr ⟨by simp [hg',h], k,mem_univ _,(ite_eq_right h).symm⟩
    rintro (rfl|⟨h,k,_,rfl⟩)
    · exact ⟨i,mem_univ _,ite_eq_left rfl⟩
    exact ⟨k,mem_univ _,ite_eq_right (fun hk => h (congrArg f hk))⟩
  have hg : rows A g = (rows A f).updateRow i (A y) := by
    ext k j
    by_cases h : k = i <;> simp [rows,updateRow_apply,hg',h]
  rw [← he,weight_map,hg]

omit [Fintype ι] in
lemma weight_move_coeff (A : Frame ι r) (f : Fin r ↪ ι) (i : Fin r) (y : ι)
    (hy : y ∉ univ.map f) (hf : (rows A f).det ≠ 0) :
    weight A (move (univ.map f) (f i) y) =
      ((A * (rows A f)⁻¹) y i)^2 * weight A (univ.map f) := by
  let B := rows A f
  have hh : ∑ k, (A * B⁻¹) y k • B k = A y := by
    ext j
    calc
      _ = ((A * B⁻¹) * B) y j := by
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mul_apply]
      _ = _ := by rw [Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hf),
                       Matrix.mul_one]
  have hu := det_updateRow_sum B i ((A * B⁻¹) y)
  rw [hh,smul_eq_mul] at hu
  rw [weight_move A f i y hy,weight_map]
  change (B.updateRow i (A y)).det ^ 2 = _
  rw [hu,mul_pow]

/-- Every nonsingular choice loses at least this much energy off its rows. -/
def Loss (A : Frame ι r) (D : ℝ) : Prop :=
  ∀ f : Fin r ↪ ι, (rows A f).det ≠ 0 → ∃ y : Fin r → ℝ, y ≠ 0 ∧
    (D+1) * (y ⬝ᵥ y) ≤ (A *ᵥ ((rows A f)⁻¹ *ᵥ y)) ⬝ᵥ (A *ᵥ ((rows A f)⁻¹ *ᵥ y))

lemma local_bound (A : Frame ι r) (D : ℝ) (hbad : Loss A D)
    (f : Fin r ↪ ι) (hf : (rows A f).det ≠ 0) :
    D ≤ ∑ j ∈ univ \ univ.map f, ∑ i, ((A * (rows A f)⁻¹) j i)^2 := by
  obtain ⟨y,hy,h⟩ := hbad f hf
  let C := A * (rows A f)⁻¹
  rw [mulVec_mulVec] at h
  have hs (i : Fin r) : (C *ᵥ y) (f i) = y i := by
    change ((rows A f * (rows A f)⁻¹) *ᵥ y) i = _
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hf),one_mulVec]
  apply le_of_mul_le_mul_right _ (self_pos hy)
  rw [Finset.sum_mul]
  calc
    _ ≤ (C *ᵥ y) ⬝ᵥ (C *ᵥ y) - y ⬝ᵥ y := by linarith
    _ = ∑ j ∈ univ \ univ.map f, ((C *ᵥ y) j)^2 := by
      rw [sum_sdiff_eq_sub (subset_univ _),sum_map]
      simp only [hs,dotProduct,sq]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      simpa only [dotProduct,sq,mulVec,C] using sum_mul_sq_le_sq_mul_sq univ (C j) y

/-- The inequality also holds at singular vertices because their left hand side is zero. -/
theorem local_exchange (A : Frame ι r) (D : ℝ) (hbad : Loss A D)
    (S : Finset ι) (hS : S.card = r) :
    D * weight A S ≤ ∑ j ∈ univ \ S, ∑ i ∈ S, weight A (move S i j) := by
  let f : Fin r ↪ ι := (equivFinOfCardEq hS).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he : univ.map f = S := by
    ext i
    rw [mem_map]
    constructor
    · rintro ⟨j,_,rfl⟩
      exact ((equivFinOfCardEq hS).symm j).property
    intro hi
    exact ⟨equivFinOfCardEq hS ⟨i,hi⟩,mem_univ _,by simp [f]⟩
  rw [← he]
  by_cases hf : (rows A f).det = 0
  · rw [weight_map,hf]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => weight_nn _ _
  refine (mul_le_mul_of_nonneg_right (local_bound A D hbad f hf) (weight_nn _ _)).trans ?_
  apply le_of_eq
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_mul,sum_map]
  exact Finset.sum_congr rfl fun i _ =>
    (weight_move_coeff A f i j (mem_sdiff.mp hj).2 hf).symm

#print axioms local_exchange
end RA18.Radial
