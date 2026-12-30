import KE01.Kernel
import KE01.StackLeverage

noncomputable section
open Matrix Finset
namespace KE01.MaskBarrier

variable {n : ℕ} {u c M : ℝ} {A : Mat n}

/-- Keep the union of the marked rows and columns. -/
def retain (A : Mat n) (R C : Finset (Fin n)) : Mat n :=
  Matrix.of fun i j => if i ∈ R ∨ j ∈ C then A i j else 0

theorem score_lower (X : Mat n) (hu : 0 < u) (i : Fin n) (x : Vec n) :
    2 * (x ⬝ᵥ X i) - Stack.ridge X u x ≤ Stack.score X u i := by
  let G := Xᵀ * X + u • (1 : Mat n)
  have hpos : G.PosDef := by
    have h : (Xᵀ * X).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
    unfold G
    rw [add_comm]
    exact (PosDef.one.smul hu).add_posSemidef h
  let y := G⁻¹ *ᵥ X i
  have hy : G *ᵥ y = X i := by
    unfold y
    have hunit : IsUnit G.det := by rw [← isUnit_iff_isUnit_det]; exact hpos.isUnit
    rw [mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
  have hid (a b : Vec n) :
      a ⬝ᵥ (G *ᵥ b) = (X *ᵥ a) ⬝ᵥ (X *ᵥ b) + u * (a ⬝ᵥ b) := by
    unfold G
    rw [add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_transpose_mulVec, dotProduct_smul, dotProduct_comm (X *ᵥ b) (X *ᵥ a)]
    rfl
  have h₁ : Stack.score X u i = (X *ᵥ y) ⬝ᵥ (X *ᵥ y) + u * (y ⬝ᵥ y) := by
    rw [← hid, hy]
    exact dotProduct_comm _ _
  have h₂ := hid x y
  rw [hy] at h₂
  have h₃ := add_nonneg (len2_nonneg (X *ᵥ x - X *ᵥ y))
      (mul_nonneg hu.le (len2_nonneg (x - y)))
  simp only [len2, sub_dotProduct, dotProduct_sub, dotProduct_comm y x,
      dotProduct_comm (X *ᵥ y) (X *ᵥ x)] at h₃
  rw [h₁, h₂]
  unfold Stack.ridge len2
  linarith

theorem score_diag (X : Mat n) (hu : 0 < u) (i : Fin n)
    (hd : 1 ≤ X i i) (hcol : ∑ j, (X j i)^2 ≤ 4) :
    1 / (4 + u) ≤ Stack.score X u i := by
  let b := 1/(4+u)
  let e : Vec n := Pi.single i 1
  have hb : 0 < b := by unfold b; positivity
  have he : e ⬝ᵥ X i = X i i := by simp [e, dotProduct, Pi.single_apply]
  have hn : len2 e = 1 := by simp [e, len2, dotProduct, Pi.single_apply]
  have hf : len2 (X *ᵥ e) ≤ 4 := by
    unfold e
    rw [mulVec_single_one, len2_sum]
    exact hcol
  have hs (x : Vec n) : len2 (b • x) = b^2 * len2 x := by
    rw [len2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, len2]
    ring
  refine le_trans ?_ (score_lower X hu i (b • e))
  rw [smul_dotProduct, smul_eq_mul, he, Stack.ridge, mulVec_smul, hs, hs, hn]
  have heq : b^2 * (4+u) = b := by unfold b; field_simp
  change b ≤ _
  linarith [mul_le_mul_of_nonneg_left hf (sq_nonneg b), mul_le_mul_of_nonneg_left hd hb.le]

private theorem mask_bounds (R C : Finset (Fin n))
    (ha : ∀ i j, 0 ≤ A i j) (i j : Fin n) :
    0 ≤ retain A R C i j ∧ retain A R C i j ≤ A i j := by
  simp only [retain, of_apply]
  split <;> simp [ha]

private theorem mass_entries (R C : Finset (Fin n))
    (ha : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, ∑ j, A i j = M) (hc : ∀ j, ∑ i, A i j = M) :
    (∑ i, ∑ j, retain A R C i j) ≤ 2 * ((R ∪ C).card:ℝ) * M := by
  let S := R ∪ C
  have he (i j : Fin n) :
      retain A R C i j ≤ (if i ∈ S then A i j else 0) + if j ∈ S then A i j else 0 := by
    simp only [retain, of_apply]
    split
    next h =>
      rcases h with h|h
      · rw [ite_eq_left (show i ∈ S from mem_union_left _ h)]
        split <;> simp [ha]
      · rw [ite_eq_left (show j ∈ S from mem_union_right _ h)]
        split <;> simp [ha]
    next =>
      split <;> split <;> simp [ha, add_nonneg (ha i j) (ha i j)]
  have hsum := sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun j _ => he i j))
  refine hsum.trans ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => if j ∈ S then A i j else 0)]
  have h₁ (i : Fin n) : (∑ j, if i ∈ S then A i j else 0) = if i ∈ S then M else 0 := by
    by_cases h : i ∈ S <;> simp [h, hr]
  have h₂ (j : Fin n) : (∑ i, if j ∈ S then A i j else 0) = if j ∈ S then M else 0 := by
    by_cases h : j ∈ S <;> simp [h, hc]
  simp only [h₁, h₂, ← sum_filter]
  have heq : univ.filter (fun x => x ∈ S) = S := by ext; simp
  rw [heq, sum_const, nsmul_eq_mul]
  unfold S
  exact le_of_eq (by ring)

private theorem mask_constant (R C : Finset (Fin n))
    (ha : ∀ i j, 0 ≤ A i j) (hM : 0 < M)
    (hr : ∀ i, ∑ j, A i j = M) (hc : ∀ j, ∑ i, A i j = M) :
    len2 (retain A R C *ᵥ (1 : Vec n)) ≤ 2 * ((R ∪ C).card:ℝ) * M^2 := by
  have h (i : Fin n) :
      (∑ j, retain A R C i j)^2 ≤ M * ∑ j, retain A R C i j := by
    have hl : 0 ≤ ∑ j, retain A R C i j := sum_nonneg
      (fun j _ => (mask_bounds R C ha i j).1)
    have hu : ∑ j, retain A R C i j ≤ M := (sum_le_sum
      (fun j _ => (mask_bounds R C ha i j).2)).trans_eq (hr i)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hu hl
  rw [len2_sum]
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mass_entries R C ha hr hc) hM.le).trans ?_
  exact le_of_eq (by ring)

theorem retained_size (R C : Finset (Fin n))
    (ha : ∀ i j, 0 ≤ A i j) (hM : 0 < M)
    (hr : ∀ i, ∑ j, A i j = M) (hc : ∀ j, ∑ i, A i j = M)
    (hu : u ≤ c * M^2 / 2) (hpos : 0 ≤ c) (hu' : 0 < u)
    (happrox : ∀ x, c * Stack.ridge A u x ≤ Stack.ridge (retain A R C) u x) :
    c * n / 4 ≤ ((R ∪ C).card : ℝ) := by
  have hall := happrox (1 : Vec n)
  have h₁ : len2 (1 : Vec n) = n := by simp [len2_sum]
  have h₂ : len2 (A *ᵥ (1 : Vec n)) = n * M^2 := by
    simp [len2_sum, mulVec, dotProduct, hr]
  unfold Stack.ridge at hall
  rw [h₁, h₂] at hall
  have hbound := mask_constant R C ha hM hr hc
  apply le_of_mul_le_mul_right _ (by positivity : 0 < M^2)
  linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n),
    show 0 ≤ c * u * n by positivity]

/-- Any union mask preserving the ridge in one direction on a regular
nonnegative input forces high total row leverage at small shifts. -/
theorem score_mass_lower (R C : Finset (Fin n))
    (ha : ∀ i j, 0 ≤ A i j) (hM : 0 < M)
    (hr : ∀ i, ∑ j, A i j = M) (hc : ∀ j, ∑ i, A i j = M)
    (hd : ∀ i, 1 ≤ A i i) (hcol : ∀ j, ∑ i, (A i j)^2 ≤ 4)
    (hu : u ≤ c * M^2 / 2) (hpos : 0 ≤ c) (hu' : 0 < u)
    (happrox : ∀ x, c * Stack.ridge A u x ≤ Stack.ridge (retain A R C) u x) :
    c * n / 4 * (1 / (4 + u)) ≤ ∑ i, Stack.score (retain A R C) u i := by
  have hsize := retained_size R C ha hM hr hc hu hpos hu' happrox
  have hnon (i : Fin n) : 0 ≤ Stack.score (retain A R C) u i := by
    simpa [Stack.ridge, len2] using score_lower (retain A R C) hu' i 0
  have hrep (i : Fin n) (hi : i ∈ R ∪ C) :
      1 / (4 + u) ≤ Stack.score (retain A R C) u i := by
    apply score_diag _ hu'
    · simpa [retain, mem_union.mp hi] using hd i
    · refine (sum_le_sum ?_).trans (hcol i)
      intro j _
      exact pow_le_pow_left₀ (mask_bounds R C ha j i).1 (mask_bounds R C ha j i).2 2
  refine (mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ 1/(4+u))).trans ?_
  have hsum := sum_le_sum hrep
  rw [sum_const, nsmul_eq_mul] at hsum
  exact hsum.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hnon i))


variable {d k : ℕ}

/-- A block diagonal family, with blocks indexed by the fibres of g. -/
def blocks (g : Fin n → Fin k) (d : ℕ) : Mat n :=
  Matrix.of fun i j => (if i = j then 1 else 0) +
    if g i = g j then 1 / Real.sqrt d else 0

theorem block_barrier (g : Fin n → Fin k) (R C : Finset (Fin n))
    (hd : 0 < d) (hg : ∀ j, (univ.filter (fun i => g j = g i)).card = d)
    (hu : u ≤ c * (d:ℝ) / 2) (hpos : 0 ≤ c) (hu' : 0 < u)
    (happrox : ∀ x, c * Stack.ridge (blocks g d) u x ≤
      Stack.ridge (retain (blocks g d) R C) u x) :
    c * n / 4 * (1 / (4+u)) ≤ ∑ i, Stack.score (retain (blocks g d) R C) u i := by
  let s := Real.sqrt (d:ℝ)
  have hs : 1 ≤ s := by
    unfold s
    exact Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  have hp : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have he : s^2 = (d:ℝ) := Real.sq_sqrt (by positivity)
  have hsym (i j) : blocks g d i j = blocks g d j i := by
    simp [blocks, eq_comm]
  have hsum (i : Fin n) : ∑ j, blocks g d i j = 1 + s := by
    simp only [blocks, of_apply, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [← sum_filter, sum_const, hg, nsmul_eq_mul]
    change 1 + d * (1 / s) = _
    rw [← he]
    field_simp
  apply score_mass_lower (M := 1+s) R C _ (by positivity) hsum _
    _ _ _ hpos hu'
  · exact happrox
  · intro i j
    simp only [blocks, of_apply]
    split <;> split <;> positivity
  · intro j
    simp_rw [fun i => hsym i j]
    exact hsum j
  · intro i
    simp only [blocks, of_apply, ↓reduceIte]
    exact le_add_of_nonneg_right (by positivity)
  · intro j
    have hsq (i : Fin n) : (blocks g d i j)^2 =
        (if j = i then (1+2/s) else 0) + (if g j = g i then (1/s)^2 else 0) := by
      rw [hsym]
      simp only [blocks, of_apply]
      by_cases h : j = i
      · subst i
        simp only [↓reduceIte]
        unfold s
        ring
      · simp [h, s]
    simp only [hsq, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [← sum_filter, sum_const, hg, nsmul_eq_mul, ← he]
    have heq : s^2 * (1/s)^2 = 1 := by field_simp
    rw [heq]
    have hdiv : 2/s ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  · refine hu.trans ?_
    rw [← he]
    gcongr
    linarith


def fibre (k d : ℕ) (i : Fin (k*d)) : Fin k :=
  ((finProdFinEquiv (m := k) (n := d)).symm i).1

theorem fibre_size (i : Fin (k*d)) :
    (univ.filter (fun j => fibre k d i = fibre k d j)).card = d := by
  let e : Fin (k*d) ≃ Fin k × Fin d := finProdFinEquiv.symm
  refine Eq.trans ?_ (card_fin d)
  refine card_bij' (fun j _ => (e j).2) (fun a _ => e.symm ((e i).1, a))
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change (e i).1 = (e (e.symm ((e i).1, a))).1
    rw [e.apply_symm_apply]
  · intro j hj
    have h : (e i).1 = (e j).1 := (mem_filter.mp hj).2
    rw [h, Prod.mk.eta, Equiv.symm_apply_apply]
  · intro a _
    simp

private theorem low_rank_shift (g : Fin n → Fin k) (d : ℕ) :
    ∃ (L : Mat n), blocks g d = 1 + L ∧ L.PosSemidef ∧ L.rank ≤ k := by
  let F : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j => if g i = j then 1 else 0
  let b := 1 / Real.sqrt (d:ℝ)
  refine ⟨b • (F * Fᵀ), ?_, ?_, ?_⟩
  · ext i j
    simp [blocks, Matrix.one_apply, F, b, Matrix.mul_apply, eq_comm]
  · have h : (F * Fᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose F
    exact h.smul (by unfold b; positivity)
  · rw [← Matrix.mul_smul]
    exact (rank_mul_le_left _ _).trans (F.rank_le_card_width.trans_eq (Fintype.card_fin _))

private theorem gram_diagonal (A : Mat n) :
    ∃ V : unitaryGroup (Fin n) ℝ,
      (V : Mat n) * (Aᵀ * A - 1) * (V : Mat n)ᵀ =
        diagonal (fun i : Fin n => sv A i ^ 2 - 1) := by
  obtain ⟨U,V,h⟩ := coord_svd A
  let D := diagonal (fun i : Fin n => sv A i)
  have hprod : A * (V : Mat n)ᵀ = (U : Mat n) * D := by
    conv_lhs => lhs; rw [h]
    rw [Matrix.mul_assoc, ortho V, Matrix.mul_one]
  refine ⟨V, ?_⟩
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ortho V, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ A, hprod]
  have ht := congrArg Matrix.transpose hprod
  simp only [transpose_mul, transpose_transpose] at ht
  rw [ht, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Mat n)ᵀ, ortho_t, Matrix.one_mul]
  simp [D, diagonal_mul_diagonal, ← diagonal_one, diagonal_sub, sq]

theorem spectrum (g : Fin n → Fin k) (d : ℕ) (hk : k < n) :
    IsUnit (blocks g d).det ∧ sv (blocks g d) k = 1 ∧ sv (blocks g d) (n-1) = 1 := by
  obtain ⟨L,hL,hpos,hr⟩ := low_rank_shift g d
  let A := blocks g d
  have hunit : IsUnit A.det := by
    rw [← isUnit_iff_isUnit_det, show A = 1 + L from hL]
    exact (PosDef.one.add_posSemidef hpos).isUnit
  have hsym : Lᵀ = L := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hpos.isHermitian.eq
  have hG : Aᵀ * A - 1 = L * (1 + (1+L)) := by
    rw [show A = 1 + L from hL, transpose_add, transpose_one, hsym]
    noncomm_ring
  have hgr : (Aᵀ * A - 1).rank ≤ k := by
    rw [hG]
    exact (rank_mul_le_left _ _).trans hr
  obtain ⟨V,hv⟩ := gram_diagonal A
  have hdiag : (diagonal (fun i : Fin n => sv A i ^ 2 - 1)).rank ≤ k := by
    rw [← hv]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hgr)
  have hbound : sv A k ≤ 1 := by
    classical
    by_contra! h
    rw [rank_diagonal] at hdiag
    let f : Fin (k+1) → {i : Fin n // sv A i ^ 2 - 1 ≠ 0} :=
      fun i => ⟨⟨i.val,by omega⟩, by
        have h₁ := sv_mono A (show i.val ≤ k by omega)
        change sv A i.val ^ 2 - 1 ≠ 0
        nlinarith⟩
    have hfinj : Function.Injective f := by
      intro i j hij
      exact Fin.ext (congrArg (fun a => a.val.val) hij)
    have hcard := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_fin] at hcard
    exact Nat.not_succ_le_self k (hcard.trans hdiag)
  have hlower : 1 ≤ sv A (n-1) := by
    have hGpos : (Aᵀ * A - 1).PosSemidef := by
      have h₁ : (Lᵀ * L).PosSemidef := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self L
      rw [hG, Matrix.mul_add, Matrix.mul_one, Matrix.mul_add, Matrix.mul_one]
      rw [hsym] at h₁
      exact hpos.add (hpos.add h₁)
    have hdiagpos : (diagonal (fun i : Fin n => sv A i ^ 2 - 1)).PosSemidef := by
      rw [← hv]
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hGpos.mul_mul_conjTranspose_same (V : Mat n)
    have hp : 0 ≤ diagonal (fun i : Fin n => sv A i ^ 2 - 1) ⟨n-1,by omega⟩ ⟨n-1,by omega⟩ :=
      hdiagpos.diag_nonneg
    rw [diagonal_apply_eq] at hp
    change 0 ≤ sv A (n-1)^2 - 1 at hp
    nlinarith [sv_nn A (n-1)]
  have hmono := sv_mono A (show k ≤ n-1 by omega)
  exact ⟨hunit, le_antisymm hbound (hlower.trans hmono),
    le_antisymm (hmono.trans hbound) hlower⟩


theorem block_nnz (k : ℕ) (hd : 0 < d) :
    nnz (blocks (fibre k d) d) = k * d^2 := by
  have he (j : Fin (k*d)) : rowWidth (blocks (fibre k d) d) j = d := by
    refine Eq.trans ?_ (fibre_size j)
    unfold rowWidth
    congr 1
    ext i
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, blocks, of_apply]
    by_cases h : j = i
    · subst i
      simp only [↓reduceIte, iff_true]
      positivity
    · by_cases h' : fibre k d j = fibre k d i
      · simp only [h, h', ↓reduceIte, iff_true, zero_add]; positivity
      · simp [h, h']
  simp [nnz, he, pow_two, Nat.mul_assoc]

/-- A family of admissible inputs for which a row/column union mask
that preserves the regularized Gram forces large total ridge leverage.
This is a restriction on this strategy alone. -/
theorem block_family (hk : 0 < k) (hd : 2 ≤ d) :
    let A := blocks (fibre k d) d
    IsUnit A.det ∧ nnz A = k*d^2 ∧ sv A k = 1 ∧ sv A (k*d-1) = 1 ∧
    ∀ (c u : ℝ) (R C : Finset (Fin (k*d))), 0 ≤ c → 0 < u → u ≤ c * d / 2 →
      (∀ x, c * Stack.ridge A u x ≤ Stack.ridge (retain A R C) u x) →
      c * (k*d:ℕ) / 4 * (1 / (4+u)) ≤ ∑ i, Stack.score (retain A R C) u i := by
  have hk' : k < k*d := by nlinarith
  have hd' : 0 < d := by omega
  obtain ⟨hunit,hsv,hmin⟩ := spectrum (fibre k d) d hk'
  refine ⟨hunit, block_nnz k hd', hsv, hmin, ?_⟩
  intro c u R C hc hu hu' happrox
  exact block_barrier (fibre k d) R C hd' fibre_size hu' hc hu happrox

end KE01.MaskBarrier
