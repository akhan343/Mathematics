module
public import RA18.MassLimit
public import RA18.Interior
@[expose] public section
/-! A compact finite-dimensional problem that attains the optimal mass. -/
open Matrix Finset Filter Topology
noncomputable section
namespace RA18.Contact
variable {r m : ℕ}

abbrev Data (m r : ℕ) := (Fin m → Fin r → ℝ) × (Fin m → ℝ)

def space (m r : ℕ) : Set (Data m r) :=
  {p | ortho (Matrix.of p.1) ∧ Feasible (Matrix.of p.1) p.2}

theorem compact_space (m r : ℕ) : IsCompact (space m r) := by
  let : CompactSpace ↥(Metric.sphere (0 : Fin r → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc (S : Choice (Fin m) r) :
      IsClosed {p : Data m r | ∃ x, x ≠ 0 ∧
        sample (Matrix.of p.1) S.val x ≤ cost (Matrix.of p.1) p.2 x} := by
    let R : Set (Data m r × ↥(Metric.sphere (0 : Fin r → ℝ) 1)) :=
      {p | sample (Matrix.of p.1.1) S.val p.2.val ≤ cost (Matrix.of p.1.1) p.1.2 p.2.val}
    have hh : IsClosed R := by
      have h (i : Fin m) : Continuous (fun p : Data m r × ↥(Metric.sphere (0 : Fin r → ℝ) 1) =>
          ((Matrix.of p.1.1 *ᵥ p.2.val) i)^2) := by
        simp only [mulVec,dotProduct,of_apply]
        apply Continuous.pow
        apply continuous_finsetSum
        intro j _
        exact ((continuous_apply j).comp ((continuous_apply i).comp
          (continuous_fst.comp continuous_fst))).mul
          ((continuous_apply j).comp (continuous_subtypeVal.comp continuous_snd))
      exact isClosed_le (continuous_finsetSum _ (fun i _ => h i))
        (continuous_finsetSum _ (fun i _ =>
          ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).mul (h i)))
    convert (isClosedMap_fst_of_compactSpace R hh) using 1
    ext p
    constructor
    · rintro ⟨x,hx,hl⟩
      let y := ‖x‖⁻¹ • x
      have hy : y ∈ Metric.sphere (0 : Fin r → ℝ) 1 := by simp [y,norm_smul,hx]
      refine ⟨(p,⟨y,hy⟩),?_,rfl⟩
      change sample (Matrix.of p.1) S.val y ≤ cost (Matrix.of p.1) p.2 y
      unfold sample cost y
      simp only [mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
      simp only [mul_left_comm (p.2 _) ((‖x‖⁻¹)^2),← mul_sum]
      exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)
    rintro ⟨⟨a,x⟩,h,rfl⟩
    refine ⟨x.val,?_,h⟩
    intro he
    have hx := x.property
    simp [he] at hx
  have ho : IsClosed {p : Data m r | ortho (Matrix.of p.1)} := by
    have h : Continuous (fun p : Data m r => Matrix.of p.1) := continuous_fst
    exact isClosed_eq (h.matrix_transpose.matrix_mul h) continuous_const
  have hclosed : IsClosed (space m r) := by
    unfold space Feasible
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact ho.inter ((isClosed_iInter fun i =>
      isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)).inter
      ((isClosed_le (show Continuous (fun p : Data m r => mass p.2) by unfold mass; fun_prop)
        continuous_const).inter (isClosed_iInter hc)))
  refine (isCompact_Icc (a := ((-1,0) : Data m r)) (b := (1,1))).of_isClosed_subset hclosed ?_
  rintro ⟨A,w⟩ ⟨ha,hw,hs,_⟩
  have h (i j) : (A i j)^2 ≤ 1 := by
    have he := congrFun (congrFun ha j) j
    simp only [Matrix.mul_apply,transpose_apply,of_apply,one_apply_eq] at he
    rw [sq]
    exact (single_le_sum (f := fun i => A i j*A i j)
      (fun i _ => mul_self_nonneg _) (mem_univ i)).trans_eq he
  refine ⟨⟨?_,hw⟩,⟨?_,fun i => (single_le_sum (s := univ) (f := w) (fun j _ => hw j)
    (mem_univ i)).trans hs⟩⟩
  · intro i j
    change -1 ≤ A i j
    nlinarith [h i j]
  intro i j
  change A i j ≤ 1
  nlinarith [h i j]


open Higher

def levels (r : ℕ) : Set ℝ :=
  ⋃ m ∈ Finset.range (count r+1), (fun p : Data m r => mass p.2) '' space m r

theorem compact_levels (r : ℕ) : IsCompact (levels r) :=
  (Finset.range (count r+1)).finite_toSet.isCompact_biUnion fun m _ =>
    (compact_space m r).image (by unfold mass; fun_prop)

lemma normalize_bad (A : Frame (Fin m) r) (ha : full A)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : mass w ≤ 1)
    (hn : ¬Weighted A w) : Feasible (normalizeFrame A) w := by
  refine ⟨hw,hs,fun S => ?_⟩
  obtain ⟨x,hx⟩ : ∃ x, sample A S.val x < cost A w x := by
    by_contra! he
    exact hn ⟨S.val,S.property.le,he⟩
  let y := root A *ᵥ x
  have he : normalizeFrame A *ᵥ y = A *ᵥ x := by
    unfold normalizeFrame y
    rw [mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul _ (root_unit ha),Matrix.mul_one]
  refine ⟨y,?_,?_⟩
  · intro hy
    rw [hy,mulVec_zero] at he
    simp [sample,cost,← he] at hx
  simpa only [sample,cost,he] using hx.le

lemma small_level (hr : 0 < r) (s : ℝ) (hs : 0 < s) (hu : s ≤ 1)
    (hh : 1 < ceilingSq r * s) : ∃ a ∈ levels r, a ≤ s := by
  classical
  by_contra hn
  apply hh.not_ge
  apply le_of_uniform_mass hr hs
  intro n hrn U ho
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨T,u,hT,hpu,hmass,heq⟩ := moments U (fun _ => s/n) (fun i => by positivity)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hn'.ne'] at hmass
  let A := U.submatrix (fun i : T => i.val) id
  let w : T → ℝ := fun i => u i.val
  have hc : Fintype.card T ≤ count r := by simpa using hT
  have hw (i : T) : 0 < w i := hpu _ i.property
  have hm : ∑ i, w i ≤ s := by unfold w; rwa [sum_coe_sort]
  have hf : full A := by
    intro x y he
    apply sub_eq_zero.mp
    by_contra hne
    have hz : A *ᵥ (x-y) = 0 := by rw [mulVec_sub,he,sub_self]
    have he := heq (x-y)
    rw [← sum_coe_sort,← mul_sum] at he
    have h1 (i : T) : (U *ᵥ (x-y)) i.val = 0 := congrFun hz i
    simp only [h1,sq,mul_zero,sum_const_zero] at he
    have hp := self_pos hne
    rw [← norm_eq ho] at hp
    exact (mul_pos (show 0 < s/n by positivity) hp).ne he
  have hW : Weighted A w := by
    by_contra hb
    let E := (Fintype.equivFin T).symm
    let B := A.submatrix E id
    have hbf : full B := by
      intro x y h
      apply hf
      ext i
      obtain ⟨j,rfl⟩ := E.surjective i
      exact congrFun h j
    have hW : ¬Weighted B (w ∘ E) := by
      rintro ⟨T,hT,he⟩
      apply hb
      refine ⟨T.map E.toEmbedding,by simpa,fun x => ?_⟩
      rw [← E.sum_comp (fun i => w i * ((A *ᵥ x) i)^2),sum_map]
      exact he x
    have hs' : mass (w ∘ E) ≤ s := (E.sum_comp w).trans_le hm
    apply hn
    refine ⟨_,?_,hs'⟩
    exact Set.mem_iUnion₂.mpr ⟨Fintype.card T,mem_range.mpr (by omega),
      (normalizeFrame B,w ∘ E),⟨normalized hbf,
        normalize_bad _ hbf _ (fun i => (hw _).le) (hs'.trans hu) hW⟩,rfl⟩
  obtain ⟨S,hS,he⟩ := On.extend (A := U) (s := T) (w := u) hW
  exact ⟨S,hS,fun x => (heq x).symm.le.trans (he x)⟩


lemma increase {A : Frame (Fin m) r} (hr : 0 < r) (ho : ortho A)
    {w : Fin m → ℝ} (hf : Feasible A w) {s : ℝ} (hs : mass w < s) :
    ∃ u, (∀ i, 0 < u i) ∧ mass u = s ∧ ¬Weighted A u := by
  have ha := ortho_full ho
  have hm : r ≤ Fintype.card (Fin m) := by
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective
      (f := A.mulVecLin) ha
  have hm' : 0 < (m:ℝ) := by rw [Fintype.card_fin] at hm; exact_mod_cast hr.trans_le hm
  let u := fun i => w i + (s-mass w)/(m:ℝ)
  have hu (i) : w i < u i := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hs) hm')
  refine ⟨u,fun i => (hf.1 i).trans_lt (hu i),?_,?_⟩
  · simp only [u,mass,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_div_cancel₀ _ hm'.ne']
    ring
  rintro ⟨t,ht,he⟩
  apply forbidden hf hm univ t ht u _ he
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i, (A *ᵥ x) i ≠ 0 := by
    by_contra! hn
    exact hx (ha (by rw [mulVec_zero]; exact funext hn))
  exact sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_right (hu a).le (sq_nonneg _))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_right (hu i) (sq_pos_of_ne_zero hi)⟩


lemma level_lower (hr : 0 < r) {a : ℝ} (ha : a ∈ levels r) :
    (ceilingSq r)⁻¹ ≤ a := by
  have hpos := zero_lt_one.trans_le (ceiling_ge_one hr)
  obtain ⟨m,_,⟨A,w⟩,⟨ho,hf⟩,rfl⟩ := Set.mem_iUnion₂.mp ha
  by_contra! hn
  obtain ⟨u,hu,hs,hb⟩ := increase hr ho hf hn
  exact hb (mass_of_le hr (inv_pos.mpr hpos).le (mul_inv_cancel₀ hpos.ne').le
    _ _ (fun i => (hu i).le) hs.le)

theorem least_of_failure (hr : 0 < r) (hg : 1 < ceilingSq r) :
    IsLeast (levels r) ((ceilingSq r)⁻¹) := by
  have hp := zero_lt_one.trans hg
  have hlt := inv_lt_one_of_one_lt₀ hg
  have hs := (compact_levels r).isClosed
  refine ⟨?_,fun _ ha => level_lower hr ha⟩
  rw [← hs.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s,hlo,hhi⟩ := exists_between (lt_min hlt (lt_add_of_pos_right _ hε))
  obtain ⟨a,ha,he⟩ := small_level hr s ((inv_pos.mpr hp).trans hlo)
    (hhi.trans_le (min_le_left _ _)).le (by
      rw [← inv_mul_lt_iff₀ hp, mul_one]; exact hlo)
  refine ⟨a,ha,?_⟩
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (level_lower hr ha))]
  linarith [hhi.trans_le (min_le_right _ _)]


lemma one_mem (hr : 0 < r) : (1:ℝ) ∈ levels r := by
  let i : Fin r := ⟨0,hr⟩
  let w : Fin r → ℝ := fun j => if i = j then 1 else 0
  let A : Frame (Fin r) r := 1
  have he : mass w = 1 := by simp [mass,w]
  have hl : r ≤ count r := by
    unfold count
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    omega
  refine Set.mem_iUnion₂.mpr ⟨r,mem_range.mpr (by omega),(A,w),?_,he⟩
  change ortho A ∧ Feasible A w
  refine ⟨by simp [A,ortho],(fun j => by unfold w; split <;> norm_num),he.le,fun S => ?_⟩
  refine ⟨w,fun h => ?_,?_⟩
  · simp [h,mass] at he
  unfold sample cost
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S.val) (fun _ _ _ => sq_nonneg _))
  simp [A,w,apply_ite (fun a : ℝ => a^2)]

theorem attainment (hr : 0 < r) : IsLeast (levels r) ((ceilingSq r)⁻¹) := by
  rcases (ceiling_ge_one hr).eq_or_lt with h|h
  · refine ⟨?_,fun _ ha => level_lower hr ha⟩
    rw [← h,inv_one]
    exact one_mem hr
  exact least_of_failure hr h


theorem strict_three : ceilingSq 3 < 8 / 7 := by
  rcases (ceiling_ge_one (show 0 < 3 by decide)).eq_or_lt with h|h
  · rw [← h]; norm_num
  have hs := (attainment (r := 3) (by decide)).1
  obtain ⟨m,hm,⟨B,w⟩,⟨ho,hf⟩,he⟩ := Set.mem_iUnion₂.mp hs
  let A : Frame (Fin m) 3 := Matrix.of B
  change mass w = (ceilingSq 3)⁻¹ at he
  have hl := he.trans_lt (inv_lt_one_of_one_lt₀ h)
  obtain ⟨v,hv,ht,hn⟩ := increase (by decide) ho hf hl
  have hs := size_lower A v (fun i => (hv i).le) ht.le hn
  rw [Fintype.card_fin] at hs
  have hm6 : m = 6 := by
    have h6 : m < 7 := mem_range.mp hm
    omega
  have hmin : below 3 m := by
    intro l hl hb
    obtain ⟨j,hj,_,r,k,ι,inst,_,he,hs,_⟩ := reduce_size hb
    omega
  have hc : Fintype.card (Fin m) = m := Fintype.card_fin _
  have hb : window 3 m 3 := Or.inl le_rfl
  obtain ⟨u,hp,hu,ht',hu'⟩ := interior_bad A hmin hc hb v (fun i => (hv i).le) ht.le hn
  have hg := minimal_rigid A hmin hc hb u (fun i => (hp i).le) ht'.le hu'
  have ha : Critical A u :=
    ⟨ortho_full ho,spherical_of_rigid hg,rigid_independent hg,hu'⟩
  have hw := positive hmin hc le_rfl (by omega) hp hu ht' ha hf hl
  have hl' := mass_lower le_rfl ha.1 hw hf
  rw [he] at hl'
  have hpos := zero_lt_one.trans h
  norm_num at hl'
  field_simp at hl'
  linarith

#print axioms attainment
#print axioms strict_three
end RA18.Contact

