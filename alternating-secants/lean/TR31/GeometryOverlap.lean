module

public import TR31.GeometryVariation

/-!
# The overlap of a last tangent with a sum of earlier tangents

Any m of m+1 generic p-frames in dimension mp form a basis. Decompose each
vector of the final frame along the first m frames and compare the m block
variations in the final tangent. For the two small balanced-word formats
the differences belong to the earlier tangent span. Linear independence of
the differences follows by testing against alternating forms dual to the
final frame and vanishing on all but one block.
-/

@[expose] public section
noncomputable section
namespace TR31
open Module exteriorPower

variable {p m N s : ℕ} {K : Type} [Field K]

/-- Generic bases from full blocks of columns. -/
theorem generic_frame_basis (hN : N = m*p) {f : Fin m → Fin s} (hf : Function.Injective f) :
    ∃ b : Basis (Fin m × Fin p) (GenericField p N s) (Fin N → GenericField p N s),
      ∀ i j, b (i,j) = frame (genericParam p N s) (f i) j := by
  let e : Fin N ≃ Fin m × Fin p := Fintype.equivOfCardEq (by simp [hN])
  let g : (Fin m × Fin p) ↪ (Fin s × Fin p) :=
    ⟨Prod.map f id, fun _ _ h => Prod.ext (hf (congrArg Prod.fst h)) (congrArg (@Prod.snd (Fin s) (Fin p)) h)⟩
  let v := fun t : Fin m × Fin p => frame (genericParam p N s) (f t.1) t.2
  have hli : LinearIndependent (GenericField p N s) v :=
    (linearIndependent_equiv e).mp (genericParam_basis_independent (e.toEmbedding.trans g))
  exact ⟨Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp [hN])).ge,
    fun i j => Basis.mk_apply _ _ _⟩

theorem generic_tail_finrank (p N m : ℕ) :
    finrank (GenericField p N (m+1)) ↥(⨆ i : Fin m,
      wedgeTangent (GenericField p N (m+1)) (frame (genericParam p N (m+1)) i.succ)) =
      secRank p N m := by
  let x := genericParam p N (m+1)
  let y := x ∘ selectParam p N (@Fin.succ m)
  have h := secRank_selectParam p N (Fin.succ_injective m)
  rw [genericJacobian_pluckerSum] at h
  have he : (tangentMatrix x).submatrix id (selectParam p N (@Fin.succ m)) =
      tangentMatrix y := by
    rfl
  rw [he, tangentMatrix_rank] at h
  exact h

/-- Every k-dimensional overlap reduces the upper bound by k. -/
theorem secRank_le_of_overlap (hp : 0 < p) (hn : p ≤ N) {k : ℕ}
    (hk : k ≤ finrank (GenericField p N (m+1)) ↥(
      wedgeTangent (GenericField p N (m+1)) (frame (genericParam p N (m+1)) 0) ⊓
      ⨆ i : Fin m, wedgeTangent (GenericField p N (m+1))
        (frame (genericParam p N (m+1)) i.succ))) :
    secRank p N (m+1) + k ≤ p * (N-p) + 1 + secRank p N m := by
  let L := GenericField p N (m+1)
  let U := fun i => wedgeTangent L (frame (genericParam p N (m+1)) i)
  have hs : (⨆ i, U i) = U 0 ⊔ ⨆ i : Fin m, U i.succ := by
    apply le_antisymm
    · exact iSup_le (Fin.cases le_sup_left (fun i => le_sup_of_le_right (le_iSup (fun i : Fin m => U i.succ) i)))
    · exact sup_le (le_iSup _ _) (iSup_le fun i => le_iSup _ _)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (U 0) (⨆ i : Fin m, U i.succ)
  have h₀ : finrank L (U 0) = p * (N-p) + 1 := by
    unfold U L
    rw [wedgeTangent_finrank hp (genericParam_independent hn _), finrank_pi, Fintype.card_fin]
  have ht : finrank L ↥(⨆ i : Fin m, U i.succ) = secRank p N m :=
    generic_tail_finrank p N m
  rw [h₀, ht, ← hs] at hh
  have h : secRank p N (m+1) = finrank L ↥(⨆ i, U i) := by
    rw [secRank, genericJacobian_pluckerSum, tangentMatrix_rank]
  rw [h]
  exact (Nat.add_le_add_left hk _).trans_eq hh

/-- The zeroth frame decomposes into the other m blocks, with separating forms. -/
private theorem projected_frames [NeZero m] (hN : N = m*p) :
    let L := GenericField p N (m+1)
    let x := genericParam p N (m+1)
    ∃ (u : Fin m → Fin p → Fin N → L) (ρ : Fin m → Fin p → Module.Dual L (Fin N → L)),
      (∀ i j, u i j ∈ Submodule.span L (Set.range (frame x i.succ))) ∧
      (∀ j, ∑ i, u i j = frame x 0 j) ∧
      (∀ i j k, ρ i j (frame x 0 k) = if j = k then 1 else 0) ∧
      (∀ i t j k, ρ i j (u t k) = if i = t then (if j = k then 1 else 0) else 0) := by
  intro L x
  obtain ⟨b,hb⟩ := generic_frame_basis hN (Fin.succ_injective m)
  let u := fun i j => ∑ k : Fin p, b.repr (frame x 0 j) (i,k) • b (i,k)
  have hu (i : Fin m) (j : Fin p) :
      u i j ∈ Submodule.span L (Set.range (frame x i.succ)) := by
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, (hb i k).symm⟩)
  have hsum (j : Fin p) : ∑ i, u i j = frame x 0 j := by
    simpa only [u, Fintype.sum_prod_type] using b.sum_repr (frame x 0 j)
  have hdual (i : Fin m) :
      ∃ ρ : Fin p → Module.Dual L (Fin N → L),
        (∀ j k, ρ j (frame x 0 k) = if j = k then 1 else 0) ∧
        (∀ t, t ≠ i → ∀ j k, ρ j (u t k) = 0) := by
    obtain ⟨c,hc⟩ := generic_frame_basis hN
      (Fin.succAbove_right_injective (p := i.succ))
    refine ⟨fun j => c.coord (0,j), ?_, ?_⟩
    · intro j k
      have he : frame x 0 k = c (0,k) := by rw [hc, Fin.succ_succAbove_zero]
      rw [he, Basis.coord_apply, Basis.repr_self]
      simp [Finsupp.single_apply, eq_comm]
    · intro t hti j k
      have hh : t.succ ≠ i.succ := fun h => hti ((Fin.succ_injective m) h)
      obtain ⟨z,hz⟩ := Fin.exists_succAbove_eq hh
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [Fin.succ_succAbove_zero] at hz
        exact Fin.succ_ne_zero _ hz.symm
      have hker : Submodule.span L (Set.range (frame x t.succ)) ≤ LinearMap.ker (c.coord (0,j)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨a,rfl⟩
        have he : frame x t.succ a = c (z,a) := by rw [hc, hz]
        rw [SetLike.mem_coe, LinearMap.mem_ker, he, Basis.coord_apply, Basis.repr_self]
        simp [Ne.symm hz0]
      exact hker (hu t k)
  choose ρ hρ hk using hdual
  refine ⟨u,ρ,hu,hsum,hρ,?_⟩
  intro i t j k
  by_cases hit : i = t
  · subst t
    have he := hρ i j k
    rw [← hsum k, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun a _ hai => hk i a hai j k)] at he
    simpa using he
  · simp [hit, hk i t (Ne.symm hit)]


private theorem dual_variation (u : Fin m → Fin p → Fin N → K)
    (w : Fin p → Fin N → K) (ρ : Fin m → Fin p → Module.Dual K (Fin N → K))
    (hρ : ∀ i j k, ρ i j (w k) = if j = k then 1 else 0)
    (hu : ∀ i t j k, ρ i j (u t k) = if i = t then (if j = k then 1 else 0) else 0)
    (i t : Fin m) :
    alternatingMapToDual K (Fin N → K) p (ρ i) (variation K w (u t)) =
      if i = t then (p : K) else 0 := by
  unfold variation
  rw [map_sum]
  by_cases e : i = t
  · subst t
    have he (l : Fin p) : Matrix.of (fun a b => ρ i b (Function.update w l (u i l) a)) = 1 := by
      ext a b
      by_cases h : a = l <;> simp [h, hρ, hu, Matrix.one_apply, eq_comm]
    simp [he]
  · rw [ite_eq_right e]
    apply Finset.sum_eq_zero
    intro l _
    rw [alternatingMapToDual_apply_ιMulti]
    apply Matrix.det_eq_zero_of_row_eq_zero l
    intro j
    simp [hu, e]

/-- The independent block differences account for at least m−1 dimensions of overlap. -/
theorem secRank_balanced_overlap (p N r : ℕ) (hp : 0 < p) (hN : N = (r+1)*p)
    (hb : BalancedOrAlmost p (r+1)) :
    secRank p N (r+1+1) + r ≤ p * (N-p) + 1 + secRank p N (r+1) := by
  let L := GenericField p N (r+1+1)
  let x := genericParam p N (r+1+1)
  let w := frame x 0
  let v := fun i : Fin (r+1) => frame x i.succ
  have hn : p ≤ N := by rw [hN, Nat.succ_mul]; omega
  apply secRank_le_of_overlap hp hn
  obtain ⟨u,ρ,hu,hsum,hρ,hdual⟩ := projected_frames hN
  let d := fun i : Fin r => variation L w (u i.succ) - variation L w (u 0)
  have hli : LinearIndependent L d := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let f := alternatingMapToDual L (Fin N → L) p (ρ i.succ)
    have hf := congrArg f hc
    have hfi (j : Fin r) : f (d j) = if i = j then (p : L) else 0 := by
      unfold d f
      rw [map_sub, dual_variation u w ρ hρ hdual, dual_variation u w ρ hρ hdual]
      simp
    rw [map_sum, map_zero] at hf
    simp only [map_smul, hfi, smul_eq_mul] at hf
    have he : c i * (p : L) = 0 := by simpa using hf
    exact (mul_eq_zero.mp he).resolve_right (Nat.cast_ne_zero.mpr hp.ne')
  have hle : Submodule.span L (Set.range d) ≤ wedgeTangent L w ⊓ ⨆ i, wedgeTangent L (v i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Submodule.sub_mem _ (variation_mem _ _) (variation_mem _ _),?_⟩
    have he := block_difference_mem u v i.succ 0 hu hb
    rw [show (fun j => ∑ i, u i j) = w from funext hsum] at he
    exact he
  have hh := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_fin] at hh
  exact hh

theorem secRank_483_le : secRank 4 8 3 ≤ 50 := by
  have h := secRank_balanced_overlap 4 8 1 (by decide) rfl balancedOrAlmost42
  change secRank 4 8 3 + 1 ≤ 17 + secRank 4 8 2 at h
  have h' : secRank 4 8 2 ≤ 34 := secRank_le_expected 4 8 2 (by decide) (by decide)
  omega

theorem secRank_394_le : secRank 3 9 4 ≤ 74 := by
  have h := secRank_balanced_overlap 3 9 2 (by decide) rfl balancedOrAlmost33
  change secRank 3 9 4 + 2 ≤ 19 + secRank 3 9 3 at h
  have h' : secRank 3 9 3 ≤ 57 := secRank_le_expected 3 9 3 (by decide) (by decide)
  omega

end TR31

