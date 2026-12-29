module

public import RA17.Six.Pencil

/-!
# Nineteen uniform measurements in dimension six

The resulting upper bound follows also from the general-position argument
of Yang and Wang. Here the full kernel is given by an integer pencil.
-/

@[expose] public section
noncomputable section

namespace RA17.Six
open Matrix Module Complex

lemma anti_zero_of_herm_zero {A B : CMat} {U V : CCols}
    (hA : A = U * Vᴴ) (hB : B = U * Vᵀ) (hz : A = 0) (i j : Fin 3) :
    (principal B i j).det = 0 := by
  obtain ⟨L,R,hL,hR⟩ := pair_factor hA hB i j
  have he : (L * Rᴴ).det = 0 := by rw [← hL,hz,det_fin_two]; simp [principal]
  rw [hR]
  simpa [det_mul, det_conjTranspose, det_transpose, mul_eq_zero] using he

lemma factor_params {u : Params} {x y z t : ℂ} {U V : CCols}
    (hA : herm u = U * Vᴴ) (hB : antilin x y z t = U * Vᵀ) :
    (∀ i : Fin 17, i.val < 8 → u i = 0) ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 := by
  have hh := herm_sym u
  obtain ⟨v,hv,h,h'⟩ := common_kernel (hA ▸ hh)
  rw [← hB] at h h'
  obtain ⟨hx,hy,hz⟩ := binary (along h h' hv)
  have ht (h0 : x = 0) (h1 : y = 0) (h2 : z = 0) : t = 0 := by
    rw [h0,h1,h2] at h
    exact scalar_zero h hv
  obtain ⟨bx,bx'⟩ := block_chart hx hy hz ht
  obtain ⟨byy,by'⟩ := block_chart hy hz hx (fun a b c => ht c a b)
  obtain ⟨bz,bz'⟩ := block_chart hz hx hy (fun a b c => ht b c a)
  have e1 := herm_zero_params u
    (chart_principal hA hB hh (by rw [principal12]; exact bx))
    (chart_principal hA hB hh (by rw [principal20]; exact byy))
    (chart_principal hA hB hh (by rw [principal01]; exact bz))
  have h0 : herm u = 0 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [herm,entry,e1 0 (by decide),e1 1 (by decide),e1 2 (by decide),e1 3 (by decide),
        e1 4 (by decide),e1 5 (by decide),e1 6 (by decide),e1 7 (by decide)]
  have az := anti_zero_of_herm_zero hA hB h0
  have ex := bx' (by rw [← principal12]; exact az 1 2)
  have ey := by' (by rw [← principal20]; exact az 2 0)
  have ez := bz' (by rw [← principal01]; exact az 0 1)
  exact ⟨e1,ex,ey,ez,ht ex ey ez⟩

theorem params_zero {u : Params} (h : (pencil u).rank ≤ 2) : u = 0 := by
  obtain ⟨U,V,hA,hB⟩ := factor (A := linearPart u) (B := antiPart u) h
  have hr : (linearPart u).rank ≤ 2 := by
    rw [hA]
    exact (rank_mul_le_left _ _).trans (by simpa using U.rank_le_card_width)
  have e8 : u 8 = 0 := shift_zero (herm_sym u) hr
  simp only [linearPart,e8, Complex.ofReal_zero, zero_mul,zero_smul,add_zero] at hA
  obtain ⟨e,h1,h2,h3,h4⟩ := factor_params hA hB
  simp [entry, Complex.ext_iff] at h1 h2 h3 h4
  funext i
  by_cases hi : i.val < 8
  · exact e i hi
  fin_cases i <;> simp at hi ⊢ <;> grind

/-- All nonzero parameter vectors yield real rank at least three. -/
theorem min_rank (u : Params) (hu : u ≠ 0) : 3 ≤ (pencil u).rank :=
  Nat.lt_of_not_ge fun h => hu (params_zero h)

theorem pencil_injective : Function.Injective pencil := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  apply params_zero
  rw [h,rank_zero]; decide

theorem dim_range : finrank ℝ pencil.range = 17 := by
  rw [LinearMap.finrank_range_of_inj pencil_injective, finrank_pi, Fintype.card_fin]

theorem highRank : HighRank 4 pencil.range := by
  rintro X ⟨u,rfl⟩ hn
  exact min_rank u (fun hu => hn (hu ▸ map_zero pencil))

theorem seventeen_le : 17 ≤ M 6 4 := dim_range ▸ dim_le_M highRank

theorem mu_six : mu 6 1 ≤ 19 := by
  rw [mu_eq_sq_sub_M (by decide : 2 * 1 < 6)]
  exact Nat.sub_le_sub_left seventeen_le 36

theorem exists_nineteen : Achievable 6 1 19 := achievable_iff.mpr mu_six

#print axioms params_zero
#print axioms min_rank
#print axioms pencil_injective
#print axioms dim_range
#print axioms highRank
#print axioms seventeen_le
#print axioms mu_six
#print axioms exists_nineteen
end RA17.Six
