module

public import TR31.Propagation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The upper bound for three trivectors in seven dimensions

Each pair of frames spans at most six dimensions. Choose a covector killing
that pair. The three resulting covectors are independent if all the frames
together span the ambient space. Their alternating product kills every
one-column change in each frame.
-/

@[expose] public section
noncomputable section

namespace TR31
open Module MvPolynomial exteriorPower

variable {p N s : ℕ} {K : Type} [Field K]

/-- Any choice of N distinct parameter columns gives a generic basis. -/
theorem genericParam_basis_independent (e : Fin N ↪ (Fin s × Fin p)) :
    LinearIndependent (GenericField p N s)
      (fun i => frame (genericParam p N s) (e i).1 (e i).2) := by
  let A : Matrix (Fin N) (Fin N) (MvPolynomial (Param p N s) ℂ) :=
    Matrix.of fun a b => X ((e b).1,a,(e b).2)
  let a : Param p N s → ℂ := fun t => if e t.2.1 = (t.1,t.2.2) then 1 else 0
  have ha : (eval a).mapMatrix A = 1 := by
    ext i k
    simp [RingHom.mapMatrix_apply, A, a, Matrix.one_apply, e.injective.eq_iff]
  have hd : A.det ≠ 0 := by
    intro h
    have hh := (eval a).map_det A
    rw [ha, Matrix.det_one, h, map_zero] at hh
    exact zero_ne_one hh
  let f := algebraMap (MvPolynomial (Param p N s) ℂ) (GenericField p N s)
  have hf : (f.mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det, ne_eq, map_eq_zero_iff f (IsFractionRing.injective _ _)]
    exact hd
  exact Matrix.linearIndependent_cols_of_det_ne_zero hf

theorem genericParam_span (h : N ≤ s * p) :
    Submodule.span (GenericField p N s) (Set.range fun t : Fin s × Fin p =>
      frame (genericParam p N s) t.1 t.2) = ⊤ := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin N) (β := Fin s × Fin p)
    (by simpa using h)
  apply top_unique
  rw [← (genericParam_basis_independent e).span_eq_top_of_card_eq_finrank' (by simp)]
  exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨e i,rfl⟩)

private theorem pair_covector (x : Param 3 7 3 → K)
    (hspan : Submodule.span K (Set.range fun t : Fin 3 × Fin 3 => frame x t.1 t.2) = ⊤)
    (i : Fin 3) :
    ∃ (ρ : Module.Dual K (Fin 7 → K)) (b : Fin 3), ρ (frame x i b) ≠ 0 ∧
      ∀ j, j ≠ i → ∀ a, ρ (frame x j a) = 0 := by
  let w := fun t : Fin 2 × Fin 3 => frame x (i.succAbove t.1) t.2
  have hlt : Submodule.span K (Set.range w) < ⊤ := by
    apply Submodule.lt_top_of_finrank_lt_finrank
    exact (finrank_range_le_card w).trans_lt (by simp)
  obtain ⟨ρ,hρ,hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have hk : ∀ j, j ≠ i → ∀ a, ρ (frame x j a) = 0 := by
    intro j hji a
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hji
    exact hker (Submodule.subset_span ⟨(u,a),rfl⟩)
  have hne : ∃ b, ρ (frame x i b) ≠ 0 := by
    by_contra! hh
    apply hρ
    rw [← LinearMap.ker_eq_top]
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,a⟩,rfl⟩
    by_cases hji : j = i
    · subst j
      exact hh a
    · exact hk j hji a
  obtain ⟨b,hb⟩ := hne
  exact ⟨ρ,b,hb,hk⟩

/-- The all-column spanning condition suffices for a nonzero annihilator. -/
theorem tangentMatrix_373_le (x : Param 3 7 3 → K)
    (hspan : Submodule.span K (Set.range fun t : Fin 3 × Fin 3 => frame x t.1 t.2) = ⊤) :
    (tangentMatrix x).rank ≤ 34 := by
  choose ρ b hdiag hoff using pair_covector x hspan
  let L := alternatingMapToDual K (Fin 7 → K) 3 ρ
  have hL : L ≠ 0 := by
    let d : Fin 3 → K := fun j => ρ j (frame x j (b j))
    let v := fun j => frame x j (b j)
    have hm : Matrix.of (fun i j => ρ j (v i)) = Matrix.diagonal d := by
      ext i j
      by_cases h : i = j
      · subst j
        simp [d, v]
      · simp [h, v, hoff j i h]
    have hh : L (ιMulti K 3 v) ≠ 0 := by
      unfold L
      rw [alternatingMapToDual_apply_ιMulti, hm, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hdiag i
    exact fun he => hh (by rw [he, LinearMap.zero_apply])
  have hk : (⨆ j, wedgeTangent K (frame x j)) ≤ LinearMap.ker L := by
    refine iSup_le fun j => Submodule.span_le.mpr ?_
    rintro _ ⟨⟨l,y⟩,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    unfold L
    rw [alternatingMapToDual_apply_ιMulti, Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro π _
    have hex : ∀ a b : Fin 3, ∃ i : Fin 3, i ≠ a ∧ i ≠ b := by decide
    obtain ⟨i,hij,hil⟩ := hex j (π.symm l)
    have hne : π i ≠ l := fun he => hil (π.eq_symm_apply.mpr he)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [Matrix.of_apply, Function.update_of_ne hne]
      exact hoff i j hij.symm (π i)), smul_zero]
  rw [tangentMatrix_rank]
  have hdim := (Submodule.finrank_mono hk).trans_lt
    (Submodule.finrank_lt (mt LinearMap.ker_eq_top.mp hL))
  rw [exteriorPower.finrank_eq, finrank_pi, Fintype.card_fin] at hdim
  exact Nat.le_of_lt_succ hdim

theorem secRank_373_le : secRank 3 7 3 ≤ 34 := by
  rw [secRank, genericJacobian_pluckerSum]
  exact tangentMatrix_373_le _ (genericParam_span (by decide))

end TR31

