module

public import FR11.GeneralThree

/-!
# Inertia of the exact difference cone over both fields

The support of each strict eigenvalue sign has cardinality at most one.
Both signs may be absent, so the statement includes zero.
-/

@[expose] public section
noncomputable section

open Matrix

namespace FR11

variable {𝕜 : Type*} [RCLike 𝕜] {d m : ℕ}

def OneEachSign (f : Fin d → ℝ) : Prop :=
  (Finset.univ.filter fun i => 0 < f i).card ≤ 1 ∧
  (Finset.univ.filter fun i => f i < 0).card ≤ 1

theorem oneEachSign_iff (f : Fin d → ℝ) :
    OneEachSign f ↔ ∀ i j, i ≠ j → f i * f j ≤ 0 := by
  simp only [OneEachSign, Finset.card_le_one, Finset.mem_filter, Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hp,hn⟩ i j h
    by_contra! he
    rcases mul_pos_iff.mp he with hh|hh
    · exact h (hp _ hh.1 _ hh.2)
    · exact h (hn _ hh.1 _ hh.2)
  · intro h
    constructor
    · exact fun i hi j hj => by_contra fun he => (h _ _ he).not_gt (mul_pos hi hj)
    · exact fun i hi j hj => by_contra fun he => (h _ _ he).not_gt (mul_pos_of_neg_of_neg hi hj)

theorem differenceCone_unitary {H : Matrix (Fin d) (Fin d) 𝕜}
    (h : H ∈ differenceCone 𝕜 d) (U : unitaryGroup (Fin d) 𝕜) :
    Unitary.conjStarAlgAut 𝕜 _ U H ∈ differenceCone 𝕜 d := by
  obtain ⟨x,y,rfl⟩ := h
  refine ⟨U *ᵥ x,U *ᵥ y,?_⟩
  simp only [Unitary.conjStarAlgAut_apply,mul_sub,sub_mul,lift,mul_vecMulVec,
    vecMulVec_mul,star_eq_conjTranspose,star_mulVec]

theorem differenceCone_minor (x y : Fin d → 𝕜) (i j : Fin d) :
    let H := lift x - lift y
    H i i * H j j - H i j * H j i = -((‖x i * y j - x j * y i‖ : 𝕜)^2) := by
  rw [← RCLike.mul_conj]
  simp only [Matrix.sub_apply,lift_apply,RCLike.star_def,map_sub,map_mul]
  ring

theorem diagonal_differenceCone_iff (f : Fin d → ℝ) :
    diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ f) ∈ differenceCone 𝕜 d ↔ OneEachSign f := by
  constructor
  · rintro ⟨x,y,he⟩
    rw [oneEachSign_iff]
    intro i j hn
    have h := differenceCone_minor x y i j
    dsimp only at h
    rw [← he,diagonal_apply_eq,diagonal_apply_eq,diagonal_apply_ne _ hn,zero_mul,sub_zero,
      Function.comp_apply,Function.comp_apply,← RCLike.ofReal_mul,← RCLike.ofReal_pow,
      ← RCLike.ofReal_neg,RCLike.ofReal_inj] at h
    rw [h]
    exact neg_nonpos.mpr (sq_nonneg _)
  · intro h
    let u (i : Fin d) : 𝕜 := Real.sqrt (max (f i) 0)
    let v (i : Fin d) : 𝕜 := Real.sqrt (max (-f i) 0)
    refine ⟨u,v,?_⟩
    ext i j
    by_cases he : i = j
    · subst j
      simp only [diagonal_apply_eq,Function.comp_apply,Matrix.sub_apply,lift_apply,
        u,v,RCLike.star_def,RCLike.conj_ofReal,← RCLike.ofReal_mul,
        Real.mul_self_sqrt (le_max_right _ _),← RCLike.ofReal_sub,RCLike.ofReal_inj]
      rcases le_total 0 (f i) with hi|hi
      · rw [max_eq_left hi,max_eq_right (neg_nonpos.mpr hi),sub_zero]
      · rw [max_eq_right hi,max_eq_left (neg_nonneg.mpr hi),zero_sub,neg_neg]
    · have hprod := (oneEachSign_iff f).mp h i j he
      rw [diagonal_apply_ne _ he,Matrix.sub_apply,lift_apply,lift_apply]
      rcases mul_nonpos_iff.mp hprod with ⟨hi,hj⟩|⟨hi,hj⟩
      · simp [u,v,max_eq_right hj,max_eq_right (neg_nonpos.mpr hi)]
      · simp [u,v,max_eq_right hi,max_eq_right (neg_nonpos.mpr hj)]

theorem differenceCone_iff_inertia {H : Matrix (Fin d) (Fin d) 𝕜}
    (h : H.IsHermitian) : H ∈ differenceCone 𝕜 d ↔ OneEachSign h.eigenvalues := by
  rw [← diagonal_differenceCone_iff (𝕜 := 𝕜)]
  constructor
  · intro he
    rw [← h.conjStarAlgAut_star_eigenvectorUnitary]
    exact differenceCone_unitary he _
  · intro he
    rw [h.spectral_theorem]
    exact differenceCone_unitary he _

theorem retrieves_iff_inertia (A : Family 𝕜 d m) :
    Retrieves A ↔ ∀ H : Matrix (Fin d) (Fin d) 𝕜, ∀ h : H.IsHermitian,
      linearMeasurement A H = 0 → OneEachSign h.eigenvalues → H = 0 := by
  rw [retrieves_iff_kernel]
  constructor
  · intro he H h hm hs
    have hh : H ∈ (LinearMap.ker (linearMeasurement A) : Set _) ∩ differenceCone 𝕜 d :=
      ⟨hm,(differenceCone_iff_inertia h).mpr hs⟩
    rwa [he,Set.mem_singleton_iff] at hh
  · intro he
    ext H
    constructor
    · rintro ⟨hm,h⟩
      have hh := differenceCone_hermitian h
      exact he H hh hm ((differenceCone_iff_inertia hh).mp h)
    · rintro (rfl : H = 0)
      exact ⟨Submodule.zero_mem _,0,0,(sub_self _).symm⟩

end FR11
