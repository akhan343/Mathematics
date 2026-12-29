module
public import TR31.TransferShift

/-!
# A single rank transfer in a hyperplane cut

The projected span loses exactly one dimension. For nonzero displacement,
the kernel of projection acquires exactly one dimension above the expected
three families of cofactors. The entire triple then has independent tangents.
-/

@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module exteriorPower
variable {p n : ℕ}

theorem projection_rank {M N : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup N] [Module ℂ N] (S : Submodule ℂ M) (f : M →ₗ[ℂ] N) :
    finrank ℂ (S.map f) + finrank ℂ ↥(S ⊓ LinearMap.ker f) = finrank ℂ S := by
  let g := f.comp S.subtype
  have hr : LinearMap.range g = S.map f := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
  have hk : (LinearMap.ker g).map S.subtype = S ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · intro hx
      exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  rw [← hr,← hk,← (Submodule.equivMapOfInjective _ S.subtype_injective _).finrank_eq]
  exact LinearMap.finrank_range_add_finrank_ker g

theorem projection_exact {M N L : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
    [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    (S : Submodule ℂ M) (A : Submodule ℂ N) (B : Submodule ℂ L)
    (f : M →ₗ[ℂ] N) (g : L →ₗ[ℂ] M) (hg : Function.Injective g) (hfg : f.comp g = 0)
    (ha : A ≤ S.map f) (hb : B.map g ≤ S)
    (hd : finrank ℂ S ≤ finrank ℂ A + finrank ℂ B) :
    S.map f = A ∧ S ⊓ LinearMap.ker f = B.map g ∧
    finrank ℂ S = finrank ℂ A + finrank ℂ B := by
  have hbk : B.map g ≤ S ⊓ LinearMap.ker f := by
    refine le_inf hb ?_
    rintro _ ⟨y,_,rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hfg y)
  have h₁ := Submodule.finrank_mono ha
  have h₂ := Submodule.finrank_mono hbk
  have h₃ := projection_rank S f
  have h₄ := (Submodule.equivMapOfInjective g hg B).finrank_eq
  exact ⟨(Submodule.eq_of_le_of_finrank_eq ha (by omega)).symm,
    (Submodule.eq_of_le_of_finrank_eq hbk (by omega)).symm,by omega⟩

theorem tangent_upper (x : Three (p+1) n) (hp : p+1 ≤ n) :
    finrank ℂ (tangent x) ≤ 3*((p+1)*(n-(p+1))+1) := by
  let a : Param (p+1) n 3 → ℂ := fun (i,b,j) => x i j b
  have h := (tangentMatrix_rank_le a (by omega) hp).trans (min_le_right _ _)
  rw [tangentMatrix_rank] at h
  exact h

variable {x : Three (p+1) n} {v : ⋀[ℂ]^(p+1) (V n)}

theorem Good.split (h : Good x v) {t : ℂ} (ht : t ≠ 0) :
    (tangent (shift x t)).map (forget (p+2) (n+1)) = tangent (common x) ∧
    tangent (shift x t) ⊓ LinearMap.ker (forget (p+2) (n+1)) =
      (augmented (common x) (inside (p+1) n v)).map (front (p+1) (n+1)) ∧
    finrank ℂ (tangent (shift x t)) = 3*((p+2)*(n-p)+1) := by
  have hn := h.le
  have hd : finrank ℂ (tangent (common x)) +
      finrank ℂ (augmented (common x) (inside (p+1) n v)) = 3*((p+2)*(n-p)+1) := by
    rw [h.augmentation,show n-p=n+1-(p+2)+1 by omega,mul_add (p+2),mul_one]
    have : finrank ℂ (tangent (common x)) + 1 = 3*((p+2)*(n+1-(p+2))+1) := h.common_step.tan
    omega
  rw [← hd]
  refine projection_exact _ _ _ _ _ front_inj forget_front (projected x t)
    (h.shared.normal_augmented ht) ?_
  rw [hd]
  have hu := tangent_upper (shift x t) (by omega)
  rwa [show n+2-(p+2)=n-p by omega] at hu

/-- All the dimensions of the transfer, including its two tangent sections.
Here x has one fewer vector and one fewer ambient coordinate than the triple
before displacement. The fresh external coordinate is the direction of motion. -/
structure Ranks (x : Three (p+1) n) (v : ⋀[ℂ]^(p+1) (V n)) : Prop where
  trace : finrank ℂ (tangent (common x)) + 1 = 3*((p+2)*(n+1-(p+2))+1)
  cof : finrank ℂ (cofactors (common x)) = 3*(p+2)
  new : inside (p+1) n v ∉ cofactors (common x)
  augmented_cof : finrank ℂ (augmented (common x) (inside (p+1) n v)) = 3*(p+2)+1
  indep : ∀ t i, LinearIndependent ℂ (shift x t i)
  pair : ∀ t, motion v 0 ∈ ⨆ i : Fin 2, wedgeTangent ℂ (shift x t i.castSucc)
  last : ∀ t, motion v t ∈ wedgeTangent ℂ (shift x t 2)
  diff : ∀ t, motion v t - motion v 0 = t • front (p+1) (n+1) (inside (p+1) n v)
  image : ∀ t : ℂ, t ≠ 0 →
    (tangent (shift x t)).map (forget (p+2) (n+1)) = tangent (common x)
  kernel : ∀ t : ℂ, t ≠ 0 →
    tangent (shift x t) ⊓ LinearMap.ker (forget (p+2) (n+1)) =
      (augmented (common x) (inside (p+1) n v)).map (front (p+1) (n+1))
  total : ∀ t : ℂ, t ≠ 0 → finrank ℂ (tangent (shift x t)) = 3*((p+2)*(n-p)+1)

theorem Good.ranks (h : Good x v) : Ranks x v where
  trace := h.common_step.tan
  cof := h.common_step.cof
  new := h.outside
  augmented_cof := h.augmentation
  indep t i := by
    apply LinearIndependent.of_comp (tail (n+1))
    rw [shift_tail]
    exact h.common_step.indep i
  pair := h.shared.section_pair
  last := h.shared.section_third
  diff := difference v
  image _ ht := (h.split ht).1
  kernel _ ht := (h.split ht).2.1
  total _ ht := (h.split ht).2.2

/-- With p=k+2 and q=d+2, both the ambient dimension p+q and its
coordinate cut p+q−1 support the transfer. The same frames occur in the
smaller case by dropping one unused coordinate of the larger configuration. -/
theorem rank_one (k d : ℕ) (hk : 3 ≤ k) (hd : 4 ≤ d) :
    ∃ (x : Three (k+1) (k+1+d)) (v : ⋀[ℂ]^(k+1) (V (k+1+d))),
      Good x v ∧ Ranks x v ∧ Ranks (extra x) (inside (k+1) (k+1+d) v) := by
  obtain ⟨x,v,h⟩ := exists_good k d hk hd
  exact ⟨x,v,h,h.ranks,h.extra_step.ranks⟩

#print axioms Good.split
#print axioms Good.ranks
#print axioms rank_one

end TR31.Transfer
