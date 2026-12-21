module
public import SP03.Tangent
public import SP03.Independent
public import SP03.RationalPaths

/-! A common linear projection preserving injectivity for a finite
family of differentials. -/
@[expose] public section
noncomputable section
namespace SP03
open Filter Module
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]

theorem injective_pencil (A B : V →ₗ[ℂ] W) (h : Function.Injective B) :
    ∀ᶠ t in (cofinite : Filter ℂ), Function.Injective (A + t • B : V →ₗ[ℂ] W) := by
  obtain ⟨C,hC⟩ := B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  let L := C.comp A
  have good : ∀ᶠ t in (cofinite : Filter ℂ), ¬ End.HasEigenvalue (-L) t := by
    simpa [Filter.eventually_cofinite] using End.finite_hasEigenvalue (-L)
  filter_upwards [good] with t ht
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra ne
  have y := congrArg C hx
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,map_zero,
    ← LinearMap.comp_apply,hC,LinearMap.id_apply] at y
  apply ht
  apply End.hasEigenvalue_of_hasEigenvector (x:=x)
  rw [End.hasEigenvector_iff,End.mem_eigenspace_iff]
  exact ⟨show -L x = _ by rw [show L x = _ from eq_neg_of_add_eq_zero_left y,neg_neg],ne⟩

theorem injective_pencil' (A B : V →ₗ[ℂ] W) (h : Function.Injective A) :
    ∀ᶠ t in (cofinite : Filter ℂ), Function.Injective (A + t • B : V →ₗ[ℂ] W) := by
  have f := injective_pencil B A h
  have g : ∀ᶠ t in (cofinite : Filter ℂ), Function.Injective (B + t⁻¹ • A : V →ₗ[ℂ] W) :=
    Set.Finite.preimage inv_injective.injOn f
  filter_upwards [g,show ∀ᶠ t in (cofinite : Filter ℂ), t ≠ 0 by
    simp [Filter.eventually_cofinite]] with t ok ne
  intro x y e
  apply ok
  rw [show B + t⁻¹ • A = t⁻¹ • (A + t • B) by rw [smul_add,inv_smul_smul₀ ne,add_comm]]
  rw [LinearMap.smul_apply,LinearMap.smul_apply,e]

theorem common_projection {ι : Type} [Fintype ι] (A : ι → V →ₗ[ℂ] W)
    (inj : ∀ i, Function.Injective (A i)) :
    ∃ P : W →ₗ[ℂ] V, ∀ i, Function.Injective (P.comp (A i)) := by
  classical
  have aux (s : Finset ι) : ∃ P : W →ₗ[ℂ] V, ∀ i ∈ s, Function.Injective (P.comp (A i)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨P,hp⟩ := ih
      obtain ⟨Q,hq⟩ := (A j).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (inj j))
      have new := injective_pencil (P.comp (A j)) (Q.comp (A j))
        (by rw [hq]; exact Function.injective_id)
      have old : ∀ᶠ t in (cofinite : Filter ℂ), ∀ i : s,
          Function.Injective (P.comp (A i) + t • Q.comp (A i) : End ℂ V) :=
        eventually_all.mpr fun i => injective_pencil' _ _ (hp i i.property)
      obtain ⟨t,hn,ho⟩ := (new.and old).exists
      refine ⟨P + t • Q,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hn
      · exact ho ⟨i,hi⟩
  obtain ⟨P,h⟩ := aux Finset.univ
  exact ⟨P,fun i => h i (Finset.mem_univ _)⟩

end SP03
end
