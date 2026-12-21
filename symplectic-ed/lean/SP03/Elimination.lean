module
public import SP03.Degree

/-! Exact characteristic-zero elimination test for the entire generic
critical set. A nonzero polynomial in the data alone obstructs dominance. -/
@[expose] public section
noncomputable section
namespace SP03
open MvPolynomial
variable {σ τ : Type} {m n d : ℕ}

theorem dominates_iff (E : Set (MvPolynomial (σ ⊕ τ) ℂ)) :
    originPrime σ ∈ projection E ↔ Ideal.comap (baseIn σ τ) (Ideal.span E) = ⊥ := by
  constructor
  · rintro ⟨p,hp,e⟩
    have l : Ideal.span E ≤ p.asIdeal := Ideal.span_le.mpr hp
    have eq : Ideal.comap (baseIn σ τ) p.asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal e
    exact bot_unique (le_trans (Ideal.comap_mono (f:=baseIn σ τ) l) eq.le)
  · intro zero
    let S := (nonZeroDivisors (MvPolynomial σ ℂ)).map (baseIn σ τ)
    have dis : Disjoint (Ideal.span E : Set (MvPolynomial (σ ⊕ τ) ℂ)) (S : Set _) := by
      rw [Set.disjoint_left]
      rintro _ hp ⟨a,ha,rfl⟩
      have z : a ∈ Ideal.comap (baseIn σ τ) (Ideal.span E) := hp
      rw [zero,Ideal.mem_bot] at z
      exact mem_nonZeroDivisors_iff_ne_zero.mp ha z
    obtain ⟨P,hP,h,hs⟩ := Ideal.exists_le_prime_disjoint (Ideal.span E) S dis
    refine ⟨⟨P,hP⟩,Ideal.span_le.mp h,PrimeSpectrum.ext ?_⟩
    apply bot_unique
    intro a ha
    change a ∈ (⊥ : Ideal (MvPolynomial σ ℂ))
    rw [Ideal.mem_bot]
    by_contra ne
    exact Set.disjoint_left.mp hs ha
      (Submonoid.mem_map.mpr ⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr ne,rfl⟩)

/-- Eliminate the n matrices and all separation witnesses. -/
def thresholdIdeal (m n : ℕ) : Ideal (MvPolynomial (Entry m) ℂ) :=
  Ideal.comap (baseIn (Entry m) (Aux (Entry m) n))
    (Ideal.span (conditions (fullFamily m) n))

theorem many_iff_card {A B : Type} [Zero B] {f : A → B}
    (e : {x // f x = 0} ≃ Fin d) : Many f n ↔ n ≤ d := by
  constructor
  · rintro ⟨x,hx,h⟩
    let y : Fin n → {x // f x = 0} := fun i => ⟨x i,h i⟩
    have hy : Function.Injective y := fun _ _ k => hx (congrArg Subtype.val k)
    simpa using Fintype.card_le_of_injective (e ∘ y) (e.injective.comp hy)
  · intro h
    let y := (Fin.castLEEmb h).trans e.symm.toEmbedding
    exact ⟨fun i => (y i).val,Subtype.val_injective.comp y.injective,fun i => (y i).property⟩

theorem degree_threshold (m n : ℕ) : n ≤ edDegree m ↔ thresholdIdeal m n = ⊥ := by
  obtain ⟨u,⟨e⟩,h⟩ := ((generic_iff_open.mp (degree_spec m)).and
    (threshold (fullFamily m) n)).exists
  rw [run_full, many_iff_card e, dominates_iff] at h
  exact h

theorem elimination_count (m d : ℕ) :
    GenericCount m d ↔ thresholdIdeal m d = ⊥ ∧ thresholdIdeal m (d+1) ≠ ⊥ := by
  rw [generic_iff_degree,← degree_threshold,ne_eq,← degree_threshold]
  omega

theorem rank_four_test :
    GenericCount 4 31392 ↔ thresholdIdeal 4 31392 = ⊥ ∧ thresholdIdeal 4 31393 ≠ ⊥ :=
  elimination_count 4 31392
end SP03
end
