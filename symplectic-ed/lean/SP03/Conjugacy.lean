module
public import SP03.Degeneration

/-! Automorphisms of the constants act transitively on independent
finite families. The automorphism need not be continuous. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Cardinal MvPolynomial
variable {σ α β : Type}

theorem extend_finite [Finite σ] (i : σ → α) (j : σ → β) (a : Function.Injective i)
    (b : Function.Injective j) (e : α ≃ β) : ∃ f : α ≃ β, ∀ k, f (i k) = j k := by
  classical
  let := Fintype.ofFinite σ
  suffices ∀ S : Finset σ, ∃ f : α ≃ β, ∀ k ∈ S, f (i k) = j k by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨e,by simp⟩
  | @insert l S h ih =>
    obtain ⟨g,p⟩ := ih
    refine ⟨g.trans (Equiv.swap (g (i l)) (j l)),fun k hk => ?_⟩
    rw [Equiv.trans_apply]
    rcases Finset.mem_insert.mp hk with rfl|u
    · simp
    have ne : k ≠ l := by rintro rfl; exact h u
    rw [Equiv.swap_apply_of_ne_of_ne (g.injective.ne (a.ne ne))
      (show g (i k) ≠ j l by rw [p k u]; exact b.ne ne),p k u]

theorem basis_equiv {u : α → ℂ} {w : β → ℂ}
    (a : IsTranscendenceBasis ℚ u) (b : IsTranscendenceBasis ℚ w) (e : α ≃ β) :
    ∃ f : ℂ ≃+* ℂ, ∀ i, f (u i) = w (e i) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis u a
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis w b
  let g : MvPolynomial α ℚ ≃ₐ[ℚ] MvPolynomial β ℚ :=
    AlgEquiv.ofAlgHom (rename e) (rename e.symm) (by ext; simp) (by ext; simp)
  let r := (a.1.aevalEquiv.symm.trans (g.trans b.1.aevalEquiv)).toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ r,fun i => ?_⟩
  have au : algebraMap (Algebra.adjoin ℚ (Set.range u)) ℂ (a.1.aevalEquiv (X i)) = u i :=
    (a.1.algebraMap_aevalEquiv _).trans (aeval_X _ _)
  rw [← au,IsAlgClosure.equivOfEquiv_algebraMap]
  have eg : r (a.1.aevalEquiv (X i)) = b.1.aevalEquiv (X (e i)) := by
    change b.1.aevalEquiv
      (g (a.1.aevalEquiv.symm (a.1.aevalEquiv (X i)))) = _
    rw [AlgEquiv.symm_apply_apply]
    exact congrArg b.1.aevalEquiv (rename_X e i)
  rw [eg,b.1.algebraMap_aevalEquiv,aeval_X]

theorem conjugate [Finite σ] {u w : σ → ℂ}
    (a : AlgebraicIndependent ℚ u) (b : AlgebraicIndependent ℚ w) :
    ∃ f : ℂ ≃+* ℂ, ∀ i, f (u i) = w i := by
  obtain ⟨s,t,c⟩ := exists_isTranscendenceBasis_superset (A:=ℂ)
    (s:=Set.range u) (R:=ℚ) a.to_subtype_range
  obtain ⟨s',t',c'⟩ := exists_isTranscendenceBasis_superset (A:=ℂ)
    (s:=Set.range w) (R:=ℚ) b.to_subtype_range
  have hi : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have card : #s = #s' :=
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ c mk_le_aleph0 hi).symm.trans
      (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ c' mk_le_aleph0 hi)
  let i (k) := (⟨u k,t ⟨k,rfl⟩⟩ : s)
  let j (k) := (⟨w k,t' ⟨k,rfl⟩⟩ : s')
  obtain ⟨e,g⟩ := extend_finite i j (fun _ _ h => a.injective (congrArg Subtype.val h))
    (fun _ _ h => b.injective (congrArg Subtype.val h)) (Cardinal.eq.mp card).some
  obtain ⟨f,k⟩ := basis_equiv c c' e
  exact ⟨f,fun l => (k (i l)).trans (congrArg Subtype.val (g l))⟩

end SP03.Series
end
