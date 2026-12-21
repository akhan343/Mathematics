module
public import SP03.FlowPoleSeven

/-! Coefficient automorphisms fixing the base field realize the velocity
transformations. The base field can be arbitrary. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss AlgBridge Triple Triple.Census Triple.FourSplit
set_option maxHeartbeats 2000000

variable {K : Type} [Field K] [Algebra K ℂ] {σ α β : Type}

section
open Cardinal MvPolynomial

/-- Extend a matching of two transcendence bases while fixing every element of K. -/
theorem basis_equiv_over {u : α → ℂ} {w : β → ℂ}
    (a : IsTranscendenceBasis K u) (b : IsTranscendenceBasis K w) (e : α ≃ β) :
    ∃ f : ℂ ≃ₐ[K] ℂ, ∀ i, f (u i) = w (e i) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis u a
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis w b
  let g : MvPolynomial α K ≃ₐ[K] MvPolynomial β K :=
    AlgEquiv.ofAlgHom (rename e) (rename e.symm) (by ext; simp) (by ext; simp)
  let t := a.1.aevalEquiv.symm.trans (g.trans b.1.aevalEquiv)
  let r := t.toRingEquiv
  let f := IsAlgClosure.equivOfEquiv ℂ ℂ r
  have k (x : K) : f (algebraMap K ℂ x) = algebraMap K ℂ x := by
    rw [IsScalarTower.algebraMap_apply K (Algebra.adjoin K (Set.range u)) ℂ x]
    unfold f
    rw [IsAlgClosure.equivOfEquiv_algebraMap]
    have h : r (algebraMap K (Algebra.adjoin K (Set.range u)) x) =
        algebraMap K (Algebra.adjoin K (Set.range w)) x := t.commutes x
    rw [h,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  refine ⟨AlgEquiv.ofRingEquiv k,fun i => ?_⟩
  change IsAlgClosure.equivOfEquiv ℂ ℂ r (u i) = _
  have au : algebraMap (Algebra.adjoin K (Set.range u)) ℂ (a.1.aevalEquiv (X i)) = u i :=
    (a.1.algebraMap_aevalEquiv _).trans (aeval_X _ _)
  rw [← au,IsAlgClosure.equivOfEquiv_algebraMap]
  have eg : r (a.1.aevalEquiv (X i)) = b.1.aevalEquiv (X (e i)) := by
    change b.1.aevalEquiv
      (g (a.1.aevalEquiv.symm (a.1.aevalEquiv (X i)))) = _
    rw [AlgEquiv.symm_apply_apply]
    exact congrArg b.1.aevalEquiv (rename_X e i)
  rw [eg,b.1.algebraMap_aevalEquiv,aeval_X]

theorem conjugate_over [Finite σ] {u w : σ → ℂ}
    (a : AlgebraicIndependent K u) (b : AlgebraicIndependent K w) :
    ∃ f : ℂ ≃ₐ[K] ℂ, ∀ i, f (u i) = w i := by
  obtain ⟨s,t,c⟩ := exists_isTranscendenceBasis_superset (A:=ℂ)
    (s:=Set.range u) (R:=K) a.to_subtype_range
  obtain ⟨s',t',c'⟩ := exists_isTranscendenceBasis_superset (A:=ℂ)
    (s:=Set.range w) (R:=K) b.to_subtype_range
  let i (k) := (⟨u k,t ⟨k,rfl⟩⟩ : s)
  let j (k) := (⟨w k,t' ⟨k,rfl⟩⟩ : s')
  obtain ⟨e,g⟩ := Series.extend_finite i j (fun _ _ h => a.injective (congrArg Subtype.val h))
    (fun _ _ h => b.injective (congrArg Subtype.val h)) (Cardinal.eq.mp (c.cardinalMk_eq c')).some
  obtain ⟨f,k⟩ := basis_equiv_over c c' e
  exact ⟨f,fun l => (k (i l)).trans (congrArg Subtype.val (g l))⟩

theorem independent_sign {u w : σ → ℂ} (a : AlgebraicIndependent K u)
    (h : ∀ i, w i = u i ∨ w i = -u i) : AlgebraicIndependent K w := by
  classical
  let v : σ → MvPolynomial σ K := fun i => if w i = u i then X i else -X i
  let t : MvPolynomial σ K →ₐ[K] MvPolynomial σ K := aeval v
  have k : t.comp t = AlgHom.id K (MvPolynomial σ K) := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases p : w i = u i <;> simp [t,aeval_X,v,p]
  have g : (aeval u).comp t = aeval w := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases p : w i = u i
    · simp [t,v,p]
    simp [t,v,p,((h i).resolve_left p).symm]
  apply algebraicIndependent_iff.mpr
  intro p hp
  rw [← g,AlgHom.comp_apply] at hp
  have z := algebraicIndependent_iff.mp a _ hp
  have j := DFunLike.congr_fun k p
  rw [AlgHom.comp_apply,z,map_zero,AlgHom.id_apply] at j
  exact j.symm
end

variable {E : M}
theorem independent_diagonal_signs (a : AlgebraicIndependent K (flat E))
    (s : I → ℂ) (h : ∀ i, s i * s i = 1) :
    AlgebraicIndependent K (flat (diagonal s * E * diagonal s)) := by
  apply independent_sign a
  rintro ⟨i,j⟩
  simp only [flat,mul_diagonal,diagonal_mul]
  rcases mul_self_eq_one_iff.mp (h i) with p|p <;>
    rcases mul_self_eq_one_iff.mp (h j) with q|q <;> simp [p,q]

theorem velocity_independent (a : AlgebraicIndependent K (flat E)) (g : Mask) (o e : Bool) :
    AlgebraicIndependent K (flat (velocity g o e E)) := by
  have b : AlgebraicIndependent K (flat (AlgBridge.turn o E)) := by
    cases o
    · exact a
    · exact a.comp Prod.swap (Equiv.prodComm _ _).injective
  have c : AlgebraicIndependent K (flat (reflect e (AlgBridge.turn o E))) := by
    cases e
    · exact independent_diagonal_signs b (parity ℂ) (by intro i; cases i <;> simp [parity])
    · exact b
  exact independent_diagonal_signs c (pair g) (by intro i; cases i <;> exact mask_sq _ _)

theorem velocity_conj (a : AlgebraicIndependent K (flat E)) (g : Mask) (o e : Bool) :
    ∃ f : ℂ ≃ₐ[K] ℂ, f.toRingEquiv.mapMatrix E = velocity g o e E := by
  obtain ⟨f,k⟩ := conjugate_over a (velocity_independent a g o e)
  exact ⟨f,Matrix.ext fun i j => k (i,j)⟩

#print axioms velocity_conj
end SP03.Series.DiagPhase.FlowPole

