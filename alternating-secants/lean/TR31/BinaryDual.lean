module
public import TR31.BinaryShape
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-! Transport a lower bound on a list of exterior-power orbit spaces
through the perfect pairing between complementary exterior degrees. -/

@[expose] public section
noncomputable section
namespace TR31.Binary
open Module exteriorPower Orbit
open Transfer (V)
variable {p q n : ℕ}

def std (n : ℕ) : Basis (Fin n) ℂ (V n) := Pi.basisFun ℂ (Fin n)

def dot (n : ℕ) : V n ≃ₗ[ℂ] Module.Dual ℂ (V n) :=
  (std n).equiv (std n).dualBasis (Equiv.refl _)

def contra (g : Auto n) : Auto n :=
  ((std n).equiv ((std n).map g).dualBasis (Equiv.refl _)).trans (dot n).symm

def toDual (p n : ℕ) : (⋀[ℂ]^p (V n)) →ₗ[ℂ] Module.Dual ℂ (⋀[ℂ]^p (V n)) :=
  (pairingDual ℂ (V n) p).comp (exteriorPower.map p (dot n).toLinearMap)

theorem change_basis (g : Auto n) (I : Rows p n) :
    exteriorPower.map p g.toLinearMap (wedgeBasis p n I) =
      ((std n).map g).exteriorPower p I := by
  unfold wedgeBasis
  rw [basis_apply,basis_apply,ιMulti_family,map_apply_ιMulti,ιMulti_family]
  rfl

theorem dual_change_basis (g : Auto n) (I : Rows p n) :
    toDual p n (exteriorPower.map p (contra g).toLinearMap (wedgeBasis p n I)) =
      (((std n).map g).exteriorPower p).dualBasis I := by
  rw [toDual,LinearMap.comp_apply,change_basis,
    ← pairingDual_apply_dualBasis_exteriorPower,basis_apply,basis_apply,
    ιMulti_family,map_apply_ιMulti,ιMulti_family]
  congr 2
  funext i
  simp [contra,Basis.equiv_apply]

theorem complement_support (n x : ℕ) :
    support n ((2^n-1) ^^^ x) = (support n x)ᶜ := by
  ext i
  simp [support,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]

def volume (n : ℕ) : (⋀[ℂ]^(finrank ℂ (V n)) (V n)) ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofFinrankEq _ _ (by simp)

def cross (hn : n = p+q) :
    (⋀[ℂ]^q (V n)) →ₗ[ℂ] Module.Dual ℂ (⋀[ℂ]^p (V n)) :=
  wedgePairing (volume n) (by simp [V,hn,add_comm] : q+p = finrank ℂ (V n))

theorem cross_inj (hn : n = p+q) : Function.Injective (cross hn) := by
  unfold cross
  exact (LinearMap.IsPerfPair.bijective_left _).injective

theorem cross_mono (hn : n = p+q) {b : List ℕ} (hb : Valid p n b) (g : Auto n) :
    (move g (masks q n (complement n b))).map (cross hn) ≤
      (move (contra g) (masks p n b)).map (toDual p n) := by
  rw [move,move,← Submodule.map_comp,← Submodule.map_comp]
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,I,hI,rfl⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  let J : Rows p n := ⟨support n x,(hb x hx).2⟩
  have hJ : J.val = support n x := rfl
  have hd : Disjoint I.val J.val := by
    rw [hI,hJ,complement_support]
    exact disjoint_compl_left
  let B := (std n).map g
  let D := B.exteriorPower p
  let w := cross hn (B.exteriorPower q I)
  have he : w = w (D J) • D.dualBasis J := by
    apply D.ext
    intro K
    rw [LinearMap.smul_apply,Basis.dualBasis_apply_self,smul_eq_mul]
    by_cases h : K = J
    · subst K; simp
    rw [ite_eq_right h,mul_zero]
    have hq : q+p = Fintype.card (Fin n) := by simp [hn,add_comm]
    have hn' : ¬ Disjoint I.val K.val := by
      rw [Set.powersetCard.disjoint_iff_eq_compl hq] at hd ⊢
      exact fun hk => h ((Set.powersetCard.compl hq).injective (hk.symm.trans hd))
    unfold w cross wedgePairing D
    rw [LinearMap.compr₂_apply,wedge_apply_of_not_disjoint B hn',map_zero]
  apply Submodule.mem_comap.mpr
  rw [LinearMap.comp_apply,change_basis]
  refine ⟨w (D J) • wedgeBasis p n J,Submodule.smul_mem _ _ (mem_masks hx hJ),?_⟩
  rw [map_smul,LinearMap.comp_apply,dual_change_basis]
  exact he.symm

theorem dual_good {α : Type} {r : ℕ} (hn : n = p+q) (G : α → List ℕ)
    (hg : ∀ i, Valid p n (G i)) (h : Good (fun i => masks q n (complement n (G i))) r) :
    Good (fun i => masks p n (G i)) r := by
  obtain ⟨g,hg'⟩ := h
  refine ⟨contra ∘ g,?_⟩
  let S := Span (fun i => masks q n (complement n (G i))) g
  have hl : S.map (cross hn) ≤
      (Span (fun i => masks p n (G i)) (contra ∘ g)).map (toDual p n) := by
    unfold S Span
    rw [Submodule.map_iSup,Submodule.map_iSup]
    exact iSup_mono (fun i => cross_mono hn (hg i) (g i))
  exact hg'.trans (((Submodule.equivMapOfInjective _ (cross_inj hn) S).finrank_eq.le).trans
    ((Submodule.finrank_mono hl).trans (Submodule.finrank_map_le _ _)))

#print axioms dual_good
end TR31.Binary
