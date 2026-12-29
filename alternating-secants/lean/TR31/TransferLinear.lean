module
public import TR31.TransferData

/-!
# The two summands after adjoining one coordinate

Separate terms containing the new coordinate from those entirely in the old space.
The proof uses the projection killing the first coordinate and alternating minors
which test the complementary summand.
-/

@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module exteriorPower
variable {p n : ℕ}

theorem rad_le (x : Three p n) : finrank ℂ (radial x) ≤ 3 :=
  (finrank_range_le_card (R := ℂ) (fun i => ιMulti ℂ p (x i))).trans_eq (Fintype.card_fin _)

theorem cof_le (x : Three (p+1) n) : finrank ℂ (cofactors x) ≤ 3*(p+1) := by
  unfold cofactors
  exact (finrank_range_le_card _).trans_eq (by simp)

theorem Shared.tan_le {x : Three (p+1) n} {v} (h : Shared x v)
    (hi : ∀ i, LinearIndependent ℂ (x i)) :
    finrank ℂ (tangent x) + 1 ≤ 3*((p+1)*(n-(p+1))+1) := by
  let T := fun i => wedgeTangent ℂ (x i)
  have ht (i) : finrank ℂ (T i) = (p+1)*(n-(p+1))+1 := by
    simp [T,wedgeTangent_finrank (by omega : 0 < p+1) (hi i)]
  have hb : (⨆ i : Fin 2, T i.castSucc) ≤ T 0 ⊔ T 1 := by
    apply iSup_le; intro i
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  have hm : 1 ≤ finrank ℂ ↥((T 0 ⊔ T 1) ⊓ T 2) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro hz
    have hv : v ∈ (T 0 ⊔ T 1) ⊓ T 2 := ⟨hb h.2.1,h.1⟩
    rw [hz,Submodule.mem_bot] at hv
    exact h.2.2 (hv.symm ▸ (radial x).zero_mem)
  have hh : tangent x ≤ (T 0 ⊔ T 1) ⊔ T 2 := by
    apply iSup_le; intro i
    fin_cases i
    · exact le_sup_of_le_left le_sup_left
    · exact le_sup_of_le_left le_sup_right
    · exact le_sup_right
  have hf := Submodule.finrank_mono hh
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (T 0 ⊔ T 1) (T 2)
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (T 0) (T 1)
  rw [ht,ht] at h₁
  rw [ht] at h₂
  omega

theorem base_good : Good base relation where
  le := by decide
  indep := base_li
  shared := shared_base
  rad := le_antisymm (rad_le base) Test.RAD.bound
  cof := le_antisymm (cof_le base) Test.COF.bound
  add := Test.ADD.bound
  tan := le_antisymm (shared_base.tan_le base_li) (Nat.succ_le_succ Test.TAN.bound)

def inc (n : ℕ) : V n →ₗ[ℂ] V (n+1) where
  toFun x := Fin.cons 0 x
  map_add' := by intro a b; funext j; cases j using Fin.cases <;> simp
  map_smul' := by intro a b; funext j; cases j using Fin.cases <;> simp

def tail (n : ℕ) : V (n+1) →ₗ[ℂ] V n := LinearMap.funLeft _ _ Fin.succ

def e (n : ℕ) : V (n+1) := Fin.cons 1 0

@[simp] theorem inc_zero (x : V n) : inc n x 0 = 0 := rfl
@[simp] theorem inc_succ (x : V n) (j : Fin n) : inc n x j.succ = x j := rfl
@[simp] theorem tail_inc (x : V n) : tail n (inc n x) = x := rfl
@[simp] theorem tail_e : tail n (e n) = 0 := rfl
@[simp] theorem e_zero : e n 0 = 1 := rfl
@[simp] theorem e_succ (i : Fin n) : e n i.succ = 0 := rfl

theorem inc_inj : Function.Injective (inc n) := Function.LeftInverse.injective (tail_inc (n := n))

def inside (p n : ℕ) := exteriorPower.map p (inc n)
def forget (p n : ℕ) := exteriorPower.map p (tail n)

def prepend (p n : ℕ) :
    V n →ₗ[ℂ] (⋀[ℂ]^p (V n)) →ₗ[ℂ] (⋀[ℂ]^(p+1) (V n)) :=
  (exteriorPower.alternatingMapLinearEquiv.toLinearMap).comp (ιMulti ℂ (p+1)).curryLeft

def front (p n : ℕ) := (prepend p (n+1) (e n)).comp (inside p n)

@[simp] theorem inside_apply (x : Fin p → V n) :
    inside p n (ιMulti ℂ p x) = ιMulti ℂ p (inc n ∘ x) := map_apply_ιMulti _ _

@[simp] theorem prepend_apply (u : V n) (x : Fin p → V n) :
    prepend p n u (ιMulti ℂ p x) = ιMulti ℂ (p+1) (Fin.cons u x) := by
  unfold prepend
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,alternatingMapLinearEquiv_apply_ιMulti]
  rfl

@[simp] theorem front_apply (x : Fin p → V n) :
    front p n (ιMulti ℂ p x) = ιMulti ℂ (p+1) (Fin.cons (e n) (inc n ∘ x)) := by
  simp [front]

theorem forget_inside : (forget p n).comp (inside p n) = LinearMap.id := by
  apply LinearMap.ext_on (ιMulti_span ℂ p (V n))
  rintro _ ⟨u,rfl⟩
  rw [LinearMap.comp_apply,inside_apply,forget,map_apply_ιMulti]
  rfl

theorem forget_front : (forget (p+1) n).comp (front p n) = 0 := by
  apply LinearMap.ext_on (ιMulti_span ℂ p (V n))
  rintro _ ⟨u,rfl⟩
  rw [LinearMap.comp_apply,front_apply,forget,map_apply_ιMulti,LinearMap.zero_apply]
  exact AlternatingMap.map_coord_zero _ 0 rfl

theorem inside_inj : Function.Injective (inside p n) := by
  apply Function.LeftInverse.injective (g := forget p n)
  intro a
  exact DFunLike.congr_fun forget_inside a

theorem front_inj : Function.Injective (front p n) := by
  intro a b h
  apply (wedgeCoordinates ℂ p n).injective
  funext I
  let B := Pi.basisFun ℂ (Fin n)
  let d : Fin (p+1) → Module.Dual ℂ (V (n+1)) :=
    Fin.cons (LinearMap.proj 0) (fun j =>
      (B.coord (Set.powersetCard.ofFinEmbEquiv.symm I j)).comp (tail n))
  have he : (alternatingMapToDual ℂ (V (n+1)) (p+1) d).comp (front p n) =
      ιMultiDual ℂ p B I := by
    apply LinearMap.ext_on (ιMulti_span ℂ p (V n))
    rintro _ ⟨u,rfl⟩
    rw [LinearMap.comp_apply,front_apply,alternatingMapToDual_apply_ιMulti,
      ιMultiDual_apply_ιMulti,Matrix.det_succ_column_zero,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)]
    · simp [d,Matrix.submatrix]
    · intro i _ hi
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
      simp [d]
  rw [wedgeCoordinates,Basis.equivFun_apply,Basis.equivFun_apply,basis_repr_apply,basis_repr_apply]
  change ιMultiDual ℂ p B I a = ιMultiDual ℂ p B I b
  rw [← he,LinearMap.comp_apply,LinearMap.comp_apply,h]

theorem sum_rank (A : Submodule ℂ (⋀[ℂ]^(p+1) (V n))) (B : Submodule ℂ (⋀[ℂ]^p (V n))) :
    finrank ℂ ↥(A.map (inside (p+1) n) ⊔ B.map (front p n)) = finrank ℂ A + finrank ℂ B := by
  have hd : Disjoint (A.map (inside (p+1) n)) (B.map (front p n)) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨a,_,rfl⟩ ⟨b,_,hab⟩
    have h := congrArg (forget (p+1) n) hab
    rw [← LinearMap.comp_apply,forget_front,← LinearMap.comp_apply,forget_inside,
      LinearMap.id_apply,LinearMap.zero_apply] at h
    rw [← h,map_zero]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (A.map (inside (p+1) n)) (B.map (front p n))
  rw [hd.eq_bot,← (Submodule.equivMapOfInjective _ inside_inj A).finrank_eq,
    ← (Submodule.equivMapOfInjective _ front_inj B).finrank_eq] at h
  simpa using h

#print axioms base_good
end TR31.Transfer
