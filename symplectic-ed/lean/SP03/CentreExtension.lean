module
public import SP03.CentrePrimitive

/-! Arithmetic reconstruction over finite extensions. One central
matrix over an extension bounds the count. If its entries generate
the extension, the bound is sharp. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Module IntermediateField
variable {m r : ℕ} {L : Type} [Field L] [Algebra (DataField m) L]

def overData (m : ℕ) (L : Type) [Field L] [Algebra (DataField m) L] :=
  (algebraMap (DataField m) L).mapMatrix (genericMatrix m)

def FieldCentre (m r : ℕ) {L : Type} [Field L] [Algebra (DataField m) L] (X : Mat m L) :=
  sideField (overData m L) X ∧ sideField (overData m L)ᵀ Xᵀ ∧ X.rank=r

theorem over_map {K : Type} [Field K] [Algebra (DataField m) K]
    (f : L →ₐ[DataField m] K) : f.toRingHom.mapMatrix (overData m L) = overData m K :=
  Matrix.ext fun _ _ => f.commutes _

theorem intoC [Algebra (DataField m) ℂ] (f : L →ₐ[DataField m] ℂ) {X : Mat m L} :
    FieldCentre m r X ↔ central (overData m ℂ) (f.toRingHom.mapMatrix X) ∧
      (f.toRingHom.mapMatrix X).rank=r := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (DataField m) L).injective
  have l := side_change f.toRingHom (overData m L) X
  have k := side_change f.toRingHom (overData m L)ᵀ Xᵀ
  have t (B : Mat m L) : f.toRingHom.mapMatrix Bᵀ=(f.toRingHom.mapMatrix B)ᵀ := rfl
  rw [over_map] at l
  rw [t,t,over_map] at k
  rw [FieldCentre,central,l,k,and_assoc,RingHom.mapMatrix_apply,rank_map]

theorem field_degree {X : Mat m L} [FiniteDimensional (DataField m) L]
    (c : FieldCentre m r X) :
    (minpoly (DataField m) (value (overData m L) X)).natDegree=centreCount m r := by
  obtain ⟨U,a,_⟩ := witnesses m
  obtain ⟨φ,g⟩ := embed_data a
  let := φ.toAlgebra
  let f : L →ₐ[DataField m] ℂ := IsAlgClosed.lift
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (DataField m) L).injective
  have s := (intoC f).mp c
  have k : overData m ℂ=U := Matrix.ext fun i j => g (i,j)
  rw [k] at s
  have v : f (value (overData m L) X)=value U (f.toRingHom.mapMatrix X) :=
    (value_change f.toRingHom _ _).trans (by rw [over_map,k])
  rw [← minpoly.algHom_eq f f.injective,v]
  exact (centre_minpoly a g s.1 s.2).2

theorem centre_dvd_extension {X : Mat m L} [FiniteDimensional (DataField m) L]
    (c : FieldCentre m r X) :
    centreCount m r ∣ finrank (DataField m) L := by
  let v := value (overData m L) X
  have e := finrank_mul_finrank (DataField m) (↥(IntermediateField.adjoin (DataField m) {v})) L
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite (DataField m) v),field_degree c] at e
  exact ⟨_,e.symm⟩

def entryField (m : ℕ) {L : Type} [Field L] [Algebra (DataField m) L] (X : Mat m L) :=
  IntermediateField.adjoin (DataField m) (Set.range (fun i : Entry m => X i.1 i.2))

theorem entry_degree {X : Mat m L} [Algebra (DataField m) ℂ]
    (a : AlgebraicIndependent ℚ (flat (overData m ℂ))) (f : L →ₐ[DataField m] ℂ)
    (c : FieldCentre m r X) [FiniteDimensional (DataField m) (entryField m X)] :
    finrank (DataField m) (entryField m X)=centreCount m r := by
  classical
  let S := entryField m X
  let Z : Mat m S := of fun i j => ⟨X i j,IntermediateField.subset_adjoin _ _ ⟨(i,j),rfl⟩⟩
  have cz : FieldCentre m r Z :=
    (intoC (f.comp S.val)).mpr ((intoC f).mp c)
  refine le_antisymm ?_ ((field_degree cz).symm.le.trans (minpoly.natDegree_le _))
  obtain ⟨b⟩ := centre_spec a r
  let w (g : S →ₐ[DataField m] ℂ) : Centre (overData m ℂ) r :=
    ⟨g.toRingHom.mapMatrix Z,(intoC g).mp cz⟩
  have inj : Function.Injective w := by
    intro g h e
    apply IntermediateField.adjoin_algHom_ext
    rintro _ ⟨i,rfl⟩
    exact congrArg (fun y => y.val i.1 i.2) e
  rw [← AlgHom.card (DataField m) (entryField m X) ℂ,← Fintype.card_fin (centreCount m r)]
  exact Fintype.card_le_of_injective (b ∘ w) (b.injective.comp inj)

end SP03.Series
end
