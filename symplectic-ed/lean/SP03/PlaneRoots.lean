module
public import SP03.PlaneEscape
public import SP03.CentreDescent
public import SP03.CentrePrimitive

/-! Coordinate products over the data field. Coincidences of coordinate values retain their multiplicity. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

open Polynomial
variable {K : Type} [Field K] {r d : ℕ} {U : ComplexMat m}

theorem entry_product [CharZero K] [Algebra K ℂ]
    (a : AlgebraicIndependent ℚ (flat U)) (U₀ : Mat m K)
    (k : (algebraMap K ℂ).mapMatrix U₀=U)
    (e : Fin d ≃ Centre U r) (j l : Idx m) :
    ∃ p : Polynomial K, p.map (algebraMap K ℂ) =
      valueProduct (fun i => (e i).val j l) := by
  let L := ↥(algebraicClosure K ℂ)
  let f := algebraMap L ℂ
  have g : ∀ i, flat U i ∈ Set.range (algebraMap K ℂ) := by
    intro i
    exact ⟨U₀ i.1 i.2,congrArg (fun M => M i.1 i.2) k⟩
  let B : Mat m L := (algebraMap K L).mapMatrix U₀
  let Z (i : Fin d) : Mat m L := of fun j l =>
    ⟨(e i).val j l,mem_algebraicClosure_iff.mpr (central_algebraic a (e i).property.1 g j l)⟩
  have fb : f.mapMatrix B=U := by
    rw [← k]
    ext i j
    exact (IsScalarTower.algebraMap_apply K L ℂ (U₀ i j)).symm
  have fz (i : Fin d) : f.mapMatrix (Z i)=(e i).val := rfl
  let v := fun i => Z i j l
  have fv (i) : f (v i)=(e i).val j l := rfl
  have st (w : L ≃ₐ[K] L) (i : Fin d) : ∃ h, w.toRingEquiv.toRingHom.mapMatrix (Z i)=Z h := by
    let t := f.comp w.toRingEquiv.toRingHom
    have tb : t.mapMatrix B=U := by
      rw [← fb]
      ext j l
      change f (w (algebraMap K L (U₀ j l)))=f (algebraMap K L (U₀ j l))
      rw [w.commutes]
    have ct : central U (t.mapMatrix (Z i)) := by
      have k := change_centre B (Z i) f t (by rw [fb,fz]; exact (e i).property.1)
      rwa [tb] at k
    have rt : (t.mapMatrix (Z i)).rank=r := by
      rw [RingHom.mapMatrix_apply,Matrix.rank_map,← (Z i).rank_map f]
      exact (e i).property.2
    obtain ⟨j,p⟩ := e.surjective ⟨_,ct,rt⟩
    refine ⟨j,?_⟩
    apply (lift_inj m f)
    rw [fz,p]
    rfl
  obtain ⟨p,h⟩ : ∃ p : Polynomial K, p.map (algebraMap K L) = valueProduct v := by
    classical
    apply (lifts_iff_set_range _).mp
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro w
    choose t b using st w
    have it : Function.Injective t := by
      intro i j e'
      have z : Z i=Z j := by
        ext s t' : 1
        apply w.injective
        exact congrArg (fun A : Mat m L => A s t') ((b i).trans (e' ▸ (b j).symm))
      apply e.injective
      exact Subtype.ext (by rw [← fz,← fz,z])
    let σ := Equiv.ofBijective t ⟨it,Finite.surjective_of_injective it⟩
    have a : (valueProduct v).map w.toRingEquiv.toRingHom = valueProduct v := by
      rw [product_change]
      apply Fintype.prod_equiv σ
      intro i
      exact congrArg (fun y => X-C y) (congrArg (fun A : Mat m L => A j l) (b i))
    exact (Polynomial.coeff_map w.toRingEquiv.toRingHom n).symm.trans
      (congrArg (fun p => p.coeff n) a)
  refine ⟨p,?_⟩
  have q := congrArg (Polynomial.map f) h
  rw [Polynomial.map_map,product_change,show f.comp (algebraMap K L)=algebraMap K ℂ from
    RingHom.ext fun z => (IsScalarTower.algebraMap_apply K L ℂ z).symm] at q
  simpa only [fv] using q

end Pole

end SP03.Series.Gauge.Plane
end

