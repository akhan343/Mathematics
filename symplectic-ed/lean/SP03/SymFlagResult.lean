module
public import SP03.SymFlagZero

/-! Passage from the pure-power tests in the 32-coordinate polynomial
ring to geometric exclusion over the residue field. -/
@[expose] public section
noncomputable section
namespace SP03.SymFlag
open SymBoundary SymBoundary.Tail
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
open Series.Gauge.Plane.Pole

theorem eliminate {K : Type} [Field K] (f : F →+* K)
    {Y : Mat 4 K} (h : Orbit (f.mapMatrix (SymmetricCut.data SymRank.sample)) Y)
    {p : Bool} {L : Lists} (s : AllSteps p 2 Lists.v2 L.v3) (lo : heads L)
    (t : Powers p) (g : ∀ i, leading (f.mapMatrix (SymmetricCut.data SymRank.sample)) Y p i = 0) :
    Y = 0 := by
  let c := Marked.chart
  let v := (eval₂Hom f (PrimeFiber.entries Y)).comp c.expand.toRingHom
  have van (i : Macaulay.Index) : v (Macaulay.generator c p i) = 0 := by
    change eval₂Hom f (PrimeFiber.entries Y) (c.expand (c.shrink _)) = 0
    rw [recover c f h,map_leading,sub_generic,sub_const]
    exact g i
  have z := all_zero v s lo van t
  ext i j
  have d : v (c.shrink (X (i,j))) = 0 := by
    rw [Chart.shrink,aeval_X]
    simp only [Chart.line,LinearMap.coe_mk,AddHom.coe_mk,map_sum,
      MvPolynomial.smul_eq_C_mul,map_mul,z,mul_zero,Finset.sum_const_zero]
  change eval₂Hom f (PrimeFiber.entries Y) (c.expand (c.shrink (X (i,j)))) = 0 at d
  rw [recover c f h,eval₂Hom_X'] at d
  exact d

theorem exclusion {K : Type} [Field K] (f : F →+* K)
    (nil : Powers false) (polar : Powers true) :
    Exclusion (f.mapMatrix (SymmetricCut.data SymRank.sample)) := by
  intro Y l r h m
  obtain ⟨b,g⟩ := vanish l r m
  cases b
  · exact eliminate f h SymCubic.ordinary_step heads0 nil g
  · exact eliminate f h SymCubic.mixed_step heads1 polar g

theorem marked_exclusion (nil : Powers false) (polar : Powers true) : Exclusion marked := by
  have h := exclusion (residueHom 1009) nil polar
  rw [SymmetricCut.map_data] at h
  exact h

#print axioms marked_exclusion
end SP03.SymFlag
end
