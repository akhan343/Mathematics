module
public import SP03.SymCompressMarked
public import SP03.SymHiddenRows

/-! Connect the four checked cubic minors with the invariant-module argument.
The selected row identities and the chart section are explicit hypotheses. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed.Marked
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress MvPolynomial Module Place
open _root_.SP03.SymmetricCut.Compressed.Pencil

variable {K : Type} [Field K] {z : Label → K} (c : Chart (data z)) (two : IsUnit (2:K))

theorem moving_bit : ∀ a, sign (moving a) = SymHidden.isolated a := by decide +kernel

theorem cubic_generation (sec : sectionOK c)
    {R : Type} [CommRing R] (f : R →+* K) (inj : Function.Injective f)
    (h : R →+* SymHidden.F)
    (rows : SymHidden.CubicLift f h (movingVars c) (step (fixedVars c) (F (Residue.read c) 2))) :
    LinearMap.range (Residue.P z two) ≤ hull (fixedVars c) (Residue.sector c two 5) := by
  apply moving_test c two sec
  intro a b d e
  rw [moving_bit,moving_bit,moving_bit] at e
  exact SymHidden.cubic f h _ _ inj rows a b d e

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem marked_generation {z : Label → SymHidden.F}
    (c : Chart (data z)) (two : IsUnit (2:SymHidden.F)) (sec : sectionOK c)
    (rows : SymHidden.CubicLift (RingHom.id SymHidden.F) (RingHom.id SymHidden.F)
      (movingVars c) (step (fixedVars c) (F (Residue.read c) 2))) :
    LinearMap.range (Residue.P z two) ≤ hull (fixedVars c) (Residue.sector c two 5) :=
  cubic_generation c two sec (RingHom.id _) Function.injective_id (RingHom.id _) rows

theorem quadratic_generation (sec : sectionOK c) (f : SymHidden.F →+* K)
    (rows : ∀ r, r < 64 → ∀ t, SymHidden.quadraticRow f (movingVars c) r t ∈
      step (fixedVars c) (F (Residue.read c) 1)) :
    LinearMap.range (Residue.P z two) ≤ hull (fixedVars c) (Residue.sector c two 5) := by
  apply cubic_generation c two sec f f.injective (RingHom.id _)
  apply SymHidden.cubic_rows
  intro r hr t a
  let U := F (Residue.read c) 1
  let V := F (Residue.read c) 2
  let g := fixedVars c
  let y := movingVars c a
  have k : step g U ≤ (step g V).comap (LinearMap.mulLeft K y) := by
    have l : U ≤ (step g V).comap (LinearMap.mulLeft K y) :=
      fun _ h => Submodule.mem_sup_left (F_times (Residue.read c) h (moving a))
    apply sup_le l
    apply iSup_le
    rintro i _ ⟨u,k,rfl⟩
    change y * (g i * u) ∈ step g V
    rw [mul_left_comm]
    exact step_times (F_times (Residue.read c) k (moving a)) i
  exact k (rows r hr t)

#print axioms quadratic_generation
#print axioms cubic_generation
#print axioms marked_generation

end SP03.SymmetricCut.Compressed.Marked
end
