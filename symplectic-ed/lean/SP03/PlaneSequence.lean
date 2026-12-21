module
public import SP03.PlaneProper
public import Mathlib.RingTheory.Algebraic.Cardinality

/-! Realization of a nonprincipal residue field of complex sequences in the complex numbers. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}


open Filter Cardinal

def eventual : Ideal (ℕ → ℂ) where
  carrier := {s | ∀ᶠ n in atTop, s n=0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro f g h k
    exact (Eventually.and h k).mono fun n t => by simp [t.1,t.2]
  smul_mem' := by
    intro f g h
    exact Eventually.mono h fun n t => by simp [t]

theorem sequence_model :
    ∃ ψ : (ℕ → ℂ) →+* ℂ, ∀ y, (∀ᶠ n in atTop, y n≠0) → ψ y≠0 := by
  have u : eventual≠⊤ := by
    intro e
    have z : ∀ᶠ n in atTop, (1:ℕ → ℂ) n=0 := show (1:ℕ → ℂ)∈eventual by rw [e]; trivial
    exact one_ne_zero z.exists.choose_spec
  obtain ⟨M,s,h⟩ := Ideal.exists_le_maximal _ u
  let L := (ℕ → ℂ) ⧸ M
  let : Field L := Ideal.Quotient.field M
  let ι := Ideal.Quotient.mk M
  let c : ℂ →+* L := ι.comp (Pi.constRingHom ℕ ℂ)
  let : CharZero L := charZero_of_injective_algebraMap c.injective
  let B := AlgebraicClosure L
  have e : #L = #ℂ := by
    refine le_antisymm ?_ (mk_le_of_injective c.injective)
    apply (mk_le_of_surjective (f:=ι) Ideal.Quotient.mk_surjective).trans
    rw [mk_arrow,mk_eq_aleph0 ℕ,mk_complex,lift_id,lift_id,continuum_power_aleph0]
  have b : #B = #ℂ := by
    refine le_antisymm ?_ (mk_le_of_injective ((algebraMap L B).comp c).injective)
    have v := Algebra.IsAlgebraic.cardinalMk_le_max L B
    simpa [e,mk_complex,max_eq_left aleph0_lt_continuum.le] using v
  obtain ⟨f⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (by rw [b,mk_complex]; exact aleph0_lt_continuum) (Cardinal.eq.mp b)
  let v := f.toRingHom.comp (algebraMap L B)
  refine ⟨v.comp ι,fun y p => ?_⟩
  have t : y*y⁻¹-1∈M := by
    apply h
    exact p.mono fun n z => by simp [z]
  have r : ι y * ι y⁻¹ =1 := by
    have w := (Ideal.Quotient.eq_zero_iff_mem (I:=M)).mpr t
    change ι _=0 at w
    rwa [map_sub,map_one,map_mul,sub_eq_zero] at w
  rw [RingHom.comp_apply]
  exact (map_ne_zero_iff v v.injective).mpr (left_ne_zero_of_mul (r.symm ▸ one_ne_zero))

end Pole

end SP03.Series.Gauge.Plane
end

