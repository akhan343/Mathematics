module
public import SP03.PrimeNewton
public import Mathlib.RingTheory.Valuation.LocalSubring

/-! The residue is algebraically closed. Simple points over any common
finite extension give a generic lower bound, with no assumption at infinity. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift
variable {m p : ℕ} [Fact p.Prime]


open Polynomial

theorem closed (p : ℕ) [Fact p.Prime] : IsAlgClosed (k p) := by
  apply IsAlgClosed.of_exists_root
  intro f mon irr
  have lift : f ∈ Polynomial.lifts (red p) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr (fun n => IsLocalRing.residue_surjective _)
  obtain ⟨g,w,d,h⟩ := Polynomial.lifts_and_degree_eq_and_monic lift mon
  obtain ⟨a,t⟩ := IsAlgClosed.exists_root (g.map (inc p))
    (by rw [h.degree_map,d]; exact (degree_pos_of_irreducible irr).ne')
  have int : IsIntegral (O p) a :=
    ⟨g,h,(eval_map_algebraMap _ _).symm.trans t⟩
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral int
  change inc p b = a at hb
  rw [IsRoot.def,← hb,eval_map,eval₂_at_apply] at t
  have e : g.eval b = 0 := (show Function.Injective (inc p) from Subtype.val_injective)
    (t.trans (map_zero _).symm)
  exact ⟨red p b,by rw [← w,eval_map,eval₂_at_apply,e,map_zero]⟩

abbrev Roots {R : Type} [CommRing R] (u : Mat m R) := {A // eqs u A = 0}

theorem lower {t : ℕ} {u : Mat m (k p)} {a : Fin t → Mat m (k p)}
    (inj : Function.Injective a) (h : ∀ i, Simple u (a i)) : t ≤ edDegree m := by
  obtain ⟨U,r,⟨w⟩⟩ := generic_lift u
  choose A b using fun i => (full_lift (U:=U) (X:=a i) (by rw [r]; exact h i)).exists
  let f (i : Fin t) := w ⟨(inc p).mapMatrix (A i), by rw [← eqs_map,(b i).2,map_zero]⟩
  have l : Function.Injective f := by
    intro i j e
    have z : A i = A j := Matrix.map_injective
      (show Function.Injective (inc p) from Subtype.val_injective)
      (congrArg Subtype.val (w.injective e))
    exact inj (by rw [← (b i).1,← (b j).1,z])
  simpa using Fintype.card_le_of_injective f l

theorem extension_lower {p t : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p]
    [Finite K] {u : Mat m K} {a : Fin t → Mat m K}
    (inj : Function.Injective a) (h : ∀ i, Simple u (a i)) : t ≤ edDegree m := by
  let := closed p
  let := characteristic p
  let := (ZMod.castHom (dvd_refl p) K).toAlgebra
  let := (ZMod.castHom (dvd_refl p) (k p)).toAlgebra
  let : Module.Finite (ZMod p) K := Module.Finite.of_finite
  let f := (IsAlgClosed.lift : K →ₐ[ZMod p] k p).toRingHom
  exact lower (u:=f.mapMatrix u) (a:=fun i => f.mapMatrix (a i))
    ((Matrix.map_injective f.injective).comp inj) (fun i => map_simple f f.injective (h i))

end SP03.PrimeFiber
