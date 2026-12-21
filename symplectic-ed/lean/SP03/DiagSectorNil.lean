module
public import SP03.DiagSectorCorrection

/-! Length divisibility for every power of the nilradical. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.Diagonal
open Matrix Matching Census PrimeLift PrimeFiber Module
variable {d : I₄ → ℂ} {n : ℕ}

theorem preserves {R : Type} [CommRing R] (u : R →+* R) (k : ℕ) {x : R}
    (hx : x ∈ (nilradical R)^k) : u x ∈ (nilradical R)^k := by
  have j : Ideal.map u (nilradical R) ≤ nilradical R := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a h
    exact mem_nilradical.mpr ((mem_nilradical.mp h).map u)
  have e := Ideal.mem_map_of_mem u hx
  rw [Ideal.map_pow] at e
  exact Ideal.pow_right_mono j k e

theorem radical_below : (nilradical (A d)).restrictScalars ℂ ≤ residual d := by
  intro x h
  rw [mem]
  intro Y
  exact ((mem_nilradical.mp h).map (read Y)).eq_zero

def layer (d : I₄ → ℂ) (j : ℕ) := ((nilradical (A d)) ^ j : Ideal (A d)).restrictScalars ℂ

def nilPart (d : I₄ → ℂ) (j : ℕ) (h : j ≠ 0) : Part d :=
  ⟨layer d j,
   ⟨fun _ k => radical_below (Ideal.pow_le_self h k),
    fun q _ k => Ideal.mul_mem_left _ q k,
    fun g _ k => preserves (turnA d g).toRingHom _ k,
    fun {_} k => preserves (tau d).toRingHom _ k,
    fun {_} k => preserves (mu d).toRingHom _ k,
    fun t _ k => preserves t.changeOfSign _ k,
    fun t _ k => preserves t.shift _ k⟩⟩

def jets (d : I₄ → ℂ) (j : ℕ) :=
  finrank ℂ (mirrorMinus d ⊓ layer d j : Submodule ℂ (A d))

theorem layer_length (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    {j : ℕ} (h : j ≠ 0) : finrank ℂ (layer d j) = 32 * jets d j :=
  (nilPart d j h).length v f

open MvPolynomial
def values (d : I₄ → ℂ) : A d →ₐ[ℂ] Fiber d → ℂ := AlgHom.pi value

theorem values_onto (d : I₄ → ℂ) (f : Finite (Fiber d)) : Function.Surjective (values d) := by
  intro t
  obtain ⟨p,h⟩ := SP03.Odd.Signs.interp (fun Y : Fiber d => Y.val) Subtype.val_injective t
  exact ⟨SP03.Odd.Signs.cls (diagonal d) p,funext h⟩

theorem nilker (d : I₄ → ℂ) : LinearMap.ker (values d).toLinearMap = layer d 1 := by
  rw [layer,pow_one]
  ext a
  change values d a = 0 ↔ a ∈ nilradical (A d)
  rw [mem_nilradical]
  refine ⟨?_,fun h => (h.map (values d)).eq_zero⟩
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  intro h
  let D := diagonal d
  have t : p ∈ (ideal D).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=ℂ),mem_vanishingIdeal_iff]
    intro x b
    have c : critical D (matrixOf x) := by
      apply (Series.Gauge.Plane.Pole.complex_equations _ _).mpr
      ext j k
      have a := mem_zeroLocus_iff.mp b (PrimeFiber.equations D (j,k))
        (Ideal.subset_span ⟨(j,k),rfl⟩)
      rw [aeval_eq_eval] at a
      exact (poly_eq (matrixOf x) D (j,k)).symm.trans a
    rw [aeval_eq_eval]
    exact congrFun h ⟨matrixOf x,c⟩
  obtain ⟨n,r⟩ := t
  exact ⟨n,by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr r⟩

theorem count_points (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    Nat.card (Fiber d) + 32 * jets d 1 = finrank ℂ (A d) := by
  let := Fintype.ofFinite (Fiber d)
  let := Series.Gauge.Plane.Pole.finite_length f
  have k := (values d).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective (values d).toLinearMap from
    values_onto d f),finrank_top,finrank_pi,← Nat.card_eq_fintype_card,nilker,layer_length v f
    (by decide : 1 ≠ (0:ℕ))] at k
  exact k

end SP03.Triple.FourSplit.Diagonal
end
