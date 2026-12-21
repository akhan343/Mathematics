module
public import SP03.FiberInterpolation

/-! With integral branches, the special quotient length bounds the number of distinct generic roots, without any regularity hypothesis. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
open MvPolynomial PrimeFiber
variable {m n k : ℕ}


open PrimeLift
theorem roots_le_length {U : Mat m integral} (Z : Fin n → Mat m integral)
    (inj : Function.Injective Z) (h : ∀ i, eqs U (Z i)=0)
    [Module.Finite ℂ (AlgebraAt (reduction.mapMatrix U))] :
    n ≤ Module.finrank ℂ (AlgebraAt (reduction.mapMatrix U)) := by
  let x (a : Entry m) (i : Fin n) := Z i a.1 a.2
  have s : Function.Injective (fun i a => x a i) :=
    fun _ _ t => inj (Matrix.ext fun i j => congrFun t (i,j))
  have z : ideal U ≤ RingHom.ker (Ev x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change Ev x (PrimeFiber.equations U a)=0
    funext i
    have b := MvPolynomial.map_aeval (R:=↥integral) x
      (Pi.evalRingHom (fun _ => ↥integral) i) (PrimeFiber.equations U a)
    refine b.trans ?_
    exact (poly_eq (Z i) U a).trans (congrArg (fun M => M a.1 a.2) (h i))
  let B := Module.finBasis ℂ (AlgebraAt (reduction.mapMatrix U))
  choose p u using fun i => class_surj U (B i)
  have b : classOf U ∘ p=B := funext u
  exact lattice_rank s (lattice_generators z p (by rw [b]; exact B.span_eq))

theorem generic_upper_length {D : ComplexMat m} (b : EdIntegral D)
    [Module.Finite ℂ (AlgebraAt D)] : edDegree m ≤ Module.finrank ℂ (AlgebraAt D) := by
  obtain ⟨U,h,⟨e⟩⟩ := generic_deformation (D:=D)
  obtain ⟨A,u,l⟩ := integral_represent h.1
  choose Z v w using fun i => integral_represent (b (e.symm i).property h)
  have inj : Function.Injective Z := by
    intro i j t
    apply e.symm.injective
    apply Subtype.ext
    rw [← v,← v,t]
  have z (i) : eqs A (Z i)=0 := by
    obtain ⟨f⟩ := complex_model
    let φ := f.toRingHom.comp integral.subtype
    apply (show Function.Injective (φ.mapMatrix (m:=Idx m)) from
      Matrix.map_injective (f.injective.comp integral.subtype_injective))
    rw [eqs_map,map_zero,← complex_equations]
    change critical (f.mapMatrix (A.map integral.subtype)) (f.mapMatrix ((Z i).map integral.subtype))
    rw [u,v]
    exact (Series.transport f _ _).mp (e.symm i).property
  have t : reduction.mapMatrix A=D := l.trans h.2
  let : Module.Finite ℂ (AlgebraAt (reduction.mapMatrix A)) := by rw [t]; infer_instance
  have k := roots_le_length Z inj z
  rw [t] at k
  exact k

end Pole

end SP03.Series.Gauge.Plane
end

