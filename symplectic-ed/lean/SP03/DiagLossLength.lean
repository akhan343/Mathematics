module
public import SP03.DiagLossEscape

/-! The special scheme length equals the number of bounded branches of a regular deformation. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagonalLoss
open Matrix Gauge.Plane.Pole PrimeLift PrimeFiber
variable {m n : ℕ} {D V : ComplexMat m} {U Z : Mat m F}

open MvPolynomial Module

def onBounded (U : Mat m F) (Q : Pol m integral) (Z : Bdd U) : F :=
  eval (PrimeFiber.entries Z.val.val) (embedPoly m Q)

theorem lift_independent (f : Finite {Y // critical D Y}) (h : over D U)
    [Finite (Solutions U)] (reg : Regular U) {p : Fin n → Pol m integral}
    (b : LinearIndependent ℂ (fun i => cl D (MvPolynomial.map reduction (p i)))) :
    LinearIndependent F (fun i => onBounded U (p i)) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro x v j
  by_contra z
  obtain ⟨k,s⟩ := Pencil.largest integral ordered x j
  choose y hy using s
  have nz : x k ≠ 0 := fun t => z (by rw [hy j,t,mul_zero])
  have e : y k = 1 := by
    apply Subtype.ext
    exact mul_right_cancel₀ nz ((hy k).symm.trans (one_mul _).symm)
  have a := bounded_membership f h reg (∑ i,C (y i)*p i) (by
    intro Z
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    have w := congrFun v Z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,onBounded] at w
    simp only [embedPoly,map_sum,map_mul,MvPolynomial.map_C,eval_C,Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) w
    intro i _
    rw [← mul_assoc,mul_comm (x k)]
    change ((y i).val * x k) * onBounded U (p i) Z = x i * onBounded U (p i) Z
    rw [← hy])
  simp only [map_sum,map_mul,MvPolynomial.map_C] at a
  have q := Fintype.linearIndependent_iff.mp b (fun i => reduction (y i))
    (linear_membership.mp a) k
  rw [e,map_one] at q
  exact one_ne_zero q

theorem length_le_bounded (f : Finite {Y // critical D Y}) (h : over D U)
    [Finite (Solutions U)] (reg : Regular U) :
    finrank ℂ (AlgebraAt D) ≤ Nat.card (Bdd U) := by
  let := finite_length f
  let B := finBasis ℂ (AlgebraAt D)
  choose q t using fun i => Ideal.Quotient.mkₐ_surjective ℂ (PrimeFiber.ideal D) (B i)
  choose p r using fun i => MvPolynomial.map_surjective reduction residue_surjective (q i)
  have v : (fun i => cl D (MvPolynomial.map reduction (p i))) = B := by
    funext i
    rw [r]
    exact t i
  let := Fintype.ofFinite (Bdd U)
  have l := lift_independent f h reg (p:=p) (by rw [v]; exact B.linearIndependent)
  have a := l.fintype_card_le_finrank
  rwa [Fintype.card_fin,finrank_pi,← Nat.card_eq_fintype_card] at a

theorem bounded_le_length (f : Finite {Y // critical D Y}) (h : over D U)
    [Finite (Solutions U)] : Nat.card (Bdd U) ≤ finrank ℂ (AlgebraAt D) := by
  let := finite_length f
  let e := Finite.equivFin (Bdd U)
  obtain ⟨A,u,l⟩ := integral_represent h.1
  choose Z v _ using fun i => integral_represent (e.symm i).property
  have inj : Function.Injective Z := by
    intro i j t
    apply e.symm.injective
    apply Subtype.ext
    apply Subtype.ext
    rw [← v,← v,t]
  have z (i) : eqs A (Z i)=0 := by
    obtain ⟨g⟩ := complex_model
    let φ := g.toRingHom.comp integral.subtype
    apply (show Function.Injective (φ.mapMatrix (m:=Idx m)) from
      Matrix.map_injective (g.injective.comp integral.subtype_injective))
    rw [eqs_map,map_zero,← complex_equations]
    change critical (g.mapMatrix (A.map integral.subtype)) (g.mapMatrix ((Z i).map integral.subtype))
    rw [u,v]
    exact (Series.transport g _ _).mp (e.symm i).val.property
  have t : reduction.mapMatrix A=D := l.trans h.2
  let : Module.Finite ℂ (AlgebraAt (reduction.mapMatrix A)) := by rw [t]; infer_instance
  have k := roots_le_length Z inj z
  rw [t] at k
  exact k

theorem bounded_length (f : Finite {Y // critical D Y}) (h : over D U)
    [Finite (Solutions U)] (reg : Regular U) :
    finrank ℂ (AlgebraAt D) = Nat.card (Bdd U) :=
  le_antisymm (length_le_bounded f h reg) (bounded_le_length f h)

end SP03.Series.DiagonalLoss
end
