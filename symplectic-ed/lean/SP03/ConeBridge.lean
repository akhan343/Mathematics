module
public import SP03.ConeRead
public import SP03.ConeSlopeAuto
public import SP03.ConeSubstitute

/-! From the direction condition to rigidity, and from a common polynomial
product to equality of the truncated pole orders. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open Matrix Gauge.Plane.Pole DiagPhase DiagonalLoss
set_option maxHeartbeats 3000000

variable {d : Idx 4 → ℂ} {X E V L : M} {U Z : HF} {r t q : ℚ} {δ : Derv}

open HahnSeries

/-- Only genuine poles, at the chosen residue, enter this condition. -/
def ConicPoles (d : I → ℂ) :=
  ∀ {U Z : HF} {q : ℚ}, over (diagonal d) U → critical U Z → q<0 →
    low q Z → part q Z≠0 → AlgBridge.Sector d (part q Z)

theorem rigid_drive (a : AlgebraicIndependent ℚ d) (p : ConicPoles d)
    (c : critical (diagonal d) X) (j : DiagPhase.Jet U (diagonal d) E)
    (k : Varies d X E) (z : Still d X E U δ) (m : 1<r)
    (b : critical (drive U V r) Z) : Rigid δ Z := by
  intro q v l n
  let Y := U-datum (diagonal d)+mono r V
  have e : drive U V r=BoundaryRoute.input d Y := by
    change U+mono r V = datum _ + (U- _ + _)
    abel
  rw [e] at b
  have y : low 1 Y := j.first.add ((mono_low r V).mono m.le)
  have u : part 1 Y=E := by
    unfold Y
    rw [part_add,j.slope,low_iff.mp (mono_low r V) _ m,add_zero]
  have w := p (input_reduction d y one_pos) b v l n
  exact invariant a c b y l w (u.symm ▸ k) z.1 z.2.1 (by rw [u,z.2.2.1])

abbrev Listing (U : HF) := Fin (edDegree 4) ≃ DiagonalLoss.Solutions U

def Presents (L : M) (t : ℚ) (P Q : MvPolynomial (Entry 4) F) (U : HF) (e : Listing U) :=
  MvPolynomial.eval (PrimeFiber.entries U) Q ≠ 0 ∧
  MvPolynomial.eval (PrimeFiber.entries U) P = MvPolynomial.eval (PrimeFiber.entries U) Q *
    ∏ i, reading t L (e i).val

variable {P Q : MvPolynomial (Entry 4) F} {e : Listing U} {x y : F}

theorem read_product (ht : t<0) (z : ∀ i, Sees L (e i).val)
    (h : Presents L t P Q U e)
    (a : x=MvPolynomial.eval (PrimeFiber.entries U) P)
    (b : y=MvPolynomial.eval (PrimeFiber.entries U) Q) :
    x ≠ 0 ∧ y ≠ 0 ∧ x/y = ∏ i, reading t L (e i).val ∧
      (x/y).order = ∑ i, cost t (e i).val := by
  rw [a,b,h.2]
  have v (i) (_ : i ∈ Finset.univ) := (reading_order ht (z i)).1
  have w := h.1
  rw [mul_div_cancel_left₀ _ w]
  refine ⟨mul_ne_zero w (Finset.prod_ne_zero_iff.mpr v),w,rfl,?_⟩
  rw [order_product _ _ v]
  exact Finset.sum_congr rfl fun i _ => (reading_order ht (z i)).2

theorem cutoff (e : Listing U) (f : ∀ r, Listing (drive U V r))
    (dU : md (differentiate 0 δ) U=0) (dV : md δ V=V) (dL : md δ L=0)
    (b : ∀ r, 1<r → ∀ i, Rigid δ (f r i).val)
    (ht : t<0) (z : ∀ i, Sees L (e i).val) (w : ∀ r i, Sees L (f r i).val)
    (j : ∀ i, differentiate 0 δ (P.coeff i)=0)
    (k : ∀ i, differentiate 0 δ (Q.coeff i)=0)
    (h : Presents L t P Q U e) (y : ∀ r, Presents L t P Q _ (f r)) :
    (∑ i, cost t (f 1 i).val) = ∑ i, cost t (e i).val := by
  obtain ⟨A,α,o,p⟩ := substitute dU dV P j
  obtain ⟨B,β,u,q⟩ := substitute dU dV Q k
  have m := read_product ht z h o u
  have v (r : ℚ) := read_product ht (w r) (y r) (p r) (q r)
  rw [← (v 1).2.2.2,← m.2.2.2]
  refine slope_auto α β m.1 m.2.1 ?_
  intro r hr
  rw [(v r).2.2.1]
  exact fixed_product _ _ fun i => reading_rigid ht (w r i) (b r hr i) dL

#print axioms rigid_drive
#print axioms cutoff

end SP03.Series.PoleVariation
end
