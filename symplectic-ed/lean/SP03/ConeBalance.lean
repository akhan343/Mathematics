module
public import SP03.ConeBridge
public import SP03.ConeProduct
public import SP03.ConeProfile
public import SP03.JetEquation

/-! Transfer of the escape count to an incidence deformation through an arbitrary point. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open Matrix Gauge.Plane.Pole DiagPhase DiagonalLoss
set_option maxHeartbeats 3000000

variable {d : Idx 4 → ℂ} {X E V L : M} {U Z : HF} {r t q : ℚ} {δ : Derv}

variable {g : F ≃+* ℂ}

theorem cutoff_equal (a : AlgebraicIndependent ℚ d) (p : ConicPoles d)
    (c : critical (diagonal d) X) (j : DiagPhase.Jet U (diagonal d) E)
    (k : Varies d X E) (h : Ready d X E U V)
    (u : AlgebraicIndependent ℚ (flat (g.mapMatrix U))) (e : Listing U)
    (f : ∀ r, Listing (drive U V r)) (ht : t<0) :
    (∑ i, cost t (f 1 i).val) = ∑ i, cost t (e i).val := by
  let Z : Fin (edDegree 4) ⊕ ℚ × Fin (edDegree 4) → HF :=
    Sum.elim (fun i => (e i).val) (fun i => (f i.1 i.2).val)
  obtain ⟨L,δ,z,v,l,s⟩ := probe h Z
  have y : md (differentiate 0 δ) (datum L) = 0 := by
    ext i j : 1
    have b : δ (L i j)=0 := congrArg (fun A : M => A i j) l
    change differentiate 0 δ (HahnSeries.C (L i j))=0
    rw [diff_C,b,map_zero]
  have w : differentiate 0 δ (HahnSeries.single t 1)=0 := by
    rw [diff_single,Derivation.map_one_eq_zero,map_zero]
  obtain ⟨P,Q,b,r,m⟩ := product_form _ _ _ y w
  exact cutoff e f z.2.2.2 v l
    (fun _ hr i => rigid_drive a p c j k z hr (f _ i).property)
    ht (fun i => s (.inl i)) (fun r i => s (.inr (r,i))) b r
    (m g u e) (fun r => m g (h.independent g r) (f r))

theorem preserved (a : AlgebraicIndependent ℚ d) (p : ConicPoles d)
    (c : critical (diagonal d) X) (j : DiagPhase.Jet U (diagonal d) E)
    (k : Varies d X E) (h : Ready d X E U V)
    (u : AlgebraicIndependent ℚ (flat (g.mapMatrix U))) :
    Nat.card (Esc (drive U V 1)) = Nat.card (Esc U) := by
  obtain ⟨e⟩ := independent_equiv u
  let f (r : ℚ) := (independent_equiv (h.independent g r)).some.symm
  exact compare_counts (f 1) e.symm fun _ ht => cutoff_equal a p c j k h u e.symm f ht

theorem all_orders (a : AlgebraicIndependent ℚ d) (p : ConicPoles d)
    (c : critical (diagonal d) X) (j : DiagPhase.Jet U (diagonal d) E)
    (k : Varies d X E) (h : Ready d X E U V)
    (u : AlgebraicIndependent ℚ (flat (g.mapMatrix U))) (e : Listing U)
    (f : ∀ r, Listing (drive U V r)) :
    negativeProfile (fun i => (f 1 i).val) = negativeProfile (fun i => (e i).val) :=
  compare_profiles (fun _ ht => cutoff_equal a p c j k h u e f ht)

#print axioms all_orders


theorem through_every {X : ComplexMat 4} (a : AlgebraicIndependent ℚ d) (p : ConicPoles d) (c : critical (diagonal d) X) :
    Through d X := by
  obtain ⟨f⟩ := complex_model
  obtain ⟨E,U,Y,_,k,b,u,j,l⟩ := through c f
  obtain ⟨V,h⟩ := ready d X E U
  refine ⟨f,U,⟨⟨Y,b⟩,l.1⟩,j.now,u,l.2,?_⟩
  rw [← preserved a p c j k h u]
  exact free_start a h j

theorem singular_gap {X : ComplexMat 4} (a : AlgebraicIndependent ℚ d) (p : ConicPoles d)
    (c : critical (diagonal d) X) (s : ¬Matching.Good d X) : 31394 ≤ edDegree 4 := by
  have v := extra (through_every a p c) s
  have b := PolynomialArc.regular_bound a
  obtain ⟨n,w⟩ := degree_even (m:=4) (by decide)
  omega

theorem thirteen_iff (a : AlgebraicIndependent ℚ d) (p : ConicPoles d) :
    Thirteen d ↔ edDegree 4 ≤ 31393 := by
  constructor
  · exact fun b => Jet.exact_iff_ceiling.mp ((Jet.case_thirteen a b.1).mpr b)
  exact fun b => (PolynomialArc.from_through a (fun x => through_every a p x.property) b).2

#print axioms cutoff_equal
#print axioms preserved
#print axioms through_every
#print axioms singular_gap
#print axioms thirteen_iff

end SP03.Series.PoleVariation
end
