module
public import SP03.FlowOrbitMatrix
/-! Distinct diagonal entries certified by the roots of a separable octic. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.FlowOrbit
open Polynomial
variable (K : Type) [Field K]
def octic : K[X] :=
  (X+C 416)*(C 1*X^2+C 680*X+C 620)*(C 1*X^2+C 948*X+C 195)*
  (C 1*X^3+C 746*X^2+C 305*X+C 194)
theorem degree_eight : (octic K).natDegree = 8 := by
  have a := natDegree_X_add_C (416 : K)
  have b := natDegree_quadratic (b:=680) (c:=620) (one_ne_zero (α:=K))
  have c := natDegree_quadratic (b:=948) (c:=195) (one_ne_zero (α:=K))
  have d := natDegree_cubic (b:=746) (c:=305) (d:=194) (one_ne_zero (α:=K))
  have nz {f : K[X]} {m : ℕ} (e : f.natDegree=m+1) : f ≠ 0 := by
    intro h; simp [h] at e
  rw [octic,natDegree_mul (mul_ne_zero (mul_ne_zero (nz a) (nz b)) (nz c)) (nz d),
    natDegree_mul (mul_ne_zero (nz a) (nz b)) (nz c),natDegree_mul (nz a) (nz b),a,b,c,d]
variable [CharP K 1009]
set_option maxHeartbeats 3000000 in
theorem squarefree_eight : (octic K).Separable := by
  rw [separable_def]
  refine ⟨519*X^6+413*X^5+142*X^4+897*X^3+328*X^2+219*X+260,
    818*X^7+814*X^6+749*X^5+659*X^4+668*X^3+541*X^2+919*X+525,?_⟩
  have hz : (1009 : K[X]) = 0 := by
    simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero K[X] 1009
  let Q : K[X] :=
    7*X^14+17275*X^13+15334232*X^12+5754927539*X^11+762852801589*X^10+
    1639558701492*X^9+1885049364724*X^8+1898862458863*X^7+1863591204046*X^6+
    1656086561653*X^5+1761756726520*X^4+1649488495646*X^3+913024982570*X^2+
    276549039840*X+40757105111
  calc
    _ = 1 + 1009*Q := by
      simp only [octic, derivative_mul,map_add,derivative_C,derivative_X,derivative_pow,Q]
      simp only [map_one,map_ofNat,Nat.cast_ofNat]
      ring
    _ = 1 := by rw [hz,zero_mul,add_zero]

theorem roots_eight [IsAlgClosed K] :
    ∃ f : Fin 8 → K, Function.Injective f ∧ ∀ i, (octic K).IsRoot (f i) := by
  classical
  have h : (octic K).roots.toFinset.card=8 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (squarefree_eight K)),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,degree_eight]
  let e := (Finset.equivFinOfCardEq h).symm
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i =>
    isRoot_of_mem_roots (Multiset.mem_toFinset.mp (e i).property)⟩

end SP03.Triple.FourSplit.FlowOrbit

