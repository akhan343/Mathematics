module
public import SP03.ConeProductClear

/-! Rationality over the constants of the product of arbitrary affine forms
on the generic critical locus, uniformly over algebraically independent data. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open DiagPhase DiagonalLoss Gauge.Plane.Pole PrimeFiber Matrix MvPolynomial
set_option maxHeartbeats 1600000
variable {m n : ℕ}

namespace CutProduct

def weights (L : Mat m F) (c : F) (i : Weights m) :=
  i.elim c (PrimeFiber.entries L)

theorem evaluate (L : Mat m F) (c : F) (Z : Fin n → Mat m F) :
    eval (weights L c) (packet Z) = ∏ i, (c + pairing L (Z i)) := by
  simp only [packet,form,map_prod,map_add,map_sum,map_mul,eval_C,eval_X,
    pairing,trace,diag_apply,Matrix.mul_apply,transpose_apply]
  apply Finset.prod_congr rfl
  intro l _
  change c + _ = _
  apply congrArg (c + ·)
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem uniform_product (L : Mat m F) (c : F) (δ : Derivation ℚ F F)
    (hL : md δ L = 0) (hc : δ c = 0) :
    ∃ P Q : MvPolynomial (Entry m) F,
      (∀ i, δ (P.coeff i) = 0) ∧ (∀ i, δ (Q.coeff i) = 0) ∧
      ∀ {U : Mat m F} (g : F ≃+* ℂ), AlgebraicIndependent ℚ (flat (g.mapMatrix U)) →
        ∀ e : Fin (edDegree m) ≃ DiagonalLoss.Solutions U,
          eval (PrimeFiber.entries U) Q ≠ 0 ∧
          eval (PrimeFiber.entries U) P = eval (PrimeFiber.entries U) Q * ∏ i, (c + pairing L (e i).val) := by
  obtain ⟨V,a,_⟩ := witnesses m
  obtain ⟨φ,t⟩ := embed_data a
  let := φ.toAlgebra
  obtain ⟨e₀⟩ := independent_count a
  let e : Fin (edDegree m) ≃ {Z // critical V Z} := e₀.symm
  let p := packet fun i => (e i).val
  have h (d) : p.coeff d ∈ Set.range φ := descend t e d
  have k (j) : δ (weights L c j) = 0 := by
    cases j with
    | none => exact hc
    | some l => exact congrArg (fun M : Mat m F => M l.1 l.2) hL
  obtain ⟨P,Q,hp,hq,hv⟩ := clear (flat V) p φ t h δ (weights L c) k
  refine ⟨P,Q,hp,hq,?_⟩
  intro U g b e'
  obtain ⟨v,z⟩ := conjugate a b
  let f := (v.trans g.symm).toRingHom
  have u (i : Entry m) : f (flat V i) = PrimeFiber.entries U i := by
    change g.symm (v (flat V i)) = _
    rw [z]
    exact g.symm_apply_apply _
  have d : f.mapMatrix V = U := Matrix.ext fun i j => u (i,j)
  have w := hv f
  rw [funext u,show MvPolynomial.map f p = _ from change_to f d e e',evaluate] at w
  exact w

end CutProduct

theorem product_form (L : HF) (c : F) (δ : Derivation ℚ F F)
    (hL : md δ L = 0) (hc : δ c = 0) :
    ∃ P Q : MvPolynomial (Entry 4) F,
      (∀ i, δ (P.coeff i) = 0) ∧ (∀ i, δ (Q.coeff i) = 0) ∧
      ∀ {U : HF} (g : F ≃+* ℂ), AlgebraicIndependent ℚ (flat (g.mapMatrix U)) →
        ∀ e : Fin (edDegree 4) ≃ DiagonalLoss.Solutions U,
          eval (PrimeFiber.entries U) Q ≠ 0 ∧
          eval (PrimeFiber.entries U) P = eval (PrimeFiber.entries U) Q * ∏ i, (c + pairing L (e i).val) :=
  CutProduct.uniform_product L c δ hL hc

#print axioms CutProduct.uniform_product
#print axioms product_form
end SP03.Series.PoleVariation
end
