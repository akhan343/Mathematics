module
public import SP03.FourSplitWeights

/-! Exact count on all proper cuts without any global finiteness or simplicity hypothesis. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open scoped Classical
theorem card_split (v : AlgebraicIndependent ℚ d) : Nat.card (SplitSet d) = 7360 := by
  let := finite_split v
  let := Fintype.ofFinite (SplitSet d)
  have x (i : Fin 4) : (∑ z : SplitSet d, weight (single i z.val.val))=2176 :=
    (weights (single i) fun _ u => Or.inl ⟨i,u⟩).trans (singleton v i).1
  have y (i : Fin 3) : (∑ z : SplitSet d, weight (double i z.val.val))=576 :=
    (weights (double i) fun _ u => Or.inr ⟨i,u⟩).trans (halves v i).1
  have c : (∑ z : SplitSet d, weight (full z.val.val))=256 :=
    (weights full fun _ u => Or.inl ⟨0,u 0⟩).trans (fully_split v)
  have p (i j : Fin 4) (h : i≠j) :
      (∑ z : SplitSet d, weight (single i z.val.val ∧ single j z.val.val))=384 :=
    (weights (fun M => single i M ∧ single j M) fun _ u => Or.inl ⟨i,u.1⟩).trans
      (intersections v i j h)
  have r (z : SplitSet d) : weight (separated z.val.val) = 1 := by simp [weight,z.property]
  have s := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun (X : SplitSet d) _ => sum_rule X.val.val)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,x,y,c,p 0 1 (by decide),
    p 0 2 (by decide),p 0 3 (by decide),p 1 2 (by decide),p 1 3 (by decide),p 2 3 (by decide),
    r,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,← Nat.card_eq_fintype_card] at s
  omega

theorem split_points (v : AlgebraicIndependent ℚ d) :
    Nonempty (SplitSet d ≃ Fin 7360) ∧
    ∀ X : SplitSet d, Function.Injective (linOp (diagonal d) X.val.val) := by
  let := finite_split v
  exact ⟨⟨Finite.equivFinOfCardEq (card_split v)⟩,fun X => (regular v _ X.property).2⟩

end SP03.Triple.FourSplit
end
