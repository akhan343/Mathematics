module
public import MF31.TriWeight
public import MF31.Triple
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! A simultaneous sign obstruction for an action of order three. -/
@[expose] public section
namespace MF31
open Matrix Median
noncomputable section
variable {n : ℕ}
local notation "V" => Fin n → ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ

theorem no_invariant_map (A : M) (hc : A^3 = 1) (hn : A ≠ 1)
    (F : V → V) (hf : Continuous F) (he : ∀ x, F (A *ᵥ x) = F x)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x : V, x ≠ 0 → (1-t) • x + t • F x ≠ 0) :
    False := by
  obtain ⟨m,τ,L,hτ,hτ',hL⟩ := cyclic_model A hc hn
  let G (v : Fin 3 → V) (i : Fin 3) := if i = 2 then v i else F (v i)
  have cg : Continuous G := by
    apply continuous_pi
    intro i
    unfold G
    split <;> fun_prop
  have eg (x : Fin (m+2) → ℝ) : G (L (x ∘ τ)) = G (L x) := by
    rw [hL]
    funext i
    fin_cases i <;> simp [G, ← Matrix.mulVec_mulVec,he]
  let H (p : ℝ × Cube.Point m) := L.symm ((1-p.1) • L p.2 + p.1 • G (L p.2))
  have cl : Continuous L := L.toLinearMap.continuous_of_finiteDimensional
  have cs : Continuous L.symm := L.symm.toLinearMap.continuous_of_finiteDimensional
  apply Cube.Ternary.no_cycle τ hτ hτ' H (by unfold H; fun_prop) _ (by simp [H]) (by simp [H,eg])
  intro t ht x hx heq
  have hz := L.symm.injective (heq.trans L.symm.map_zero.symm)
  apply hx
  apply L.injective
  rw [map_zero]
  funext i
  have e := congrFun hz i
  change (1-t) • L x i + t • G (L x) i = (0:V) at e
  by_cases hi : i = 2
  · simpa [G,hi,sub_smul] using e
  by_contra hne
  exact h t ht _ hne (by simpa [G,hi] using e)

private theorem cycle_med (x y z : ℝ) : med y z x = med x y z := by
  unfold med
  rw [min_comm y x,min_comm z x]
  simp only [max_assoc,max_comm]

theorem opposed_cube (A : M) (hc : A^3 = 1) (hn : A ≠ 1) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, x i * (A *ᵥ x) i ≤ 0 ∧ x i * ((A*A) *ᵥ x) i ≤ 0 := by
  have he (x : V) : center A (A *ᵥ x) = center A x := by
    have hcu : A*A*A = 1 := by simpa [pow_succ,sq] using hc
    funext i
    simp only [center,Matrix.mulVec_mulVec,hcu,Matrix.one_mulVec,cycle_med]
  by_contra! hg
  have cc : Continuous (center A) := by
    apply continuous_pi
    intro i
    simp only [center,med,Matrix.mulVec,dotProduct]
    fun_prop
  apply no_invariant_map A hc hn _ cc he
  intro t ht x hx hv
  have step (u v w : ℝ) (ha : 0 < u*v ∨ 0 < u*w) :
      (1-t)*u+t*med u v w ≠ 0 := by
    have hm : 0 < u*med u v w := by
      unfold med
      rcases ha with h|h <;> rcases mul_pos_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact mul_pos h₁ ((lt_min h₁ h₂).trans_le (le_max_left _ _))
      · exact mul_pos_of_neg_of_neg h₁ (max_lt (min_lt_of_left_lt h₁)
          (max_lt (min_lt_of_left_lt h₁) (min_lt_of_left_lt h₂)))
      · exact mul_pos h₁ ((lt_min h₁ h₂).trans_le ((le_max_left _ _).trans (le_max_right _ _)))
      · exact mul_pos_of_neg_of_neg h₁ (max_lt (min_lt_of_left_lt h₁)
          (max_lt (min_lt_of_left_lt h₁) (min_lt_of_right_lt h₂)))
    intro e
    rcases ht.1.eq_or_lt with h|h
    · rw [←h] at e
      simp at e
      simp [e] at hm
    linarith only [congrArg (u * ·) e, mul_pos h hm,
      mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg u)]
  obtain ⟨i,hi⟩ := hg x hx
  exact step (x i) ((A *ᵥ x) i) (((A*A) *ᵥ x) i) (by grind) (congrFun hv i)

theorem cube_rigidity (A : M) (h : IsP A) (hc : A^3 = 1) : A = 1 := by
  by_contra hn
  obtain ⟨x,hx,hh⟩ := opposed_cube A hc hn
  obtain ⟨i,hi⟩ := h.sign x hx
  exact hi.not_ge (hh i).1

end
end MF31

#print axioms MF31.cube_rigidity
#print axioms MF31.opposed_cube
