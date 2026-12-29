import TR05.Defect

/-! The 2 × 2 × 2 × 2 exclusion at rank three. This constructs an
explicit polynomial relation on tangent variations in all factor tuples.
The relation is nontrivial near (e₀,e₁,e₀+e₁) in each mode. -/
noncomputable section
set_option autoImplicit false
open NLA.Statements.TR06

namespace TR05
namespace Four

private abbrev dims : Fin 4 → ℕ := fun _ => 2
private abbrev F := ∀ j, Fin (dims j) → ℝ
private abbrev P := Factors dims

private def bracket (u v : F) (j : Fin 4) : ℝ :=
  u j 0 * v j 1 - u j 1 * v j 0

private def scale (s : Fin 4 → ℝ) (u : F) : F :=
  fun j i => s j * u j i

/-- Moving back through the scaling, the variation picks up the
product of the other three scale factors. There is no division. -/
private def liftVar (s : Fin 4 → ℝ) (w : F) : F :=
  fun j i => (∏ k, if k = j then 1 else s k) * w j i

private theorem scaled_derivative (s : Fin 4 → ℝ) (u w : F) :
    OuterVariation (dims := dims) u (liftVar s w) =
      OuterVariation (dims := dims) (scale s u) w := by
  apply PiLp.ext
  intro q
  simp +decide [OuterVariation, liftVar, scale, Fin.prod_univ_four, Fin.sum_univ_four]
  ring

private theorem two_by_three (f g h : F) :
    scale (bracket f g) h = scale (bracket h g) f + scale (bracket f h) g := by
  funext j i
  fin_cases i <;> simp [scale, bracket] <;> ring

set_option maxHeartbeats 1200000 in
private theorem variation_identity (a b : F) :
    OuterVariation (dims := dims) a (fun j i => -a j i - 2*b j i) +
    OuterVariation (dims := dims) b (fun j i => b j i + 2*a j i) +
    OuterVariation (dims := dims) (a+b) (fun j i => a j i - b j i) = 0 := by
  apply PiLp.ext
  intro q
  simp +decide [OuterVariation, Fin.prod_univ_four, Fin.sum_univ_four]
  ring

private def variations (p : P) : P :=
  let a := scale (bracket (p 2) (p 1)) (p 0)
  let b := scale (bracket (p 0) (p 2)) (p 1)
  ![liftVar (bracket (p 2) (p 1)) (fun j i => -a j i - 2*b j i),
    liftVar (bracket (p 0) (p 2)) (fun j i => b j i + 2*a j i),
    liftVar (bracket (p 0) (p 1)) (fun j i => a j i - b j i)]

private theorem zero_sum (p : P) :
    ∑ i, OuterVariation (dims := dims) (p i) (variations p i) = 0 := by
  rw [Fin.sum_univ_three]
  simp only [variations, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, scaled_derivative, two_by_three (p 0) (p 1) (p 2)]
  exact variation_identity _ _

private def sample : P :=
  ![fun _ => ![(1:ℝ),0], fun _ => ![(0:ℝ),1], fun _ => ![(1:ℝ),1]]

private def q : Entry dims := fun _ => 0

private theorem sample_nonzero (i : Fin 3) : Outer (dims := dims) (sample i) ≠ 0 := by
  intro h
  have he := congrArg (fun t : Tensor dims ℝ => t (fun _ => if i = 1 then 1 else 0)) h
  fin_cases i <;> norm_num [Outer, sample, Fin.prod_univ_four] at he

private theorem pivot_nonzero :
    OuterVariation (dims := dims) (sample 0) (variations sample 0) q ≠ 0 := by
  norm_num [OuterVariation, sample, variations, q, liftVar, bracket, scale,
    Fin.prod_univ_four, Fin.sum_univ_four]

private theorem pivot_continuous :
    Continuous (fun p : P => OuterVariation (dims := dims) (p 0) (variations p 0) q) := by
  refine continuous_finsetSum (f := fun j (p : P) =>
    ∏ k, if k = j then variations p 0 k (q k) else p 0 k (q k)) Finset.univ ?_
  intro j _
  apply continuous_finsetProd
  intro k _
  by_cases h : k = j
  · simp only [ite_eq_left h]
    have hp : Continuous (fun p : P =>
        ∏ m : Fin 4, if m = k then 1 else bracket (p 2) (p 1) m) := by
      apply continuous_finsetProd
      intro m _
      by_cases hm : m = k <;> simp [hm, bracket] <;> fun_prop
    have hw : Continuous (fun p : P =>
        -(bracket (p 2) (p 1) k * p 0 k (q k)) -
        2 * (bracket (p 0) (p 2) k * p 1 k (q k))) := by
      unfold bracket
      fun_prop
    exact hp.mul hw
  · simp only [ite_eq_right h]
    fun_prop

end Four

open Four in
theorem binaryFour (n : Fin 4 → ℕ) (hn : ∀ j, n j = 2) :
    ¬ GenericComplexIdentifiable n 3 := by
  rw [show n = dims from funext hn]
  exact defect (n := dims) (by decide) (fun _ => by exact Nat.zero_lt_succ _) variations 0 q sample
    zero_sum pivot_continuous sample_nonzero pivot_nonzero

end TR05
