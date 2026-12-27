module
public import Transfer.LineEquality
public import Transfer.LineQuadratic

/-!
Eliminate one real quantifier. The dispatch uses degrees determined *after*
specialization. It prunes constant polynomials, handles affine families by
determinants and singleton quadratics by a discriminant, and exploits any
equality imposed on all accepting sign vectors. The general case uses
Tarski queries on a product and its derivative.
-/
@[expose] public section
namespace MF25.QE
open Polynomial SignType
variable {σ : Type} {n : ℕ}

namespace Line

variable (query : U σ → U σ → Tree σ ℤ)
variable (hquery : ∀ v p q, Tree.eval v (query p q) =
  Polynomial.tarskiQuery (U.eval v p) (U.eval v q))

def solve : {m : ℕ} → (Fin m → U σ) → (Fin m → ℕ × SignType) →
    ((Fin m → SignType) → Bool) → Tree σ Bool
  | 0, _, _, g => pure (g Fin.elim0)
  | m+1, Q, h, g =>
    if hc : ∃ i, (h i).1 = 0 then
      let i := Fin.find _ hc
      solve (m := m) (fun j => Q (i.succAbove j)) (fun j => h (i.succAbove j))
        (restrict i (h i).2 g)
    else if ∀ i, (h i).1 = 1 then
      affine Q h g
    else if m = 0 ∧ (h 0).1 = 2 then
      quadratic (Q 0) (h 0).2 (fun s => g (fun _ => s))
    else if ∀ s, g s ≠ true then
      pure false
    else if hl : ∃ i, (h i).1 = 1 ∧ ∀ s, g s = true → s i = 0 then
      linearEquality Q h (Fin.find _ hl) g
    else if he : ∃ i, ∀ s, g s = true → s i = 0 then
      let i := Fin.find _ he
      root query (Q i) (fun j => Q (i.succAbove j)) (restrict i 0 g)
    else
      generalLine query Q h g

include hquery in
theorem eval_solve (v : σ → ℝ) (Q : Fin n → U σ) (g : (Fin n → SignType) → Bool) :
    Tree.eval v (solve query Q (heads fun i => U.eval v (Q i)) g) = true ↔
      ∃ x : ℝ, g (fun i => sign ((U.eval v (Q i)).eval x)) = true := by
  induction n with
  | zero =>
    have eq (x : ℝ) : (fun i => sign ((U.eval v (Q i)).eval x)) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    simp [solve,eq]
  | succ n ih =>
    rw [solve]
    split
    · rename_i hc
      let i := Fin.find _ hc
      have hi : (U.eval v (Q i)).natDegree = 0 := Fin.find_spec hc
      refine (ih (fun j => Q (i.succAbove j)) (restrict i (sign (U.eval v (Q i)).leadingCoeff) g)).trans ?_
      apply exists_congr
      intro x
      refine iff_of_eq (congrArg (fun b : Bool => b = true) (restrict_eq i g
        (fun j => sign ((U.eval v (Q j)).eval x)) ?_))
      rw [eq_C_of_natDegree_eq_zero hi,leadingCoeff_C,eval_C]
    rename_i hc
    split
    · rename_i ha
      exact eval_affine v Q ha g
    split
    · rename_i hq
      obtain ⟨rfl,hq⟩ := hq
      have he (x : ℝ) : (fun i => sign ((U.eval v (Q i)).eval x)) =
          (fun _ => sign ((U.eval v (Q 0)).eval x)) := by
        funext i
        rw [Fin.eq_zero i]
      simp only [he]
      exact eval_quadratic v (Q 0) hq (fun s => g fun _ => s)
    split
    · rename_i hf
      exact iff_of_false (by simp) (by rintro ⟨x,hx⟩; exact hf _ hx)
    split
    · rename_i hl
      exact eval_linearEquality v Q (Fin.find _ hl) g (Fin.find_spec hl).1 (Fin.find_spec hl).2
    split
    · rename_i h
      exact eval_forced query hquery v Q (Fin.find _ h) g
        (fun hz => hc ⟨_,hz⟩) (Fin.find_spec h)
    exact eval_generalLine query hquery v Q g

end Line

/-- Symbolic decision tree eliminating one real existential quantifier. -/
def line (query : U σ → U σ → Tree σ ℤ) (Q : Fin n → U σ)
    (g : (Fin n → SignType) → Bool) : Tree σ Bool := do
  let h ← Line.table (fun i => U.degreeSign (Q i))
  Line.solve query Q h g

theorem eval_line (query : U σ → U σ → Tree σ ℤ)
    (hquery : ∀ v p q, Tree.eval v (query p q) =
      Polynomial.tarskiQuery (U.eval v p) (U.eval v q))
    (v : σ → ℝ) (Q : Fin n → U σ) (g : (Fin n → SignType) → Bool) :
    Tree.eval v (line query Q g) = true ↔
      ∃ x : ℝ, g (fun i => sign ((U.eval v (Q i)).eval x)) = true := by
  simp only [line,Tree.eval_mbind,Line.eval_table,U.eval_degreeSign]
  exact Line.eval_solve query hquery v Q g

#print axioms MF25.QE.eval_line
end MF25.QE
