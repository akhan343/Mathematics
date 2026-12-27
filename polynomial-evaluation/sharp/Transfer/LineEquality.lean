module
public import Transfer.LineAffine

/-!
Shortcuts for equality constraints. A forced affine equation determines a
unique point. A higher-degree equation restricts the search to its own roots.
-/
@[expose] public section
namespace MF25.QE.Line
open Polynomial SignType
variable {σ : Type} {n : ℕ}

def epow (a : E σ) : ℕ → E σ
  | 0 => 1
  | k+1 => epow a k * a

@[simp] theorem eval_epow (v : σ → ℝ) (a : E σ) (d : ℕ) :
    E.eval v (epow a d) = E.eval v a ^ d := by
  induction d with
  | zero => simp [epow]
  | succ k ih => rw [epow,E.eval_mul,ih,pow_succ]

/-- Evaluate q at the root of p, clearing by the positive denominator a^(2d). -/
def substitute (p q : U σ) (d : ℕ) : E σ :=
  E.sum (fun k => q.coeff k * epow (-p.coeff 0) k * epow (p.coeff 1) (2*d-k)) (d+1)

theorem eval_substitute (v : σ → ℝ) (p q : U σ) (h : (U.eval v p).natDegree = 1) :
    sign (E.eval v (substitute p q (U.eval v q).natDegree)) =
      sign ((U.eval v q).eval (crossing (U.eval v p))) := by
  let d := (U.eval v q).natDegree
  let a := (U.eval v p).coeff 1
  have hn : a ≠ 0 := slope_ne h
  have H : E.eval v (substitute p q d) = a^(2*d) * (U.eval v q).eval (crossing (U.eval v p)) := by
    simp only [substitute,E.eval_sum,E.eval_mul,E.eval_neg,eval_epow,U.eval_coeff]
    rw [eval_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [pow_sub₀ a hn (show k ≤ 2*d by omega),crossing,div_pow,div_eq_mul_inv]
    unfold a
    ring
  rw [H,sign_mul,sign_pos ((even_two_mul d).pow_pos hn),one_mul]

def linearEquality (Q : Fin n → U σ) (h : Fin n → ℕ × SignType) (i : Fin n)
    (g : (Fin n → SignType) → Bool) : Tree σ Bool := do
  let s ← table (fun j => Tree.branch (substitute (Q i) (Q j) (h j).1) Tree.leaf)
  pure (g s)

theorem eval_linearEquality (v : σ → ℝ) (Q : Fin n → U σ) (i : Fin n)
    (g : (Fin n → SignType) → Bool) (h : (U.eval v (Q i)).natDegree = 1)
    (hg : ∀ s, g s = true → s i = 0) :
    Tree.eval v (linearEquality Q (heads fun j => U.eval v (Q j)) i g) = true ↔
      ∃ x : ℝ, g (fun j => sign ((U.eval v (Q j)).eval x)) = true := by
  simp only [linearEquality,Tree.eval_mbind,Tree.eval_pure,eval_table,heads,Tree.eval,
    eval_substitute _ _ _ h]
  constructor
  · exact fun h' => ⟨_,h'⟩
  · rintro ⟨x,hx⟩
    have hz := sign_eq_zero_iff.mp (hg (fun j => sign ((U.eval v (Q j)).eval x)) hx)
    rw [linear_eval h] at hz
    have he : x = crossing (U.eval v (Q i)) := by
      rw [crossing,eq_div_iff (slope_ne h),mul_comm]
      exact eq_neg_of_add_eq_zero_left hz
    rwa [← he]

/-- Insert a fixed sign at one position in a truth table. -/
def restrict (i : Fin (n+1)) (z : SignType) (g : (Fin (n+1) → SignType) → Bool) :
    (Fin n → SignType) → Bool := fun s => g (i.insertNth (α := fun _ => SignType) z s)

theorem restrict_eq (i : Fin (n+1)) (g : (Fin (n+1) → SignType) → Bool)
    {z : SignType} (s : Fin (n+1) → SignType) (hz : z = s i) :
    restrict i z g (fun j => s (i.succAbove j)) = g s := by
  apply congrArg g
  exact Fin.insertNth_eq_iff.mpr ⟨hz,rfl⟩

variable (query : U σ → U σ → Tree σ ℤ)
variable (hquery : ∀ v p q, Tree.eval v (query p q) =
  Polynomial.tarskiQuery (U.eval v p) (U.eval v q))

include hquery in
theorem eval_forced (v : σ → ℝ) (Q : Fin (n+1) → U σ) (i : Fin (n+1))
    (g : (Fin (n+1) → SignType) → Bool) (h : (U.eval v (Q i)).natDegree ≠ 0)
    (hg : ∀ s, g s = true → s i = 0) :
    Tree.eval v (root query (Q i) (fun j => Q (i.succAbove j)) (restrict i 0 g)) = true ↔
      ∃ x : ℝ, g (fun j => sign ((U.eval v (Q j)).eval x)) = true := by
  have hp : U.eval v (Q i) ≠ 0 := fun hz => h (by rw [hz,natDegree_zero])
  rw [eval_root query hquery]
  simp only [Multiset.mem_toFinset,mem_roots hp,IsRoot.def]
  apply exists_congr
  intro x
  let s := fun j => sign ((U.eval v (Q j)).eval x)
  constructor
  · rintro ⟨hz,he⟩
    exact (restrict_eq i g s (sign_eq_zero_iff.mpr hz).symm) ▸ he
  · intro hx
    have hz := hg s hx
    exact ⟨sign_eq_zero_iff.mp hz,(restrict_eq i g s hz.symm).trans hx⟩

end MF25.QE.Line
