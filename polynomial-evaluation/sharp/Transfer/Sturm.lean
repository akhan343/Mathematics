module
public import Transfer.SturmAlgebra
public import Transfer.Coeff

/-! # Symbolic Tarski queries

A branch selects the true degree of each specialized divisor.
The recursive call operates on both arguments scaled by the same
strictly positive factor. The fuel bounds successive divisor degrees.
-/
@[expose] public section
namespace MF25.QE
open Polynomial SignType
variable {σ : Type}
namespace Sturm

def xp : ℕ → U σ
  | 0 => 1
  | i+1 => xp i * U.X

theorem eval_xp (v : σ → ℝ) (i : ℕ) : U.eval v (xp i) = X ^ i := by
  induction i with
  | zero => simp [xp]
  | succ i ih => simp [xp,ih,pow_succ]

def cancel (p q : U σ) (d i : ℕ) : U σ :=
  U.C (q.coeff d) * (U.C (q.coeff d) * p -
    U.C (p.coeff (d+i)) * (q * xp i))

theorem eval_cancel (v : σ → ℝ) (p q : U σ) (i : ℕ) :
    U.eval v (cancel p q (U.eval v q).natDegree i) =
      eliminate (U.eval v p) (U.eval v q) i := by
  simp [cancel,eval_xp,U.eval_coeff,coeff_natDegree,eliminate]

/-- Given a dividend of degree below d+n and divisor of degree d,
return a positive scale and that scale times the remainder. -/
def reduce (p q : U σ) (d : ℕ) (n : ℕ) : E σ × U σ :=
  match n with
  | 0 => (1,p)
  | i+1 =>
    let r := reduce (cancel p q d i) q d i
    (r.1 * (q.coeff d * q.coeff d),r.2)

theorem eval_reduce (v : σ → ℝ) (p q : U σ) (d n : ℕ)
    (hq : U.eval v q ≠ 0) (hd : d = (U.eval v q).natDegree)
    (hp : (U.eval v p).degree < ↑(d+n)) :
    0 < E.eval v (reduce p q d n).1 ∧
    U.eval v (reduce p q d n).2 =
      C (E.eval v (reduce p q d n).1) * (U.eval v p % U.eval v q) := by
  subst d
  induction n generalizing p with
  | zero =>
    rw [Nat.add_zero,← degree_eq_natDegree hq] at hp
    simp [reduce,(mod_eq_self_iff hq).mpr hp]
  | succ i ih =>
    have h := ih (cancel p q (U.eval v q).natDegree i)
      (by rw [eval_cancel]; exact eliminate_degree _ _ _ hq hp)
    rw [reduce]
    simp only [E.eval_mul,U.eval_coeff,coeff_natDegree]
    refine ⟨mul_pos h.1 (mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hq)),?_⟩
    rw [h.2,eval_cancel,eliminate_mod _ _ _ hq]
    simp only [map_mul,mul_assoc]

/-- Record degrees and leading signs along a signed remainder sequence. -/
def chain : ℕ → U σ → U σ → Tree σ (List Entry)
  | 0, _, _ => pure []
  | n+1, p, q => do
    let a ← p.degreeSign
    if a.2 = 0 then return []
    let b ← q.degreeSign
    if b.2 = 0 then return [a]
    let r := reduce (-p) q b.1 (a.1+1-b.1)
    let tail ← chain n (U.C r.1 * q) r.2
    return a :: tail

theorem eval_chain (v : σ → ℝ) (n : ℕ) (p q : U σ)
    (hn : 0 < n) (fuel : U.eval v q ≠ 0 → (U.eval v q).natDegree + 2 ≤ n) :
    Tree.eval v (chain n p q) = (sturmSeq (U.eval v p) (U.eval v q)).map entry := by
  induction n generalizing p q with
  | zero => omega
  | succ n ih =>
    rw [chain,Tree.eval_mbind,U.eval_degreeSign]
    simp only [sign_eq_zero_iff,leadingCoeff_eq_zero]
    by_cases hp : U.eval v p = 0
    · simp [hp]
    rw [ite_eq_right hp,Tree.eval_mbind,U.eval_degreeSign]
    simp only [sign_eq_zero_iff,leadingCoeff_eq_zero]
    by_cases hq : U.eval v q = 0
    · simp [hq,hp,entry]
    rw [ite_eq_right hq]
    let d := (U.eval v q).natDegree
    let k := (U.eval v p).natDegree + 1 - d
    let r := reduce (-p) q d k
    have deg : (U.eval v (-p)).degree < ↑(d+k) := by
      rw [U.eval_neg,degree_neg]
      apply lt_of_le_of_lt degree_le_natDegree
      exact_mod_cast (show (U.eval v p).natDegree < d+k by unfold k; omega)
    obtain ⟨ha,hr⟩ := eval_reduce v (-p) q d k hq rfl deg
    change 0 < E.eval v r.1 at ha
    change U.eval v r.2 = C (E.eval v r.1) * _ at hr
    rw [U.eval_neg] at hr
    have fn := fuel hq
    have smaller : U.eval v r.2 ≠ 0 → (U.eval v r.2).natDegree + 2 ≤ n := by
      rw [hr, natDegree_C_mul ha.ne']
      intro h
      have nz : - U.eval v p % U.eval v q ≠ 0 := right_ne_zero_of_mul h
      have hlt := natDegree_lt_natDegree nz (degree_mod_lt _ hq)
      omega
    rw [Tree.eval_mbind,Tree.eval_pure,ih (U.C r.1 * q) r.2 (by omega) smaller,
      U.eval_mul,U.eval,hr,sturm_scale ha,sturmSeq_cons hp,List.map_cons]
    rfl

end Sturm

/-- Executable Tarski query as a finite sign decision tree over integer
polynomial expressions in the remaining variables. -/
def query (p q : U σ) : Tree σ ℤ :=
  let b := q * p.deriv
  Sturm.variation <$> Sturm.chain (b.bound+2) p b

@[simp] theorem eval_query (v : σ → ℝ) (p q : U σ) :
    Tree.eval v (query p q) = Polynomial.tarskiQuery (U.eval v p) (U.eval v q) := by
  rw [query, Tree.eval_map, Sturm.eval_chain _ _ _ _ (by omega)
    (fun _ => Nat.add_le_add_right (U.le_bound _ _) _), U.eval_mul,U.eval]
  exact Sturm.sturm_query _ _

#print axioms MF25.QE.eval_query
end MF25.QE
