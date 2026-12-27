module
public import Transfer.Merge

/-! Passing product constructions to real fixed-degree closure. -/
@[expose] public noncomputable section
namespace MF25
open Polynomial
namespace Merge
variable {m n r s : ℕ}
def make (y : Vec r) : ℝ[X] := ∑ i, C (y i) * X^(i:ℕ)

theorem row (y : Vec r) (i : Fin (r+1)) : (make y).coeff i = y i := by
  rw [make,finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [show (i:ℕ) ≠ j by exact fun e => hj (Fin.ext e.symm)]
  · simp

theorem bound (y : Vec r) : (make y).degree ≤ (r : WithBot ℕ) := by
  apply (degree_sum_le _ _).trans
  apply Finset.sup_le
  intro i _
  exact (degree_C_mul_X_pow_le _ _).trans (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ i.isLt))

theorem exact_degree {y : Vec r} (hy : y (Fin.last r) ≠ 0) :
    (make y).degree = (r : WithBot ℕ) := by
  rw [← row y (Fin.last r)] at hy
  exact degree_eq_of_le_of_coeff_ne_zero (bound y) hy

def vec (r : ℕ) (p : ℝ[X]) : Vec r := fun i => p.coeff i

theorem recover (p : ℝ[X]) (h : p.degree = (r : WithBot ℕ)) : make (vec r p) = p := by
  ext i
  by_cases le : i < r+1
  · exact row _ ⟨i,le⟩
  have gt : (r : WithBot ℕ) < (i : WithBot ℕ) := by exact_mod_cast (show r < i by omega)
  rw [coeff_eq_zero_of_degree_lt ((bound _).trans_lt gt),
    coeff_eq_zero_of_degree_lt (h.le.trans_lt gt)]

def blend (c : ℝ) (a : Vec r × Vec s) : Vec (r+s) := vec _ (make a.1 * make a.2 + C c)

theorem cont_make (i : ℕ) : Continuous (fun y : Vec r => (make y).coeff i) := by
  simp only [make,finsetSum_coeff,coeff_C_mul_X_pow]
  apply continuous_finsetSum
  intro j _
  split <;> fun_prop

theorem cont_blend (c : ℝ) : Continuous (blend (r:=r) (s:=s) c) := by
  refine continuous_pi fun i => ?_
  simp only [blend,vec,coeff_add,coeff_mul]
  refine Continuous.add (continuous_finsetSum _ (fun j _ => ?_)) continuous_const
  exact ((cont_make _).comp continuous_fst).mul ((cont_make _).comp continuous_snd)

theorem blend_mem (c : ℝ) (pos : 0 < r+s) :
    Set.MapsTo (blend c) ((outputs (m+1) r) ×ˢ (outputs (n+1) s))
      (outputs (m+1+(n+1)) (r+s)) := by
  rintro ⟨x,y⟩ ⟨⟨f,hf,df,hx⟩,⟨g,hg,dg,hy⟩⟩
  have e : (f*g).degree = ((r+s:ℕ) : WithBot ℕ) := by
    rw [degree_mul,df,dg,Nat.cast_add]
  refine ⟨_,product hf hg c,?_,?_⟩
  · have lt : (C c).degree < (f*g).degree := by
      rw [e]
      exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr pos)
    rw [degree_add_eq_left_of_degree_lt lt,e]
  · have a : vec r f = x := funext hx
    have b : vec s g = y := funext hy
    simp [blend,← a,← b,recover _ df,recover _ dg,vec]

end Merge
open Merge

theorem Covered.add {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Covered m r) (b : Covered n s) : Covered (m+n) (r+s) := by
  cases m with | zero => omega | succ m =>
  cases n with | zero => omega | succ n =>
  by_cases pos : 0 < r+s
  · intro y hy
    have hd := exact_degree hy
    obtain ⟨f,g,df,dg,e⟩ := decompose hd pos
    let c := (make y).coeff 0
    have hc : (vec r f,vec s g) ∈ closure ((outputs (m+1) r) ×ˢ (outputs (n+1) s)) := by
      rw [closure_prod_eq]
      exact ⟨a _ (coeff_ne_zero_of_eq_degree df),b _ (coeff_ne_zero_of_eq_degree dg)⟩
    have hx : blend c (vec r f,vec s g) = y := by
      change vec _ (make (vec r f) * make (vec s g) + C ((make y).coeff 0)) = _
      rw [recover f df,recover g dg,← e]
      exact funext (row y)
    exact closure_mono (blend_mem c pos).image_subset
      (image_closure_subset_closure_image (cont_blend c) ⟨_,hc,hx⟩)
  rw [Nat.eq_zero_of_not_pos pos]
  exact coveredZero _

/-- Both budgets must be positive, since d(0) is one. -/
theorem superadditive {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    d m + d n ≤ d (m+n) :=
  (maximum _).2 (Covered.add hm hn (maximum m).1 (maximum n).1)

#print axioms MF25.Covered.add
#print axioms MF25.superadditive
end MF25
