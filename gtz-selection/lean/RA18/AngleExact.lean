module
public import RA18.AngleProjection
@[expose] public section

/-! Selection of a principal pair against both a nonnegative diagonal
and a negative part on the orthogonal complement. -/
noncomputable section
open Matrix Finset
namespace RA18.Angle
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {x y : ι → ℝ} {N : Matrix ι ι ℝ} {L : ℝ}

def excess (x y : ι → ℝ) (N : Matrix ι ι ℝ) (d : ι → ℝ) (i : ι) :=
  max (plane x y i i - N i i - d i) 0

theorem Data.shifted (h : Data x y N) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hL0 : 0 ≤ L) (hL : ∀ v, v ⬝ᵥ N *ᵥ v ≤ L * (v ⬝ᵥ v))
    (ht : 1 ≤ ∑ i, excess x y N d i)
    (hs : 1 + size N ^ 2 + 2*L < (∑ i, excess x y N d i)^2) :
    ∃ e : Fin 2 ↪ ι, ((plane x y - N - diagonal d).submatrix e e).PosDef := by
  have hp : (plane x y).IsHermitian := by
    have aux (v : ι → ℝ) : (vecMulVec v v).IsHermitian := by
      simpa using (posSemidef_vecMulVec_self_star v).isHermitian
    exact (aux x).add (aux y)
  have hg (i) : excess x y N d i ≤ plane x y i i := by
    rw [excess,max_le_iff]
    exact ⟨(sub_le_self _ (hd i)).trans (sub_le_self _ (show 0 ≤ N i i from h.neg.diag_nonneg)),
      by rw [plane_apply,← sq,← sq]; positivity⟩
  by_contra hn
  apply hs.not_ge
  refine Circle.aggregate h hL0 hL _ (fun _ => le_max_right _ _) hg ht ?_
  intro i j hij
  by_contra! hbad
  apply hn
  apply block _ ((hp.sub h.neg.isHermitian).sub (isHermitian_diagonal d)) i j
  simpa only [Matrix.sub_apply,diagonal_apply_ne _ hij,sub_zero,diagonal_apply,ite_true,
    excess] using hbad

theorem Data.linear (h : Data x y N) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (ht : N.trace + size N + ∑ i, d i < 1) :
    ∃ e : Fin 2 ↪ ι, ((plane x y - N - diagonal d).submatrix e e).PosDef := by
  have hb : 1 + size N < ∑ i, excess x y N d i := by
    refine lt_of_lt_of_le ?_ (sum_le_sum fun i _ => le_max_left
      (plane x y i i - N i i - d i) 0)
    rw [sum_sub_distrib,sum_sub_distrib,Circle.diagonal h]
    simp only [trace,diag_apply] at ht
    linarith
  have hs := size_nn N
  exact h.shifted d hd hs (ray N) (by linarith)
    (by nlinarith only [hb,hs])

theorem Data.simple (h : Data x y N)
    (ht : N.trace + size N < 1) :
    ∃ e : Fin 2 ↪ ι, ((plane x y - N).submatrix e e).PosDef := by
  simpa using h.linear (fun _ => 0) (fun _ => le_rfl) (by simpa)

#print axioms Data.shifted
#print axioms Data.linear
#print axioms Data.simple
end RA18.Angle
