module
public import RA18.AnglePair
public import Mathlib.Tactic.FinCases
@[expose] public section

/-! A positive definite principal pair under a trace and quadratic
spectral constraint. -/
noncomputable section
open Matrix Finset
namespace RA18.Angle

theorem scalar {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hb : 4*(1-t)*(2+(1-t)+s) ≤ (1+s)*(1+(1-t)+s)^2) :
    1 - 2*t + 15/16 * (t^2-s^2) ≤ 0 := by
  let u := 1-t-s
  let v := t-s
  have hv : 0 ≤ v := sub_nonneg.mpr hst
  have hv1 : v ≤ 1 := by unfold v; linarith
  have hh : u*(4-v)^2 ≤ (3-v)*v^2 := by
    unfold u v
    linarith only [hb]
  have hv2 : 9*(3-v) ≤ 2*(4-v)^2 := by
    nlinarith only [sq_nonneg (1-v),hv1]
  have hu : u*9 ≤ 2*v^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (by linarith : 0 < 4-v))
    linarith only [hh,mul_le_mul_of_nonneg_right hv2 (sq_nonneg v)]
  have hw : 2*v*(16-15*v) ≤ 9 := by nlinarith only [sq_nonneg (15*v-8)]
  have hz : u*(16-15*v) ≤ v := by
    linarith only [mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 16-15*v),
      mul_le_mul_of_nonneg_right hw hv]
  unfold u v at hz
  linarith only [hz]

variable {ι : Type*} [Fintype ι] {x y : ι → ℝ} {N : Matrix ι ι ℝ}

theorem size_le_trace (hn : N.PosSemidef) : size N ≤ N.trace := by
  have he : 0 ≤ N.trace := sum_nonneg fun i _ => hn.diag_nonneg
  rcases (size_nn N).eq_or_lt with hz|hp
  · exact hz.symm.trans_le he
  apply le_of_mul_le_mul_left _ hp
  rw [← sq,size_sq,trace,Finset.mul_sum]
  exact sum_le_sum fun i _ => row_bound hn i

omit [Fintype ι] in
/-- Two entries specifying a positive principal minor determine a
positive definite principal block, including the singleton exclusions. -/
theorem block (M : Matrix ι ι ℝ) (hm : M.IsHermitian) (i j : ι)
    (h : (M i j)^2 < max (M i i) 0 * max (M j j) 0) :
    ∃ e : Fin 2 ↪ ι, (M.submatrix e e).PosDef := by
  have hi : 0 < M i i := by
    by_contra! hn
    rw [max_eq_right hn,zero_mul] at h
    exact (sq_nonneg _).not_gt h
  have hj : 0 < M j j := by
    by_contra! hn
    rw [max_eq_right hn,mul_zero] at h
    exact (sq_nonneg _).not_gt h
  rw [max_eq_left hi.le,max_eq_left hj.le] at h
  have hij : i ≠ j := by
    intro h'
    subst j
    linarith
  let e : Fin 2 ↪ ι := ⟨![i,j],by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp_all⟩
  refine ⟨e,PosDef.of_dotProduct_mulVec_pos (hm.submatrix e) ?_⟩
  intro w hw
  have hji : M j i = M i j := by simpa using hm.apply i j
  have hg : 0 < (M i i * w 0 + M i j * w 1)^2 +
      (M i i * M j j - M i j ^ 2)*(w 1)^2 := by
    by_cases hz : w 1 = 0
    · have hn : w 0 ≠ 0 := by
        intro hw0
        apply hw
        ext a
        fin_cases a
        · exact hw0
        · exact hz
      rw [hz]; simp only [mul_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow]
      exact sq_pos_of_ne_zero (mul_ne_zero hi.ne' hn)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero hz))
  apply pos_of_mul_pos_right _ hi.le
  simp only [dotProduct,mulVec,star_trivial,Fin.sum_univ_two,submatrix_apply]
  change 0 < M i i * (w 0 * (M i i * w 0 + M i j * w 1) +
    w 1 * (M j i * w 0 + M j j * w 1))
  rw [hji]
  linarith only [hg]

theorem Data.strong (h : Data x y N) (ht : N.trace ≤ 1)
    (hb : let a := 1-N.trace
          let s := size N
          (1+s)*(1+a+s)^2 < 4*a*(2+a+s)) :
    ∃ e : Fin 2 ↪ ι, ((plane x y - N).submatrix e e).PosDef := by
  by_contra hnot
  apply hb.not_ge
  apply h.necessary ht
  intro i j
  by_contra! hbad
  have hp : (plane x y).IsHermitian := by
    have aux (v : ι → ℝ) : (vecMulVec v v).IsHermitian := by
      simpa using (posSemidef_vecMulVec_self_star v).isHermitian
    exact (aux x).add (aux y)
  exact hnot (block _ (hp.sub h.neg.isHermitian) _ _ hbad)

theorem pair (x y : ι → ℝ) (N : Matrix ι ι ℝ)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (ho : x ⬝ᵥ y = 0)
    (hn : N.PosSemidef) (hx0 : N *ᵥ x = 0) (hy0 : N *ᵥ y = 0)
    (ht : N.trace ≤ 1)
    (hb : 0 < 1-2*N.trace + 15/16*(N.trace^2 - ∑ i, ∑ j, N i j ^ 2)) :
    ∃ e : Fin 2 ↪ ι, ((plane x y - N).submatrix e e).PosDef := by
  have h : Data x y N := ⟨hx,hy,ho,hn,hx0,hy0⟩
  apply h.strong ht
  apply lt_of_not_ge
  intro hh
  rw [← size_sq] at hb
  exact hb.not_ge (scalar (size_nn N) (size_le_trace hn) ht hh)

#print axioms Data.strong
#print axioms pair
end RA18.Angle
