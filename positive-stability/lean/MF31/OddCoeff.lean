module
public import MF31.Homotopy
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-! A coefficient estimate for real Hurwitz polynomials via real factorization. -/

@[expose] public section
namespace MF31.Conditional
open Polynomial FOWTCert
noncomputable section

private def block (a b : ℝ) : ℝ[X] := 1 + C a * X + C b * X^2

/-- `p` is in ascending order and `d` is its degree. -/
private structure Good (p : ℝ[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  zero : p.coeff 0 = 1
  pos : ∀ j, j ≤ d → 0 < p.coeff j
  strict : ∀ j, Even j → 0 < j → j+1 ≤ d →
    p.coeff (j+1) < p.coeff 1 * p.coeff j

private theorem Good.nn {p : ℝ[X]} {d : ℕ} (h : Good p d) (j : ℕ) : 0 ≤ p.coeff j := by
  rcases le_or_gt j d with ht|ht
  · exact (h.pos _ ht).le
  · rw [coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt ht)]

private theorem Good.weak {p : ℝ[X]} {d : ℕ} (h : Good p d) (j : ℕ) (hj : Even j) :
    p.coeff (j+1) ≤ p.coeff 1 * p.coeff j := by
  by_cases h0 : j = 0
  · simp [h0,h.zero]
  rcases le_or_gt (j+1) d with ht|ht
  · exact (h.strict j hj (Nat.pos_of_ne_zero h0) ht).le
  rw [coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt ht)]
  exact mul_nonneg (h.nn _) (h.nn _)

private theorem good_one : Good 1 0 := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro j hj; simp [show j = 0 by omega]
  · intro j _ _ hj; omega

private theorem block_mul (p : ℝ[X]) (a b : ℝ) (j : ℕ) :
    (p * block a b).coeff (j+2) =
    p.coeff (j+2) + a*p.coeff (j+1) + b*p.coeff j := by
  simp only [block, mul_add, mul_one, ← mul_assoc, coeff_add,
    coeff_mul_X, coeff_mul_X_pow, coeff_mul_C]
  ring

private theorem good_mul {p : ℝ[X]} {d k : ℕ} {a b : ℝ} (h : Good p d)
    (ha : 0 < a) (hb : k = 1 ∧ b = 0 ∨ k = 2 ∧ 0 < b) : Good (p * block a b) (d+k) := by
  have hn : 0 ≤ b := by rcases hb with ⟨_,rfl⟩|⟨_,h'⟩ <;> positivity
  have hk : k ≤ 2 := by rcases hb with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have h1 : (p * block a b).coeff 1 = p.coeff 1 + a := by
    simp only [block, mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_X_pow',
      coeff_mul_X,coeff_mul_C,h.zero]
    simp
  have h0 : (p * block a b).coeff 0 = 1 := by simp [block,h.zero]
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.deg ?_),h0,?_,?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases hb with ⟨rfl,rfl⟩|⟨rfl,_⟩
    · simp [block, coeff_X, coeff_one, show 1 ≠ i by omega, show i ≠ 0 by omega]
    · simp [block, coeff_X, coeff_one,
        show 1 ≠ i by omega, show i ≠ 0 by omega, show i ≠ 2 by omega]
  · rintro (_|_|j) hj
    · rw [h0];exact zero_lt_one
    · rw [h1]; exact add_pos_of_nonneg_of_pos (h.nn _) ha
    rw [block_mul]
    rcases le_or_gt (j+1) d with hy|hy
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (h.nn _)
        (mul_pos ha (h.pos _ hy))) (mul_nonneg hn (h.nn _))
    have hb' : 0 < b := (hb.resolve_left (fun hh => by omega)).2
    exact add_pos_of_nonneg_of_pos (add_nonneg (h.nn _) (mul_nonneg ha.le (h.nn _)))
      (mul_pos hb' (h.pos _ (by omega)))
  · intro i hi hpos hle
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by rw [Nat.even_iff] at hi; omega⟩
    have hj : Even j := by rw [Nat.even_iff] at *;omega
    rw [h1,show j+2+1 = j+1+2 by omega,block_mul,block_mul]
    have ht := mul_pos (mul_pos ha (add_pos_of_nonneg_of_pos (h.nn 1) ha))
      (h.pos (j+1) (by omega))
    have hu := mul_le_mul_of_nonneg_left (h.weak j hj) hn
    have hv := mul_nonneg (mul_nonneg ha.le hn) (h.nn j)
    linarith only [h.weak _ hi,ht,hu,hv]

private theorem quad_pos {p : ℝ[X]} (hm : p.Monic) (hs : IsHurwitz p)
    (hd : p.natDegree = 2) : 0 < p.coeff 1 ∧ 0 < p.coeff 0 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have ht := hm.coeff_natDegree
  rw [hd] at ht
  have ev (x : ℂ) : aeval x p = x^2 + p.coeff 1*x + p.coeff 0 := by
    rw [aeval_eq_sum_range,hd]
    simp [Finset.sum_range_succ,Algebra.smul_def,ht]
    ring
  have hr := hs.2 z hz
  rw [ev] at hz
  have hw : (-↑(p.coeff 1) - z).re < 0 := by
    apply hs.2
    rw [ev]
    linear_combination hz
  simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re] at hw
  have he := congrArg Complex.re hz
  simp only [sq, Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.zero_re] at he
  exact ⟨by linarith, by nlinarith [mul_pos_of_neg_of_neg hr hw]⟩

private theorem step {p : ℝ[X]} (hm : p.Monic) (hs : IsHurwitz p) (hi : Irreducible p) :
    ∃ a b : ℝ, 0 < a ∧ (p.natDegree = 1 ∧ b = 0 ∨ p.natDegree = 2 ∧ 0 < b) ∧
      p.reverse = block a b := by
  have h := hi.natDegree_pos
  have h' := hi.natDegree_le_two
  have ht := hm.coeff_natDegree
  rcases show p.natDegree = 1 ∨ p.natDegree = 2 by omega with hd|hd
  · have hz := hs.2 (-(p.coeff 0 : ℂ)) (by
      conv_lhs => rhs;rw [hm.eq_X_add_C hd]
      simp)
    refine ⟨p.coeff 0,0,by simpa using hz,.inl ⟨hd,rfl⟩,?_⟩
    ext i
    rcases show i = 0 ∨ i = 1 ∨ 1 < i by omega with rfl|rfl|hh
    · simp [coeff_zero_reverse,show p.leadingCoeff = 1 from hm,block]
    · rw [coeff_reverse,hd,revAt_le le_rfl]
      simp [block,coeff_one]
    · rw [coeff_eq_zero_of_natDegree_lt (p.reverse_natDegree_le.trans_lt (by omega))]
      simp [block,coeff_X,coeff_one,show i ≠ 0 by omega,show 1 ≠ i by omega]
  obtain ⟨ha,hb⟩ := quad_pos hm hs hd
  refine ⟨p.coeff 1,p.coeff 0,ha,.inr ⟨hd,hb⟩,?_⟩
  ext i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ 2 < i by omega with rfl|rfl|rfl|hh
  · simp [coeff_zero_reverse,show p.leadingCoeff = 1 from hm,block]
  · rw [coeff_reverse,hd,revAt_le (by decide : 1 ≤ 2)]
    simp [block,coeff_one]
  · rw [coeff_reverse,hd,revAt_le le_rfl]
    simp [block,coeff_one]
  · rw [coeff_eq_zero_of_natDegree_lt (p.reverse_natDegree_le.trans_lt (by omega))]
    simp [block,coeff_X,coeff_one,show i ≠ 0 by omega,show 1 ≠ i by omega,show i ≠ 2 by omega]

private theorem good_hurwitz (p : ℝ[X]) (hm : p.Monic) (hs : IsHurwitz p) :
    Good p.reverse p.natDegree := by
  by_cases hd : p.natDegree = 0
  · have ht := hm.coeff_natDegree
    rw [hd] at ht
    have he : p = 1 := by rw [eq_C_of_natDegree_eq_zero hd,ht,map_one]
    have hr : reverse (1 : ℝ[X]) = 1 := by simpa using (reverse_C (1 : ℝ))
    simpa [he,hr] using good_one
  obtain ⟨q,hq,hi,r,hp⟩ := exists_monic_irreducible_factor p
    (fun hu => hd (natDegree_eq_zero_of_isUnit hu))
  subst p
  have hr := hq.of_mul_monic_left hm
  have hqr : IsHurwitz q := ⟨hq.ne_zero,fun z hz => hs.2 z (by rw [map_mul,hz,zero_mul])⟩
  have hrr : IsHurwitz r := ⟨hr.ne_zero,fun z hz => hs.2 z (by rw [map_mul,hz,mul_zero])⟩
  obtain ⟨a,b,ha,hb,he⟩ := step hq hqr hi
  rw [mul_comm,reverse_mul_of_domain,natDegree_mul hr.ne_zero hq.ne_zero,he]
  exact good_mul (good_hurwitz r hr hrr) ha hb
termination_by p.natDegree
decreasing_by
  rw [hp,natDegree_mul hq.ne_zero hr.ne_zero]
  have := hi.natDegree_pos
  omega

theorem odd_coeff_bound (p : ℝ[X]) (hm : p.Monic) (hs : IsHurwitz p) (j : ℕ)
    (he : Even j) (hp : 0 < j) (hl : j+1 ≤ p.natDegree) :
    p.coeff (p.natDegree-(j+1)) < p.coeff (p.natDegree-1)*p.coeff (p.natDegree-j) := by
  have h := (good_hurwitz p hm hs).strict j he hp hl
  rwa [coeff_reverse,coeff_reverse,coeff_reverse,revAt_le hl,revAt_le (by omega : 1 ≤ p.natDegree),
    revAt_le (by omega : j ≤ p.natDegree)] at h

end
end MF31.Conditional
