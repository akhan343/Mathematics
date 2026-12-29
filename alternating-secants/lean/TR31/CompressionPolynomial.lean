module

public import TR31.JacobianRank
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Finsupp.Option
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic

/-! Truncating coefficients in the proof of the linear flattening bound. -/
@[expose] public section
noncomputable section
namespace TR31.Compression
open MvPolynomial Matrix

variable {q k b p : ℕ} {K : Type} [Field K]
abbrev Pol (q : ℕ) (K : Type) [Field K] := MvPolynomial (Fin q) K

/-- All terms of degree strictly below k vanish. -/
def OrderAtLeast (k : ℕ) (f : Pol q K) :=
  ∀ d, Finsupp.degree d < k → f.coeff d = 0

theorem OrderAtLeast.mul {f g : Pol q K} (hf : OrderAtLeast k f)
    (hg : OrderAtLeast b g) : OrderAtLeast (k+b) (f*g) := by
  intro d hd
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hs : ij.1 + ij.2 = d := by simpa using hij
  have ht := congrArg Finsupp.degree hs
  rw [map_add] at ht
  by_cases h : Finsupp.degree ij.1 < k
  · rw [hf _ h, zero_mul]
  · rw [hg _ (by omega),mul_zero]

theorem OrderAtLeast.mul_left {f : Pol q K} (hf : OrderAtLeast k f) (g : Pol q K) :
    OrderAtLeast k (g*f) := by
  simpa only [zero_add] using (show OrderAtLeast 0 g by intros _ h; omega).mul hf

theorem OrderAtLeast.sum {ι : Type} [Fintype ι] {f : ι → Pol q K}
    (hf : ∀ i, OrderAtLeast k (f i)) : OrderAtLeast k (∑ i, f i) := by
  intro d hd
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => hf i d hd

/-- A polynomial with nonzero constant term can be cancelled in a truncated
coefficient identity. -/
theorem OrderAtLeast.cancel {f g : Pol q K} (h : OrderAtLeast k (f*g))
    (hf : constantCoeff f ≠ 0) : OrderAtLeast k g := by
  intro d
  induction d using WellFounded.induction (measure Finsupp.degree).wf with
  | h d ih =>
    intro hd
    have hz := h d hd
    rw [coeff_mul,Finset.sum_eq_single_of_mem (0,d) (by simp)] at hz
    · exact (mul_eq_zero.mp hz).resolve_left hf
    · intro ij hij hne
      have hs : ij.1 + ij.2 = d := by simpa using hij
      have hn : Finsupp.degree ij.1 ≠ 0 := by
        intro hz
        have h0 := (Finsupp.degree_eq_zero_iff _).mp hz
        rw [h0,zero_add] at hs
        exact hne (Prod.ext h0 hs)
      have ht := congrArg Finsupp.degree hs
      rw [map_add] at ht
      have hlt : Finsupp.degree ij.2 < Finsupp.degree d := by omega
      rw [ih ij.2 hlt (hlt.trans hd),mul_zero]

theorem OrderAtLeast.eq_zero {f : Pol q K} (hf : OrderAtLeast k f)
    (hd : f.totalDegree < k) : f = 0 := by
  apply MvPolynomial.ext
  intro d
  change f.coeff d = 0
  by_contra hn
  exact hn (hf d ((le_totalDegree (mem_support_iff.mpr hn)).trans_lt hd))

/-- Exponents of degree at most k, padded with one slack exponent so that
the total is exactly k. -/
abbrev Terms (q k : ℕ) :=
  ↥((Finset.univ : Finset (Option (Fin q))).finsuppAntidiag k)

lemma card_terms (q k : ℕ) : Fintype.card (Terms q k) = (q+k).choose k := by
  simp [Terms,Finset.card_finsuppAntidiag_nat_eq_choose,
    show q+1+k-1 = q+k by omega]

lemma covers_terms (d : Fin q →₀ ℕ) (hd : Finsupp.degree d ≤ k) :
    ∃ a : Terms q k, a.val.some = d := by
  refine ⟨⟨d.optionElim (k - Finsupp.degree d),?_⟩,Finsupp.some_optionElim _ _⟩
  rw [Finset.mem_finsuppAntidiag']
  refine ⟨?_,Finset.subset_univ _⟩
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_option]
  simp only [Finsupp.optionElim_apply_none,Finsupp.optionElim_apply_some]
  have he : ∑ i, d i = Finsupp.degree d :=
    (Finsupp.sum_fintype d (fun _ x => x) (fun _ => rfl)).symm
  omega

end TR31.Compression
