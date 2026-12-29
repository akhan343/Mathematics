module
public import FR09.Family

/-!
# The known odd prime-power cases of FR-09

For order 3 modulo 4 we use a Renes–Strohmer signature followed by
Fallon–Iverson doubling. For order 1 modulo 4 we use the real conference
graph construction of Iverson–Jasper–Mixon, arXiv:2410.17379, Theorem 8.
-/
@[expose] public section
noncomputable section
open Matrix
namespace FR09

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℂ}

private theorem off_square (ι : Type*) [Fintype ι] [DecidableEq ι] :
    off ι * off ι = (Fintype.card ι - 1 : ℂ) • (1 : Matrix ι ι ℂ) +
      (Fintype.card ι - 2 : ℂ) • off ι := by
  have hj : allOne ι * allOne ι = (Fintype.card ι : ℂ) • allOne ι := by
    ext i j
    simp [Matrix.mul_apply, allOne]
  rw [off, Matrix.sub_mul, Matrix.mul_sub, hj, Matrix.one_mul, Matrix.mul_one]
  module

private theorem skew_parameters (q : ℝ) (hq : 3 ≤ q) :
    ∃ t y : ℝ, ∃ β : ℂ, t^2+y^2=1 ∧ (q+1)*t^2=1 ∧
    ‖β‖=1 ∧ β*star β=1 ∧ β+star β=4*(t : ℂ) := by
  let t := -1/Real.sqrt (q+1)
  have hp : 0 < q+1 := by linarith
  have ht : t^2 = 1/(q+1) := by
    rw [show t = -1/Real.sqrt (q+1) from rfl, div_pow, Real.sq_sqrt hp.le]
    ring
  have h4 : t^2 ≤ 1/4 := ht.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  let y := Real.sqrt (1-t^2)
  let v := Real.sqrt (1-(2*t)^2)
  have hv : (2*t)^2+v^2=1 := by
    unfold v
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  let β := ((2*t : ℝ) : ℂ)+(v : ℂ)*Complex.I
  have hn : ‖β‖ = 1 := by
    rw [Complex.norm_def]
    simp [β, Complex.normSq_apply, ← sq, hv]
  refine ⟨t,y,β,?_,?_,hn,?_,?_⟩
  · unfold y
    rw [Real.sq_sqrt (by linarith)]
    ring
  · rw [ht, mul_one_div, div_self hp.ne']
  · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_num
  · simp [β]
    ring

/-- The skew case for any real skew conference core after multiplication by i. -/
theorem SkewCore.odd_etf (h : SkewCore W) (hq : 3 ≤ Fintype.card ι) :
    ExistsETF (Fintype.card ι) := by
  obtain ⟨t,y,β,hunit,ht,hn,hb,htr⟩ := skew_parameters (Fintype.card ι) (by exact_mod_cast hq)
  let A := phase W t y
  let B := A + β • (1 : Matrix ι ι ℂ)
  have ha : Aᴴ = A := h.hermPhase t y
  have hbc : Bᴴ = A + star β • (1 : Matrix ι ι ℂ) := by simp [B,ha]
  have hs : A * A = (Fintype.card ι - 1 : ℂ) • (1 : Matrix ι ι ℂ) - (2*(t : ℂ)) • A := by
    unfold A
    rw [h.mulPhase, off_square, h.square, show allOne ι = off ι + 1 by simp [off]]
    have hu := congrArg Complex.ofReal (show y^2 = 1-t^2 by linarith)
    have he := congrArg Complex.ofReal ht
    push_cast at hu he ⊢
    rw [← sq (y : ℂ), hu]
    unfold phase
    trans (Fintype.card ι - 1 : ℂ) • (1 : Matrix ι ι ℂ) -
        (2*(t : ℂ)) • ((t : ℂ) • off ι + (y : ℂ) • W) +
        (((Fintype.card ι : ℂ)+1)*t^2-1) • off ι
    · module
    · rw [he,sub_self,zero_smul,add_zero]
  have hc : Conference (block A B) := by
    apply (block_iff ha (h.diagPhase t y) (h.flatPhase hunit) _ _ _ _).mpr
    · rw [hbc]
      unfold B
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, hb, hs]
      trans (2 * (Fintype.card ι : ℂ) - 1) • (1 : Matrix ι ι ℂ) +
          (β + star β - 4*(t : ℂ)) • A
      · module
      · rw [htr,sub_self,zero_smul,add_zero]
    · intro i j
      by_cases hij : i = j
      · subst j
        simp [B,A,h.diagPhase,hn]
      · simp [B,A,hij,h.flatPhase hunit i j hij]
    · simp [B,Matrix.mul_add,Matrix.add_mul]
    · rw [hbc]
      simp [Matrix.mul_add,Matrix.add_mul]
    · rw [hbc]
      simp only [B, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      module
  exact hc.existsETF (by omega) (by simp [two_mul])

private theorem graph_parameters (q : ℝ) (hq : 1 ≤ q) :
    ∃ x y : ℝ, x^2+y^2=1 ∧ (q-1)*x^2+2*x=2 := by
  let z := Real.sqrt (2*q-1)
  have h1 : z^2=2*q-1 := Real.sq_sqrt (by linarith)
  have hz : 1 ≤ z := by nlinarith [show 0 ≤ z from Real.sqrt_nonneg _]
  let x := 2/(1+z)
  have hd : 0 < 1+z := by linarith
  have hx : x ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hx' : 0 ≤ x := by unfold x; positivity
  refine ⟨x,Real.sqrt (1-x^2),?_,?_⟩
  · rw [Real.sq_sqrt (by nlinarith)]
    ring
  · unfold x
    field_simp
    nlinarith

/-- Iverson–Jasper–Mixon doubling for a real conference graph. -/
theorem graph_etf (hq : 1 ≤ Fintype.card ι) (hh : Wᴴ = W) (hd : ∀ i, W i i = 0)
    (hs : ∀ i j, i ≠ j → W i j = 1 ∨ W i j = -1)
    (hr : W * allOne ι = 0)
    (hsq : W * W = (Fintype.card ι : ℂ) • (1 : Matrix ι ι ℂ) - allOne ι) :
    ExistsETF (Fintype.card ι) := by
  obtain ⟨x,y,hu,hx⟩ := graph_parameters (Fintype.card ι) (by exact_mod_cast hq)
  have hj : (allOne ι)ᴴ = allOne ι := by ext; simp [allOne]
  have hl : allOne ι * W = 0 := by simpa [hj,hh] using congrArg Matrix.conjTranspose hr
  let D := (1 : Matrix ι ι ℂ) + (x : ℂ) • off ι
  let z := (y : ℂ) * Complex.I
  let B := D + z • W
  have hw : W * D = D * W := by
    simp [D, off, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, hl, hr]
  have hbc : Bᴴ = D + (-z) • W := by simp [B,D,z,off,hj,hh]
  have hprod (c e : ℂ) : (D + c • W) * (D + e • W) =
      D * D + (c+e) • (D * W) + (c*e) • (W * W) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, hw]
    module
  have hc : Conference (block W B) := by
    apply (block_iff hh hd _ _ _ _ _).mpr
    · have hz : z * -z = 1 - (x : ℂ)^2 := by
        have h := congrArg Complex.ofReal hu
        push_cast at h
        unfold z
        rw [mul_neg, ← sq, mul_pow, Complex.I_sq]
        linear_combination h
      have he := congrArg Complex.ofReal hx
      push_cast at he
      rw [hbc]
      unfold B
      rw [hprod, add_neg_cancel, zero_smul, add_zero, hz, hsq,
        show allOne ι = off ι + 1 by simp [off]]
      unfold D
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_one, off_square]
      trans (2 * (Fintype.card ι : ℂ) - 1) • (1 : Matrix ι ι ℂ) +
          (((Fintype.card ι : ℂ)-1)*(x : ℂ)^2+2*x-2) • off ι
      · module
      · rw [he,sub_self,zero_smul,add_zero]
    · intro i j hij
      rcases hs i j hij with e|e <;> simp [e]
    · intro i j
      by_cases hij : i = j
      · subst j
        simp [B,D,off,allOne,hd]
      · rw [Complex.norm_def]
        rcases hs i j hij with e|e <;>
          simp [B,D,z,off,allOne,hij,e, Complex.normSq_apply, ← sq, hu]
    · simp [B, Matrix.mul_add, Matrix.add_mul, hw]
    · rw [hbc]
      simp [Matrix.mul_add, Matrix.add_mul, hw]
    · rw [hbc]
      unfold B
      rw [hprod,hprod]
      simp
  exact hc.existsETF hq (by simp [two_mul])

open Paley

theorem paley_graph_etf (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : Fintype.card F % 4 = 1) : ExistsETF (Fintype.card F) := by
  have hF := odd_char (F := F) (Nat.odd_iff.mpr (by omega))
  have hm : χ (-1 : F) = 1 := by
    unfold χ
    rw [(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))]
    simp
  let W : Matrix F F ℂ := Matrix.of fun i j => χ (i-j)
  apply graph_etf (W := W) (by omega)
  · ext i j
    simp only [conjTranspose_apply,W,of_apply,star_χ]
    rw [show j-i = -1*(i-j) by ring,χ_mul,hm,one_mul]
  · intro i
    simp [W]
  · intro i j hij
    exact signs (sub_ne_zero.mpr hij)
  · ext i j
    simp [Matrix.mul_apply,W,allOne,χ_row hF]
  · ext i j
    have he := core_sum hF (z := 1) (by simp [hm]) i j
    simp only [one_mul] at he
    rw [Matrix.mul_apply]
    simp only [W,of_apply,he]
    by_cases hij : i = j <;> simp [hij, allOne]

/-- Every odd prime power is a dimension with an explicit redundancy-two complex ETF. -/
theorem odd_prime_power {q : ℕ} (h : IsPrimePow q) (ho : Odd q) : ExistsETF q := by
  classical
  obtain ⟨F,f,t,hc⟩ := field_of_pp h
  have hq := h.one_lt
  rw [Nat.odd_iff] at ho
  rw [← hc]
  by_cases hr : Fintype.card F % 4 = 1
  · exact paley_graph_etf F hr
  obtain ⟨W,hW⟩ := paley_skew F (by omega)
  exact hW.odd_etf (by omega)

end FR09
