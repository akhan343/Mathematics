module
public import FR09.Cube
public import FR09.Family
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.LegendreSymbol.Complex
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Quartic signals over fields with order five modulo eight

The quartic character is odd. A fourth-root twist absorbs the sign of the
quadratic Gauss sum. The square of the resulting normalized phase is the
Jacobi sum divided by the positive square root of the field order.
-/
@[expose] public section
noncomputable section
namespace FR09.QS.Character
open Complex
variable {F : Type} [Field F] [Fintype F] {χ : MulChar F ℂ} {ψ : AddChar F ℂ}

omit [Fintype F] in
lemma powers (hc : orderOf χ = 4) : χ ^ 4 = 1 ∧ χ ^ 2 ≠ 1 ∧ χ ≠ 1 := by
  refine ⟨hc ▸ ?_, ?_, ?_⟩
  · exact pow_orderOf_eq_one χ
  · intro he
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [hc] at hd
    norm_num at hd
  · intro he
    simp [he] at hc

omit [Fintype F] in
lemma values (hc : orderOf χ = 4) (a : F) (ha : a ≠ 0) : fourth (χ a) := by
  have he : χ a ^ 4 = 1 := by
    rw [← MulChar.pow_apply' χ (by decide), (powers hc).1, MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]
  rw [show 4 = 2 * 2 by decide, pow_mul] at he
  rcases sq_eq_one_iff.mp he with he|he
  · rcases sq_eq_one_iff.mp he with he|he <;> simp [he,fourth]
  · rw [← I_sq] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he <;> simp [he,fourth]

lemma neg_one (hc : orderOf χ = 4) (hr : Fintype.card F % 8 = 5) : χ (-1) = -1 := by
  obtain ⟨x,hx⟩ := MulChar.ne_one_iff.mp (powers hc).2.1
  rw [MulChar.pow_apply_coe] at hx
  have hx2 : χ x ^ 2 = -1 := by
    have he : (χ x ^ 2) ^ 2 = 1 := by
      rw [← pow_mul, ← MulChar.pow_apply_coe, (powers hc).1, MulChar.one_apply_coe]
    exact (sq_eq_one_iff.mp he).resolve_left hx
  let k := Fintype.card F / 8
  have he : ((x : F) ^ (2*(2*k+1))) ^ 2 = 1 := by
    rw [← pow_mul,show 2*(2*k+1)*2 = Fintype.card F - 1 by unfold k; omega]
    exact FiniteField.pow_card_sub_one_eq_one _ x.ne_zero
  have he' : χ ((x : F) ^ (2*(2*k+1))) = -1 := by
    rw [map_pow,pow_mul,hx2]
    exact (show Odd (2*k+1) from ⟨k,rfl⟩).neg_one_pow
  rcases sq_eq_one_iff.mp he with hh|hh
  · rw [hh,map_one] at he'
    norm_num at he'
  · rwa [hh] at he'

omit [Fintype F] in
lemma int_re (hc : orderOf χ = 4) (x : F) : ∃ n : ℤ, (χ x).re = n := by
  by_cases hx : x = 0
  · exact ⟨0,by simp [hx,MulChar.map_zero]⟩
  rcases values hc x hx with h|h|h|h
  · exact ⟨1,by simp [h]⟩
  · exact ⟨-1,by simp [h]⟩
  · exact ⟨0,by simp [h]⟩
  · exact ⟨0,by simp [h]⟩

lemma jacobi_int (hc : orderOf χ = 4) : ∃ n : ℤ, (jacobiSum χ χ).re = n := by
  choose z hz using int_re hc
  refine ⟨∑ x : F, z (x*(1-x)), ?_⟩
  simp only [jacobiSum,Complex.re_sum,Int.cast_sum,← map_mul,hz]

lemma not_sq {n : ℕ} (hr : n % 8 = 5) (z : ℤ) : (z : ℝ)^2 ≠ n := by
  intro h
  have h' : z^2 = (n : ℤ) := by exact_mod_cast h
  rw [← Int.natAbs_sq] at h'
  have h'' : z.natAbs^2 = n := by exact_mod_cast h'
  rw [← h'',sq,Nat.mul_mod] at hr
  exact (by decide : ∀ t : Fin 8, t.val * t.val % 8 ≠ 5)
    ⟨z.natAbs%8,Nat.mod_lt _ (by decide)⟩ hr

lemma phase_ne {n : ℕ} (hr : n % 8 = 5) {r : ℝ} (he : r^2 = n)
    {g : ℂ} (hu : ‖g‖ = 1) {z : ℤ} (hj : ((r : ℂ)*g^2).re = z) :
    g.re * g.im ≠ 0 := by
  intro hg
  have h := Complex.normSq_eq_norm_sq g
  rw [Complex.normSq_apply,hu,one_pow] at h
  rw [Complex.re_ofReal_mul,sq,Complex.mul_re] at hj
  apply not_sq hr z
  rw [← hj,mul_pow,he]
  rcases mul_eq_zero.mp hg with hx|hx
  · simp [hx] at h ⊢
    rw [h]
    ring
  · simp [hx] at h ⊢
    rw [h]
    ring


lemma gauss_norm (hχ : χ ≠ 1) (hψ : ψ.IsPrimitive) {r : ℝ}
    (hr : 0 < r) (he : r^2 = Fintype.card F) : ‖gaussSum χ ψ‖ = r := by
  have e := gaussSum_mul_gaussSum_eq_card hχ hψ
  rw [← star_gaussSum_eq,← starRingEnd_apply,Complex.mul_conj'] at e
  apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
  rw [he]
  exact_mod_cast e

lemma twist (hc : orderOf χ = 4) (hm : χ (-1) = -1) (hψ : ψ.IsPrimitive)
    {r : ℝ} (he : r^2 = Fintype.card F) :
    ∃ l : ℂ, fourth l ∧ gaussSum (χ^2) ψ = r * l^2 := by
  have hq : (χ ^ 2).IsQuadratic :=
    MulChar.isQuadratic_iff_sq_eq_one.mpr (by rw [← pow_mul, (powers hc).1])
  have e := gaussSum_sq (powers hc).2.1 hq hψ
  have e' : ((r:ℂ)^2) = Fintype.card F := by exact_mod_cast he
  rw [MulChar.pow_apply' χ (by decide),hm,neg_sq,one_pow,one_mul,← e'] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with hs|hs
  · exact ⟨1,Or.inl rfl,by simpa using hs⟩
  · exact ⟨I,Or.inr (Or.inr (Or.inl rfl)),by simpa using hs⟩

lemma fourth_norm {l : ℂ} (hl : fourth l) : ‖l‖ = 1 := by
  rcases hl with rfl|rfl|rfl|rfl <;> simp

lemma phase_data (hc : orderOf χ = 4) (hr : Fintype.card F % 8 = 5) (hψ : ψ.IsPrimitive)
    {r : ℝ} (hp : 0 < r) (he : r^2 = Fintype.card F) :
    ∃ l g : ℂ, fourth l ∧ ‖g‖ = 1 ∧ g.re*g.im ≠ 0 ∧ (∃ z : ℤ, ((r : ℂ)*g^2).re = z) ∧
      gaussSum (χ^2) ψ = r * l^2 ∧ gaussSum χ ψ = (r:ℂ) * g * l := by
  obtain ⟨l,hl,hl'⟩ := twist hc (neg_one hc hr) hψ he
  have hn := fourth_norm hl
  have hnl : l ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hnr := Complex.ofReal_ne_zero.mpr hp.ne'
  let g := gaussSum χ ψ / ((r:ℂ) * l)
  have hg : gaussSum χ ψ = (r:ℂ) * g * l := by
    rw [mul_right_comm]
    exact (mul_div_cancel₀ _ (mul_ne_zero hnr hnl)).symm
  have hu : ‖g‖ = 1 := by
    simp [g,hn,gauss_norm (powers hc).2.2 hψ hp he,abs_of_pos hp,hp.ne']
  obtain ⟨z,hz⟩ := jacobi_int hc
  have hj : (r : ℂ) * g^2 = jacobiSum χ χ := by
    have h := jacobiSum_mul_nontrivial (χ := χ) (φ := χ)
      (by rw [← sq]; exact (powers hc).2.1) ψ
    rw [← sq χ,hl',hg] at h
    apply mul_left_cancel₀ (mul_ne_zero hnr (pow_ne_zero 2 hnl))
    rw [h]
    ring
  have hjz : ((r : ℂ)*g^2).re = z := by rw [hj,hz]
  exact ⟨l,g,hl,hu,phase_ne hr he hu hjz,⟨z,hjz⟩,hl',hg⟩

def kernel (ψ : AddChar F ℂ) (k x : F) := ψ (k*x)

lemma fourier (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (k : F) :
    ft (kernel ψ) χ k = gaussSum χ ψ * star (χ k) := by
  by_cases hk : k = 0
  · simp [ft,kernel,hk,AddChar.map_zero_eq_one,MulChar.sum_eq_zero_of_ne_one hχ,MulChar.map_zero]
  rw [MulChar.star_apply',mul_comm]
  exact gaussSum_mulShift_eq χ ψ (Units.mk0 k hk)

lemma conj_fourier (hχ : χ ≠ 1) (hm : χ (-1) = -1) (ψ : AddChar F ℂ) (k : F) :
    ft (kernel ψ) (fun j => star (χ j)) k = -star (gaussSum χ ψ) * χ k := by
  have e : (fun j => star (χ j)) = ⇑(χ⁻¹) := by
    funext j
    exact MulChar.star_apply' χ j
  rw [e,fourier (inv_ne_one.mpr hχ),MulChar.star_apply',inv_inv,gaussSum_inv_eq_conj,
    hm,neg_one_mul,starRingEnd_apply]


lemma sq_fourier (hχ : χ ^ 2 ≠ 1) (ψ : AddChar F ℂ) (k : F) :
    ft (kernel ψ) (fun j => χ j ^ 2) k = gaussSum (χ^2) ψ * star (χ k) ^ 2 := by
  have e : (fun j => χ j ^ 2) = ⇑(χ^2) := by
    funext j
    rw [MulChar.pow_apply' χ (by decide)]
  rw [e,fourier hχ,MulChar.pow_apply' χ (by decide),star_pow]

variable [DecidableEq F]

lemma col (hψ : ψ.IsPrimitive) {r : ℝ} (he : r^2 = Fintype.card F) (k : F) :
    ∑ j, kernel ψ j k = (r : ℂ)^2 * impulse F k := by
  unfold kernel
  rw [AddChar.sum_mulShift k hψ,← Complex.ofReal_pow,he]
  by_cases h : k = 0 <;> simp [impulse,h]

lemma seed (hc : orderOf χ = 4) (hr : Fintype.card F % 8 = 5) (hψ : ψ.IsPrimitive) :
    ∃ (l g : ℂ) (r : ℝ), g.re * g.im ≠ 0 ∧ (∃ z : ℤ, ((r : ℂ)*g^2).re = z) ∧
      Model (kernel ψ) χ (fun k => l * star (χ k)) g r := by
  let r := Real.sqrt (Fintype.card F)
  have hp : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have he : r^2 = Fintype.card F := Real.sq_sqrt (by positivity)
  obtain ⟨l,g,hl,hu,hg,hj,hl',he'⟩ := phase_data hc hr hψ hp he
  have hm := neg_one hc hr
  refine ⟨l,g,r,hg,hj,hp,he,hu,?_,?_,?_,col hψ he,?_,?_,values hc,?_,?_,?_,?_,?_⟩
  · intro k
    simp [kernel,AddChar.map_zero_eq_one]
  · intro k x y
    simp only [kernel,mul_add,AddChar.map_add_eq_mul]
  · intro k
    simpa only [kernel,mul_comm k] using col hψ he k
  · exact MulChar.map_zero χ
  · simp [MulChar.map_zero]
  · intro j hj
    exact Cube.fourth_mul hl (Cube.fourth_star (values hc j hj))
  · intro j
    rw [show -j = -1*j by ring,map_mul,hm,neg_one_mul]
  · intro k
    rw [fourier (powers hc).2.2,he',mul_assoc ((r:ℂ)*g)]
  · intro k
    rw [conj_fourier (powers hc).2.2 hm,he']
    simp only [star_mul',star_star]
    simp only [Complex.star_def,Complex.conj_ofReal]
    ring
  · intro k
    rw [sq_fourier (powers hc).2.1,hl',mul_pow,mul_assoc]

end FR09.QS.Character

namespace FR09.QS

/-- Nondegenerate fourth-root Fourier data at every prime power five modulo eight. -/
theorem available_integral {n : ℕ} (hp : IsPrimePow n) (hr : n % 8 = 5) :
    ∃ g : ℂ, ‖g‖ = 1 ∧ g.re * g.im ≠ 0 ∧
    (∃ z : ℤ, ((Real.sqrt (n:ℝ) : ℂ)*g^2).re = z) ∧ Available n g := by
  classical
  obtain ⟨F,f,t,hcard⟩ := field_of_pp hp
  have he : Fintype.card F % 8 = 5 := by rw [hcard,hr]
  obtain ⟨χ,hχ⟩ := MulChar.exists_mulChar_orderOf F (by omega) Complex.isPrimitiveRoot_I
  obtain ⟨l,g,r,hg,hj,hm⟩ := Character.seed hχ he
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F)
  have heq : Real.sqrt (n:ℝ) = r := by rw [← hcard, ← hm.size, Real.sqrt_sq hm.pos.le]
  exact ⟨g,hm.unit,hg,heq.symm ▸ hj,F,inferInstance,t,inferInstance,_,_,_,r,hcard,hm⟩

theorem available_quartic {n : ℕ} (hp : IsPrimePow n) (hr : n % 8 = 5) :
    ∃ g : ℂ, ‖g‖ = 1 ∧ g.re * g.im ≠ 0 ∧ Available n g := by
  obtain ⟨g,hu,hg,_,ha⟩ := available_integral hp hr
  exact ⟨g,hu,hg,ha⟩

end FR09.QS

