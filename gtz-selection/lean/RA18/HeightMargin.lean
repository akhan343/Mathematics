module
public import RA18.HeightDegree
public import RA18.SpinWave
@[expose] public section

/-! Explicit additional mass at any strictly established rational threshold.
The integer variable in the polynomial shift is the scaled difference. -/
open Polynomial Finset
noncomputable section
namespace RA18.Height
open Penalty.Size

variable {a b c M H r : ℕ}

def shift (p : ℤ[X]) (M a b : ℕ) : ℤ[X] :=
  ∑ i ∈ p.support, C (p.coeff i) * C ((b:ℤ)^(M-i)) * (C (a:ℤ) - X)^i

lemma weight_pow (p : ℤ[X]) (i : ℕ) : weight (p ^ i) ≤ weight p ^ i := by
  induction i with
  | zero =>
    rw [pow_zero,pow_zero]
    exact integer.poly.one.le
  | succ i ih =>
    rw [pow_succ,pow_succ]
    exact (integer.poly.mul _ _).trans (Nat.mul_le_mul_right _ ih)

lemma shift_weight {p : ℤ[X]} (hp : p.natDegree ≤ M) (hab : a < b) :
    weight (shift p M a b) ≤ weight p * b ^ M := by
  have hs : weight (C (a:ℤ)-X) ≤ b := by
    refine (integer.poly.sub _ _).trans ?_
    rw [integer.wt_C,integer.wt_X]
    exact hab
  unfold shift
  apply (integer.poly.sum_bound _ _).trans
  change _ ≤ (∑ i ∈ p.support, (p.coeff i).natAbs) * b ^ M
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  have hd := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hp
  have hc : integer.poly.wt (C ((b:ℤ)^(M-i))) = b^(M-i) := by
    rw [integer.wt_C]
    change Int.natAbs ((b:ℤ)^(M-i)) = b^(M-i)
    simp
  have h₁ := (integer.poly.mul (C (p.coeff i)) (C ((b:ℤ)^(M-i))))
  rw [hc,integer.wt_C] at h₁
  have h₂ := (weight_pow (C (a:ℤ)-X) i).trans (Nat.pow_le_pow_left hs i)
  apply (integer.poly.mul _ _).trans
  apply (Nat.mul_le_mul h₁ h₂).trans
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel hd]
  exact le_rfl

lemma shift_eval {p : ℤ[X]} (hp : p.natDegree ≤ M) (a b : ℕ) (x : ℝ) :
    eval₂ (Int.castRingHom ℝ) (a - (b:ℝ) * x) (shift p M a b) =
      (b:ℝ)^M * eval₂ (Int.castRingHom ℝ) x p := by
  rw [shift,eval₂_finsetSum,eval₂_eq_sum (p := p),Polynomial.sum_def,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [eval₂_mul,eval₂_C,eval₂_pow,eval₂_sub,eval₂_X,Int.coe_castRingHom,
    Int.cast_pow,Int.cast_natCast,sub_sub_cancel,mul_pow]
  have hd := (le_natDegree_of_mem_supp i hi).trans hp
  have hk : (b:ℝ)^(M-i) * (b:ℝ)^i = (b:ℝ)^M := by
    rw [← pow_add,Nat.sub_add_cancel hd]
  calc
    _ = ((b:ℝ)^(M-i) * (b:ℝ)^i) * ((p.coeff i : ℝ) * x^i) := by ring
    _ = _ := by rw [hk]

lemma shift_ne {p : ℤ[X]} (hne : p ≠ 0) (hp : p.natDegree ≤ M) (a : ℕ)
    (hb : 0 < b) : shift p M a b ≠ 0 := by
  intro hz
  have hm : Polynomial.map (Int.castRingHom ℝ) p ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hne
  apply hm
  apply Polynomial.funext
  intro x
  rw [eval_map,eval_zero]
  have he := shift_eval hp a b x
  rw [hz,eval₂_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)

lemma scaled_separation {p : ℤ[X]} (hne : p ≠ 0) (hp : p.natDegree ≤ M)
    (hH : 0 < H) (hw : weight p ≤ H) (hab : a < b) (x : ℝ)
    (he : eval₂ (Int.castRingHom ℝ) x p = 0) (hx : 0 < a - (b:ℝ)*x) :
    1 ≤ (a - (b:ℝ)*x) * ((H:ℝ) * (b:ℝ)^M) := by
  have hb : 0 < b := by omega
  have he' := shift_eval hp a b x
  rw [he,mul_zero] at he'
  rcases le_total (a - (b:ℝ)*x) 1 with h|h
  · have ht := root_bound hx h (shift_ne hne hp a hb) he'
    apply ht.trans
    apply mul_le_mul_of_nonneg_left _ hx.le
    exact_mod_cast (shift_weight hp hab).trans (Nat.mul_le_mul_right _ hw)
  have ht : (1:ℝ) ≤ H * (b:ℝ)^M := by
    exact_mod_cast Nat.mul_pos hH (pow_pos hb M)
  exact one_le_mul_of_one_le_of_one_le h ht

theorem rational_margin (hr : 0 < r) (hc : 0 < c) (hcb : c ≤ b)
    (hs : (c:ℝ)/b < (ceilingSq r)⁻¹) :
    (c:ℝ)/b + 1 / ((b:ℝ)^(12 ^ varCount r + 1) * (explicitHeight r:ℝ)) ≤
      (ceilingSq r)⁻¹ := by
  obtain ⟨p,hne,hp,hw,he⟩ := bounded_polynomial hr
  have hb := hc.trans_le hcb
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hH : 0 < explicitHeight r := lt_of_lt_of_le (by decide) (four_le_explicit r)
  have heq : ((b-c:ℕ):ℝ) - b * (1 - (ceilingSq r)⁻¹) =
      ((ceilingSq r)⁻¹ - (c:ℝ)/b) * b := by
    rw [Nat.cast_sub hcb,sub_mul,div_mul_cancel₀ _ hb'.ne']
    ring
  have hm := scaled_separation hne hp hH hw (show b-c < b by omega)
    _ he (heq.symm ▸ mul_pos (sub_pos.mpr hs) hb')
  rw [heq] at hm
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity),pow_succ]
  linarith only [hm]

theorem wave_margin :
    (183:ℝ)/200 + 1 / ((200:ℝ)^(12 ^ varCount 3 + 1) * (explicitHeight 3:ℝ)) ≤
      (ceilingSq 3)⁻¹ := by
  have hp : 0 < ceilingSq 3 := zero_lt_one.trans_le (ceiling_ge_one (by decide))
  have hs : (183:ℝ)/200 < (ceilingSq 3)⁻¹ := by
    rw [← one_div,lt_div_iff₀ hp]
    linarith only [Contact.strict_wave]
  have hh := rational_margin (r := 3) (b := 200) (c := 183) (by decide) (by decide)
    (by decide) (by norm_num; exact hs)
  simpa only [Nat.cast_ofNat] using hh

#print axioms rational_margin
#print axioms wave_margin
end RA18.Height
