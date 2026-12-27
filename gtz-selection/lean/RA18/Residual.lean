module
public import RA18.Obstruction3
public import RA18.Anchor
public import RA18.Adaptive
@[expose] public section

/-! Five-coordinate residual after a rank-three pivot. -/
open Matrix Finset RA18.Adapt
noncomputable section
namespace RA18.Three

namespace Residual

structure Setup (P : Matrix Ix Ix ℝ) (w x : Ix → ℝ) : Prop where
  sumx : ∑ i,x i = 2.2
  sym : ∀ i j, P i j = P j i
  idemp : ∀ i j, ∑ k, P i k * P j k = P i j
  diag : ∀ i, P i i = x i + w i
  bad : Bad P w

variable {P : Matrix Ix Ix ℝ} {w x : Ix → ℝ} {i j k : Ix}
lemma Setup.neg (h : Setup P w x) (hxi : 0 < x i) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hp : 0 < x i*x j-(P i j)^2) :
    cubic (x i) (x j) (x k) (P i j) (P j k) (P k i) < 0 := by
  by_contra! hc
  let e : Fin 3 ↪ Ix := ⟨![i,j,k], by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij,hjk,hki,hij.symm,hjk.symm,hki.symm]⟩
  apply h.bad e
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply IsHermitian.sub
    · ext a b
      simp [h.sym (e a) (e b)]
    ext a b
    by_cases he : a = b <;> simp [he,Ne.symm]
  intro y
  simp only [star_trivial,dotProduct,Fin.sum_univ_three,mulVec]
  simpa [show e 0 = i from rfl,show e 1 = j from rfl,show e 2 = k from rfl,h.diag,h.sym i k,h.sym j i,h.sym k j] using
    cubic_psd hxi hp hc (y 0) (y 1) (y 2)

lemma Setup.square (h : Setup P w x) (i j) :
    ∑ k, shift P w i k * shift P w j k =
      (1-w i-w j)*P i j + if i = j then (w i)^2 else 0 := by
  simp only [shift,sub_mul,mul_sub,ite_mul,mul_ite,mul_zero,zero_mul,
    sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,h.idemp]
  rw [h.sym j i]
  by_cases he : i = j
  · subst j
    simp
    ring
  simp [he]
  ring

lemma Setup.pair (h : Setup P w x) (hxi : 0 < x i) (hij : i ≠ j)
    (hp : 0 < x i*x j-(P i j)^2) :
    (0.2+2*(w i+w j))*(x i*x j-(P i j)^2) ≤
      x i*w j*(1-w j)+x j*w i*(1-w i) := by
    have hi : ∑ k, (shift P w i k)^2 = (1-w i-w i)*x i+w i*(1-w i) := by
      simp only [sq,h.square,ite_true,h.diag]
      ring
    have hj : ∑ k, (shift P w j k)^2 = (1-w j-w j)*x j+w j*(1-w j) := by
      simp only [sq,h.square,ite_true,h.diag]
      ring
    have hf : ∑ k, cubic (x i) (x j) (x k) (P i j)
        (shift P w j k) (shift P w i k) ≤ 0 := by
      refine sum_nonpos fun k _ => ?_
      by_cases hki : k = i
      · subst k
        simp only [cubic,shift,h.diag,ite_eq_right hij.symm,ite_true,h.sym j i]
        exact le_of_eq (by ring)
      by_cases hjk : j = k
      · subst k
        simp only [cubic,shift,h.diag,ite_eq_right hij,ite_true]
        exact le_of_eq (by ring)
      simpa only [shift,ite_eq_right hjk,ite_eq_right (Ne.symm hki),sub_zero,h.sym i k] using
        (h.neg hxi hij hjk hki hp).le
    simp only [cubic,sub_eq_add_neg] at hf
    simp only [sum_add_distrib,sum_neg_distrib] at hf
    have he := h.square j i
    rw [ite_eq_right hij.symm,h.sym j i] at he
    simp only [mul_assoc,← mul_sum,h.sumx,hi,hj,he] at hf
    linarith only [hf]

abbrev Rest (i : Ix) := {j // j ≠ i}

def R (P : Matrix Ix Ix ℝ) (i : Ix) : Matrix (Rest i) (Rest i) ℝ :=
  (Anchor.rem P i).submatrix Subtype.val Subtype.val

def v (P : Matrix Ix Ix ℝ) (w : Ix → ℝ) (i : Ix) (j : Rest i) :=
  Anchor.allowance P w i j.val

lemma Setup.rem_sym (h : Setup P w x) (i) (j k : Rest i) :
    R P i j k = R P i k j := by
  simp only [R,submatrix_apply,Anchor.rem_apply,h.sym j.val k.val,mul_comm (P i j.val)]

lemma Setup.rem_idem (h : Setup P w x) (h2 : P * P = P) (i)
    (hp : 0 < P i i) : R P i * R P i = R P i := by
  ext j k
  let Q := Anchor.rem P i
  have hq : Q * Q = Q := Anchor.rem_square P h.sym h2 i hp
  have he : Q i k = 0 := by
    change P i k - P i i * P i k / P i i = 0
    field_simp
    ring
  change ∑ l : Rest i, Q j.val l.val * Q l.val k.val = Q j.val k.val
  rw [Anchor.off_sum i (fun l => Q j.val l * Q l k.val),he,mul_zero,sub_zero]
  exact congrArg (fun M : Matrix Ix Ix ℝ => M j.val k.val) hq

lemma fail_pair (U : Frame Ix 3) (he : U * Uᵀ = P) (hy : ∀ j k, P j k = P k j)
    (hbad : ∀ e : Fin 3 ↪ Ix, ¬ ((rows U e * (rows U e)ᵀ) - diagonal (w ∘ e)).PosSemidef)
    (i : Ix) (hw : 0 < w i) (hp : w i < P i i) (e : Fin 2 ↪ Rest i) :
    ¬ ((R P i - diagonal (v P w i)).submatrix e e).PosSemidef := by
  intro h
  have h01 : e 0 ≠ e 1 := e.injective.ne (by norm_num)
  have hne : (e 0).val ≠ (e 1).val := fun h => h01 (Subtype.ext h)
  have hq (y z : ℝ) := (posSemidef_iff_dotProduct_mulVec.mp h).2 ![y,z]
  suffices h3 : ∀ a b c : ℝ,
      0 ≤ (P i i-w i)*a^2 + 2*P i (e 0)*a*b + 2*P i (e 1)*a*c +
        (P (e 0) (e 0)-w (e 0))*b^2 + 2*P (e 0) (e 1)*b*c +
        (P (e 1) (e 1)-w (e 1))*c^2 by
    obtain ⟨f,hf⟩ := Anchor.triple U w P he hy i _ _ (e 0).property (e 1).property hne h3
    exact hbad f hf
  intro a b c
  apply Anchor.schur (hw.trans hp) hw hp
  specialize hq b c
  simp [star_trivial,dotProduct,mulVec,Fin.sum_univ_succ,h01,R,v,
    Anchor.rem_apply,Anchor.allowance,hy (e 1).val (e 0).val] at hq
  rw [mul_comm (P i (e 1).val) (P i (e 0).val)] at hq
  linarith only [hq]

lemma rem_sum (P : Matrix Ix Ix ℝ) (hy : ∀ j k, P j k = P k j)
    (h2 : P * P = P) (w : Ix → ℝ) (hs : ∑ j,w j = 0.8)
    (i : Ix) (hw : 0 < w i) (hp : w i < P i i)
    (z : ℝ) (hi : (P i i - w i) * (z+3*w i) = 2*w i*(1-w i)) :
    ∑ j, v P w i j = 1+(z-0.2) := by
  have h₁ := hw.trans hp
  have h₂ := sub_pos.mpr hp
  unfold v Anchor.allowance
  rw [sum_add_distrib,Anchor.off_sum i w,← mul_sum,
    Anchor.off_sum i (fun j => (P i j)^2),Anchor.off_sq P hy h2,hs]
  have he : 2*w i / (P i i-w i) / P i i * (P i i-(P i i)^2) =
      2*w i*(1-P i i)/(P i i-w i) := by field_simp
  rw [he]
  have hq : 2*w i*(1-P i i)/(P i i-w i) = z + w i := by
    rw [div_eq_iff h₂.ne']
    linarith only [hi]
  rw [hq]
  ring

lemma envelope_bound (h : Setup P w x) (z : ℝ) (hz : 0.2 ≤ z)
    (i j : Ix) (hij : i ≠ j) (hw : 0 < w i) (hw' : 0 < w j)
    (hxi : 0 < x i) (hei : x i * (z+3*w i) = 2*w i*(1-w i))
    (hej : env z (w j) * (z+3*w j) = 2*w j*(1-w j))
    (hne : 0 ≤ env z (w j)) (hle : x j ≤ env z (w j)) :
    2*x j - 2*(P i j)^2/x i ≤
      env z (w j) * (2*z+3*(w i+w j)) / (0.2+2*(w i+w j)) := by
  have hz' : 0 < z := by linarith
  have hb : 0 < 0.2+2*(w i+w j) := by positivity
  rw [le_div_iff₀ hb,sub_mul,div_mul_eq_mul_div,sub_div' hxi.ne',div_le_iff₀ hxi]
  by_cases hp : 0 < x i*x j-(P i j)^2
  · have pair := h.pair hxi hij hp
    have he₁ := congrArg (fun a => a * x j) hei
    have he₂ := congrArg (fun a => a * x i) hej
    have he₃ := mul_le_mul_of_nonneg_right hle
      (show 0 ≤ x i * (z+3*w i) by positivity)
    linarith only [pair,he₁,he₂,he₃]
  have h₁ := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) hb.le
  have h₂ : 0 ≤ env z (w j) * (2*z+3*(w i+w j)) * x i := by positivity
  linarith only [h₁,h₂]

lemma upper (h : Setup P w x) (z : ℝ) (hz : 0.2 ≤ z)
    (i j : Ix) (hij : i ≠ j) (hw : 0 < w i) (hw' : 0 < w j)
    (hxi : 0 < x i) (hei : x i * (z+3*w i) = 2*w i*(1-w i))
    (hej : env z (w j) * (z+3*w j) = 2*w j*(1-w j))
    (hne : 0 ≤ env z (w j)) (hle : x j ≤ env z (w j)) :
    Anchor.rem P i j j + max (Anchor.rem P i j j - Anchor.allowance P w i j) 0 ≤
      w j + env z (w j) * (2*z+3*(w i+w j)) / (0.2+2*(w i+w j)) := by
  have hp : 0 < P i i := by rw [h.diag]; positivity
  have hx : P i i-w i = x i := by rw [h.diag,add_sub_cancel_right]
  rw [add_max,max_le_iff]
  constructor
  · have he : Anchor.rem P i j j + (Anchor.rem P i j j - Anchor.allowance P w i j) =
        w j + (2*x j - 2*(P i j)^2/x i) := by
      unfold Anchor.allowance
      rw [Anchor.rem_apply,hx,h.diag j,h.diag i]
      have h' : 0 < x i + w i := by positivity
      field_simp
      ring
    rw [he]
    exact add_le_add_right (envelope_bound h z hz i j hij hw hw' hxi hei hej hne hle) _
  have he₁ : Anchor.rem P i j j ≤ P j j := sub_le_self _
    (div_nonneg (mul_self_nonneg _) hp.le)
  have he₂ : env z (w j) ≤ env z (w j) * (2*z+3*(w i+w j)) / (0.2+2*(w i+w j)) := by
    rw [le_div_iff₀ (by positivity : 0 < 0.2+2*(w i+w j))]
    exact mul_le_mul_of_nonneg_left (by linarith) hne
  linarith only [he₁,he₂,h.diag j,hle]

end Residual

open Residual in
theorem residual (U : Frame Ix 3) (ho : ortho U) (w : Ix → ℝ)
    (hw : ∀ j, 0 < w j) (hs : ∑ j,w j = 0.8)
    (hbad : ∀ e : Fin 3 ↪ Ix, ¬ ((rows U e * (rows U e)ᵀ) - diagonal (w ∘ e)).PosSemidef)
    (z : ℝ) (hz : 0.2 ≤ z) (i : Ix)
    (hi : (U * Uᵀ) i i = w i + env z (w i))
    (hj : ∀ j, (U * Uᵀ) j j ≤ w j + env z (w j)) :
    ∃ (R : Matrix {j // j ≠ i} {j // j ≠ i} ℝ) (v : {j // j ≠ i} → ℝ),
      (∀ j k, R j k = R k j) ∧ R * R = R ∧ R.trace = 2 ∧ (∀ j, 0 < v j) ∧
      (∑ j,v j) = 1+(z-0.2) ∧
      (∀ e : Fin 2 ↪ {j // j ≠ i}, ¬ ((R - diagonal v).submatrix e e).PosSemidef) ∧
      ∀ j, w j.val ≤ v j ∧ R j j ≤ w j.val + env z (w j.val) ∧
        R j j + max (R j j - v j) 0 ≤
          w j.val + env z (w j.val)*(2*z+3*(w i+w j.val))/(0.2+2*(w i+w j.val)) := by
  let P := U * Uᵀ
  let x := fun j => P j j - w j
  have h2 : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc,Matrix.mul_assoc U Uᵀ U,show Uᵀ * U = 1 from ho,
      Matrix.mul_one]
  have htr : P.trace = 3 := by
    unfold P
    rw [trace_mul_comm,show Uᵀ * U = 1 from ho]
    simp
  have hy (j k) : P j k = P k j := by simp [P,Matrix.mul_apply,mul_comm]
  have h : Setup P w x := by
    refine ⟨?_,hy,?_,fun j => (sub_add_cancel _ _).symm,?_⟩
    · unfold x
      rw [sum_sub_distrib,hs]
      change P.trace - 0.8 = 2.2
      linarith only [htr]
    · intro j k
      change (P * Pᵀ) j k = P j k
      rw [show Pᵀ = P by ext a b; exact hy b a,h2]
    · intro e
      unfold P
      rw [submatrix_mul U Uᵀ e id e Function.bijective_id]
      exact hbad e
  have hz' : 0 < z := by linarith
  have he (j) : 0 < env z (w j) := by
    have hw' := hw j
    have hu : 0 < 1-w j := by
      have hh : w j ≤ ∑ k, w k := single_le_sum (fun k _ => (hw k).le) (mem_univ j)
      linarith
    unfold env
    positivity
  have he' (j) : env z (w j)*(z+3*w j) = 2*w j*(1-w j) :=
    div_mul_cancel₀ _ (show z+3*w j ≠ 0 by have := hw j; positivity)
  have hei : x i = env z (w i) := by unfold x P; rw [hi,add_sub_cancel_left]
  have hxi : 0 < x i := hei.symm ▸ he i
  have hpi : w i < P i i := sub_pos.mp hxi
  have hp := (hw i).trans hpi
  have hex : x i * (z+3*w i) = 2*w i*(1-w i) := by rw [hei,he']
  have hv (j : Rest i) : w j.val ≤ v P w i j := by
    apply le_add_of_nonneg_right
    have := hw i
    have := sub_pos.mpr hpi
    positivity
  refine ⟨R P i,v P w i,h.rem_sym i,h.rem_idem h2 i hp,
    Anchor.off_rem P hy h2 htr i hp,fun j => (hw _).trans_le (hv j),
    rem_sum P hy h2 w hs i (hw i) hpi z hex,fail_pair U rfl hy hbad i (hw i) hpi,
    fun j => ⟨hv j,?_,?_⟩⟩
  · exact le_trans (sub_le_self _ (div_nonneg (mul_self_nonneg _) hp.le)) (hj j.val)
  · exact upper h z hz i j.val j.property.symm (hw i) (hw _) hxi hex (he' _) (he _).le
      (sub_le_iff_le_add'.mpr (hj _))

#print axioms residual
end RA18.Three
