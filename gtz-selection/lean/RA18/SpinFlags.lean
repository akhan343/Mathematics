module
public import RA18.SpinFlagGrid
public import RA18.SpinVariance
public import RA18.Relaxed
@[expose] public section
/-! Auxiliary positivity at 31/33 after deleting the leading cubic term. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Flag

open Relax (rad between_zero_and shifted shifted_symm mixed mixed_sq)

def altitude (s x y m L N : ℝ) := Shift.altitude s x y m L N + s^3*(x-y)^3

theorem scalar_pos (P : Op) (C : Mat) (h : Bounds P C)
    (hP : P.IsSymm) (hT : P.trace = 6) :
    let x := xx C
    let y := usq C / 6
    let m := mm C
    let L := ell P C
    let N := enn P C
    0 < altitude (31/33) x y m L N ∧
    rad (31/33) x y m L N < (altitude (31/33) x y m L N)^2 := by
  have hl := h.mlo.trans h.mle
  obtain ⟨l,hl₀,hl₁,hl'⟩ := between_zero_and _ _ hl h.lhi
  obtain ⟨p,hp₀,hp₁,hp'⟩ := between_zero_and _ _ h.mlo h.mle
  obtain ⟨n,hn₀,hn₁,hn'⟩ := between_zero_and _ _
    (sub_nonneg.mpr h.nlo) (variance _ _ hP hT h)
  have he : (ell P C)^2 + (6-ell P C)*(ell P C-mm C)*n = enn P C := by
    linarith only [hn']
  have hj := data2 (xx C) p l h.xlo h.xhi hp₀ hp₁ hl₀ hl₁
  have hv := FlagTable.valid (xx C) p l n hn₀ hn₁ (hj.elim id id)
  simpa only [← hl',← hp',h.ident,he,Upper,upH,upQ,upZ,rad,altitude,
    zero_mul,mul_zero,sub_zero,add_zero] using hv

private lemma residual (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hu : 0 < usq C) (s : ℝ) :
    let P := X - sqr E
    let Y := shifted P C s
    let u := usq C
    let x := xx C
    let m := mm C
    u * (objective X C s + s^3*C.det^2) -
        u * altitude s x (u/6) m (ell P C) (enn P C) - mixed P C s =
      (2/3)*(u*(P*Y*Y).trace -
        m*((Y *ᵥ bvec C) ⬝ᵥ (Y *ᵥ bvec C))) := by
  have hr := Relax.residual_identity X C h hC hu s
  simp only [altitude,Shift.altitude,Relax.altitude] at hr ⊢
  linear_combination hr

private lemma positive_nonzero (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) (hu : 0 < usq C) :
    0 < objective X C (31/33) + (31/33)^3*C.det^2 := by
  let P := X - sqr E
  let s : ℝ := 31/33
  let H := altitude s (xx C) (usq C/6) (mm C) (ell P C) (enn P C)
  have hsc := scalar_pos P C hb (P_symm _ h) (tr_k _ h)
  have hm : (mixed P C s)^2 < (usq C * H)^2 := by
    rw [mul_pow]
    exact (mixed_sq P C hC hu s).trans_lt
      (mul_lt_mul_of_pos_left hsc.2 (sq_pos_of_pos hu))
  have hh : 0 < usq C * H := mul_pos hu hsc.1
  have hpos : 0 < usq C * H + mixed P C s := by
    by_contra! hneg
    have hle : usq C * H ≤ -(mixed P C s) := by linarith only [hneg]
    have ht := pow_le_pow_left₀ hh.le hle 2
    rw [neg_sq] at ht
    exact hm.not_ge ht
  have hres : 0 ≤ usq C * (objective X C s + s^3*C.det^2) -
      usq C * H - mixed P C s := by
    rw [show usq C * (objective X C s + s^3*C.det^2) -
      usq C * H - mixed P C s = _ from residual X C h hC hu s]
    exact mul_nonneg (by norm_num)
      (sub_nonneg.mpr (hb.trace_le _ (shifted_symm X C h hC s)))
  have hf : 0 < usq C * (objective X C s + s^3*C.det^2) := by
    linarith only [hpos,hres]
  exact pos_of_mul_pos_right hf hu.le

private lemma positive_zero (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) (hu : usq C = 0) :
    0 < objective X C (31/33) + (31/33)^3*C.det^2 := by
  have hv : bvec C = 0 := dotProduct_self_eq_zero.mp hu
  have hU : U C = 0 := dotProduct_self_eq_zero.mp (by rw [norm_U C hC,hu]; norm_num)
  have hg : G C = 0 := by simp [G,hv,hU]
  have h₁ := (scalar_pos _ _ hb (P_symm _ h) (tr_k _ h)).1
  have h₂ := hb.trace_nn _ (square_symm X C h hC (31/33))
  simp only [altitude,Shift.altitude,height,H0,X0,mm,ell,enn,hu,div_zero,zero_div,mul_zero,
    zero_mul,add_zero,sub_zero] at h₁
  rw [complete_square X C h hC (31/33)]
  simp only [hu,hv,hU,hg,mulVec_zero,dotProduct_zero,zero_div,mul_zero,add_zero,sub_zero]
  linarith only [h₁,h₂]

theorem positive_form (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) : 0 < objective X C (31/33) + (31/33)^3*C.det^2 := by
  rcases (usq_nn C).eq_or_lt with hu|hu
  · exact positive_zero X C h hC hb hu.symm
  · exact positive_nonzero X C h hC hb hu

theorem positive {ι : Type} [Fintype ι] (A : Frame ι 3) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (hs : ∑ i, d i = 1) (hb : Balanced A d)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 31/33) :
    0 < objective (T A d) (R A d) s + s^3*(R A d).det^2 := by
  let t := Real.sqrt (s / (31/33))
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht : t^2 = s / (31/33) := Real.sq_sqrt (by positivity)
  have ht1 : t ≤ 1 := by nlinarith only [ht,hs1]
  have h := positive_form (T A d) (t • R A d) (T_normal A d hb)
    (R_symm A d t) (scaled_bounds A d hd hs hb t ht0 ht1)
  rw [objective_scale,ht,show (31/33:ℝ) * (s / (31/33)) = s by ring] at h
  rw [det_smul,Fintype.card_fin] at h
  simp only [J] at h
  have he : t^6 = (s / (31/33))^3 := by rw [← ht,← pow_mul]
  rw [show (31/33)^3*(t^3*(R A d).det)^2 = s^3*(R A d).det^2 by
    rw [mul_pow,← pow_mul,show (3:ℕ)*2 = 6 from rfl,he]; ring] at h
  exact h


end RA18.Fourth.Spin.Flag

namespace RA18.Volume
open RA18.Fourth
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The cubic with its leading term removed.
The mass allowance uses only the rows on the specified support. -/
theorem spin_base (law : Laws ι 3) (A : Frame ι 3) (d : ι → ℝ)
    (ha : isotropic A d) (hd : ∀ i, 0 < d i) (L : Finset ι)
    (hL : ∀ i, i ∉ L → A i = 0) (x : ℝ) (hx : 0 ≤ x)
    (hu : x * (∑ i ∈ L, d i) ≤ 31/33) : 0 < poly A d x + x^3 := by
  let s := ∑ i ∈ L, d i
  let W : Frame L 3 := A.submatrix (fun i : L => i.val) id
  let p : L → ℝ := fun i => d i.val / s
  have hs : 0 < s := support_mass_pos A (iso_full _ _ ha) d hd L hL
  have hp (i : L) : 0 < p i := div_pos (hd _) hs
  have ht : ∑ i, p i = 1 := by
    unfold p
    rw [← sum_div,sum_coe_sort]
    exact div_self hs.ne'
  obtain ⟨B,_,hb⟩ := lewis W (restrict_full A (iso_full _ _ ha) L hL) p hp
  have h := Spin.Flag.positive (W*B) p hp ht hb (x*s) (mul_nonneg hx hs.le) hu
  have hz (i : ι) (hi : i ∉ L) : (A * B) i = 0 := by
    ext j
    simp [Matrix.mul_apply,show ∀ k, A i k = 0 from fun k => congrFun (hL i hi) k]
  have hT : T (A*B) d = s • T (W*B) p := by
    ext j k
    exact sum_restrict d L s hs (fun i => vv ((A*B) i) j) (fun i => vv ((A*B) i) k)
      (fun i hi => by simp [hz i hi,vv])
  have hR : R (A*B) d = s • R (W*B) p := by
    ext j k
    exact sum_restrict d L s hs (fun i => (A*B) i j) (fun i => (A*B) i k)
      (fun i hi => by simp [hz i hi])
  have h' := mul_pos (pow_pos hs 3) h
  have hR₀ : R A d = 1 := by rw [Fourth.R_sum]; exact ha
  have he : s^3 * (R (W * B) p).det = B.det^2 := by
    have he := congrArg Matrix.det hR.symm
    rw [det_smul,Fintype.card_fin,R_mul A d B,hR₀,Matrix.mul_one,det_mul,det_transpose] at he
    rw [sq]
    exact he
  rw [mul_add,← objective_mass,← hT,← hR,profile_position A d ha,profile_real law A d ha,
    Complex.ofReal_re] at h'
  apply pos_of_mul_pos_right (a := B.det^4) _ (by positivity)
  convert h' using 1
  linear_combination -x^3*(s^3*(R (W*B) p).det+B.det^2)*he

#print axioms spin_base

end RA18.Volume

