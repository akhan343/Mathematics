module
public import MF31.SevenFive
public import MF31.SevenParameters
import all MF31.SevenGraph
import all MF31.SevenRepeated
import all MF31.Dsmall

/-! # Using the squared matrix in order seven -/
@[expose] public section
namespace MF31.SevenGraph
open Matrix Finset
noncomputable section
local notation "V" => Fin 7
local notation "M" => Matrix V V ℝ

variable {A : M} {b : ℝ}

private theorem manyBound (h : IsP A) (_hb : 0 < b)
    (hm : mass A < 6*b^2) (he : ∀ i j, A i j ≤ 0 → 0 < A j i)
    (hcst : ∀ i j, A i j ≤ 0 → b^2 < cost A i j) :
    ∃ J : Finset V, J.card = 5 ∧ ∀ i ∈ J, ∀ j, 0 < A i j := by
  classical
  let w (i j : V) := if A i j ≤ 0 then cost A i j else 0
  have hw (i j : V) : 0 ≤ w i j := by unfold w; split; exact nonneg h i j; exact le_rfl
  have hw' (i j : V) : w i j + w j i ≤ cost A i j := by
    by_cases e : A i j ≤ 0
    · simp [w,e,not_le.mpr (he i j e)]
    by_cases e' : A j i ≤ 0
    · simp [w,e,e',symm A j i]
    simp [w,e,e',nonneg h i j]
  have tot : ∑ i, ∑ j, w i j ≤ 3*b^2 := by
    have t := sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun j _ => hw' i j
    simp only [sum_add_distrib] at t
    rw [sum_comm (f := fun i j => w j i)] at t
    change ∑ i, ∑ j, cost A i j < 6*b^2 at hm
    linarith only [t,hm]
  let S := univ.filter fun i => ∃ j, A i j ≤ 0
  have hc : S.card < 3 := by
    by_contra! hc
    have hne : S.Nonempty := card_pos.mp (by omega)
    have hh : ∑ _i ∈ S, b^2 < ∑ i ∈ S, ∑ j, w i j := by
      apply sum_lt_sum_of_nonempty hne
      intro i hi
      obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
      apply lt_of_lt_of_le _ (single_le_sum (fun l _ => hw i l) (mem_univ j))
      simpa only [w,hj,ite_true] using hcst i j hj
    have hh' := hh.trans_le ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => sum_nonneg (fun j _ => hw i j))).trans tot)
    simp only [sum_const,nsmul_eq_mul] at hh'
    have hn : (3 : ℝ) ≤ S.card := by exact_mod_cast hc
    nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg b)]
  have hcs : 5 ≤ Sᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨J,hs,hj⟩ := exists_subset_card_eq hcs
  refine ⟨J,hj,fun i hi j => lt_of_not_ge fun hn => ?_⟩
  exact (mem_compl.mp (hs hi)) (mem_filter.mpr ⟨mem_univ i,j,hn⟩)


private theorem square_test (A : M) (h : IsP A) (R v z b : ℝ)
    (rk : (A - R • 1).rank ≤ 4) (ht : A.trace = 3*R - 2*v)
    (hz : 0 < z) (hb : 0 < b)
    (hz' : (2*R-v)*z < R*v-1) (hb' : (2*R-v)*b-b^2 < R*v-1)
    (hb'' : 2*b < 2*R-v) (hm : mass A < 7*z^2) (hm' : mass A < 6*b^2)
    (ht' : 2*(R-v) < 5*z)
    (hp : ∀ i, ∑ j, cost A i j < (2*R-v)*A i i-(R*v-1)) : False := by
  have ha (i : V) : z < A i i := by
    have hh := (sum_nonneg (s := univ) (fun j _ => nonneg h i j)).trans_lt (hp i)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*R-v by linarith)
    linarith
  obtain ⟨k,hk⟩ : ∃ k, ∑ j, cost A k j < z^2 := by
    by_contra! he
    have hh := sum_le_sum (s := univ) fun i _ => he i
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
    change 7*z^2 ≤ mass A at hh
    exact (not_lt.mpr hh) hm
  obtain ⟨B,hB,hR,hD,hC,hE⟩ := orient h hz ha k hk R
  have hb0 (i) : z < B i i := by rw [hD]; exact ha i
  have hM : mass B < 6*b^2 := by
    change ∑ i, ∑ j, cost B i j < _
    rw [hC]
    exact hm'
  rw [← hC] at hk
  have opp := opposite hB hz hb0 k hk hE
  have big (i j : V) (hij : B i i * B j j ≤ cost B i j) (hl : B i i ≤ B j j) :
      b < B i i := by
    have hh := single_le_sum (f := cost B i) (fun j _ => nonneg hB i j) (mem_univ j)
    have hsum : ∑ j, cost B i j < (2*R-v)*B i i-(R*v-1) := by
      rw [hC,hD]; exact hp i
    have hsq : B i i * B i i < (2*R-v)*B i i-(R*v-1) :=
      (mul_le_mul_of_nonneg_left hl (hz.trans (hb0 i)).le).trans_lt
        (hij.trans_lt (hh.trans_lt hsum))
    by_contra! hn
    linarith only [hsq,hb',mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ 2*R-v-b-B i i by linarith)]
  have hcost (i j : V) (hn : B i j ≤ 0) : b^2 < cost B i j := by
    have hprod : B i i * B j j ≤ cost B i j :=
      by unfold cost; linarith only [mul_nonpos_of_nonpos_of_nonneg hn (opp i j hn).le]
    have hi : b < B i i ∧ b < B j j := by
      rcases le_total (B i i) (B j j) with hl|hl
      · have hu := big i j hprod hl
        exact ⟨hu,hu.trans_le hl⟩
      · rw [mul_comm, SevenGraph.symm] at hprod
        have hu := big j i hprod hl
        exact ⟨hu.trans_le hl,hu⟩
    exact (show b^2 < B i i * B j j by nlinarith [hi.1,hi.2]).trans_le hprod
  obtain ⟨J,hJ,hpos⟩ := manyBound hB hb hM opp hcost
  obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < Jᶜ.card by rw [card_compl,hJ,Fintype.card_fin]; decide)
  refine no_cover B hB R z (hR.trans rk) hz hb0 ?_ J hJ
    (fun i hi j _ => (hpos i hi j).le) a a (mem_compl.mp ha')
    (fun i hi => (hpos i hi a).le) (fun i hi _ => hpos i hi a)
  have heq : B.trace = A.trace := sum_congr rfl (fun i _ => hD i)
  linarith

private theorem rank_bound (A : M) (r u : ℝ) (hr : 1 ≤ r) (hu : 0 < u)
    (hc : (A - r • 1) * (A*A + u • A + 1) = 0)
    (ht : A.trace = 3*r - 2*u) (ht' : (A*A).trace = 3*r^2 + 2*(u^2-2)) :
    (A - r • 1).rank ≤ 4 := by
  let d := r^2 + u*r + 1
  have hd : 0 < d := by
    have : 0 < r := by linarith
    have : 0 < u := by linarith
    unfold d
    positivity
  let P := d⁻¹ • (A*A + u • A + 1)
  have h0 : (A - r • 1) * P = 0 := by
    rw [show P = _ from rfl,Matrix.mul_smul,hc,smul_zero]
  have hap : A * P = r • P := by
    rw [sub_mul,Matrix.smul_mul,one_mul,sub_eq_zero] at h0
    exact h0
  have hp : P * P = P := by
    have h1 : (A*A + u • A + 1) * P = d • P := by
      rw [add_mul,add_mul, Matrix.smul_mul, Matrix.mul_assoc, hap, Matrix.mul_smul, hap, one_mul,
        smul_smul r r P,smul_smul u r P,← add_smul]
      rw [show d = r*r + u*r + 1 from by simp [d,sq],add_smul (r*r + u*r) 1 P,one_smul]
    change (d⁻¹ • (A*A + u • A + 1)) * P = P
    rw [Matrix.smul_mul, h1, inv_smul_smul₀ hd.ne']
  have htr : P.trace = 3 := by
    unfold P
    rw [trace_smul,trace_add,trace_add,trace_smul,trace_one,ht,ht',
      Fintype.card_fin,smul_eq_mul,smul_eq_mul]
    norm_num
    field_simp
    unfold d
    ring
  have hrank : P.rank = 3 := by
    rw [SevenRepeated.rank_trace P hp] at htr
    exact_mod_cast htr
  have hbound := rank_mul_ge (A - r • 1) P
  rw [h0, rank_zero, hrank, Fintype.card_fin] at hbound
  omega

private theorem two_powers (A : M) (h : IsP A) (r u : ℝ)
    (hc : (A - r • 1) * (A*A + u • A + 1) = 0) :
    A*A = (r-u) • A + r • A⁻¹ + (r*u-1) • 1 ∧
    A = (r-u) • 1 + (r*u-1) • A⁻¹ + r • (A*A)⁻¹ ∧
    (A*A)*(A*A) = (r^2-(2-u^2)) • (A*A) + r^2 • (A*A)⁻¹ +
      (r^2*(2-u^2)-1) • 1 := by
  have ha : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (DSmall.full_pos h).ne')
  have hcancel (B : M) : B * A * A⁻¹ = B := by rw [Matrix.mul_assoc,ha,mul_one]
  have h1 := congrArg (fun X : M => X * A⁻¹) hc
  have h2 := congrArg (fun X : M => X * A⁻¹ * A⁻¹) hc
  simp only [sub_mul,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    mul_one,one_mul,← Matrix.mul_assoc, hcancel,ha,zero_mul] at h1 h2
  have f : A*A = (r-u) • A + r • A⁻¹ + (r*u-1) • 1 := by
    ext i j
    have hi := congrArg (fun X : M => X i j) h1
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.zero_apply] at hi ⊢
    linarith
  have g : A = (r-u) • 1 + (r*u-1) • A⁻¹ + r • (A*A)⁻¹ := by
    ext i j
    have hi := congrArg (fun X : M => X i j) h2
    rw [Matrix.mul_inv_rev]
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.zero_apply] at hi ⊢
    linarith
  refine ⟨f,g,?_⟩
  have h3 := congrArg (fun X : M => A * X) f
  have h4 := congrArg (fun X : M => (A*A) * X) f
  simp only [Matrix.mul_add,Matrix.mul_smul,hcancel,ha,mul_one,Matrix.mul_assoc] at h3 h4
  ext i j
  have h3' := congrArg (fun X : M => X i j) h3
  have h4' := congrArg (fun X : M => X i j) h4
  have hf := congrArg (fun X : M => X i j) f
  have hg := congrArg (fun X : M => X i j) g
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc] at h3' h4' hf hg ⊢
  linear_combination h4' + (r-u)*h3' - (r*u-1)*hf + r*hg

private theorem reduceGe (A : M) (h : IsP2 A) (r u : ℝ)
    (hr : 1 ≤ r) (hu : 0 < u) (hu' : u < 1)
    (hc : (A - r • 1) * (A*A + u • A + 1) = 0)
    (ht : A.trace = 3*r - 2*u) (ht' : (A*A).trace = 3*r^2 + 2*(u^2-2)) :
    0 < r-u ∧ (A - r • 1).rank ≤ 4 ∧ (∀ i, r-u < A i i) ∧
    A.trace = r + 2*(r-u) ∧ mass A < 10*(r-u)^2 ∧
    A*A = (r-u) • A + r • A⁻¹ + (r*u-1) • 1 := by
  have hr0 : 0 < r := by linarith
  have hu2 : u^2 < 1 := by nlinarith
  obtain ⟨f,g,f2⟩ := two_powers A h.1 r u hc
  obtain ⟨_,_,he⟩ := SevenRepeated.reverse A h.1 r u hr0 hc ht ht'
  rw [← Matrix.mul_inv_rev] at he
  have htr : (A*A).trace = 3*r^2 - 2*(2-u^2) := by linarith
  have htr' : ((A*A)⁻¹).trace = 3/(r^2) - 2*(2-u^2) := by
    rw [he,div_eq_mul_inv,inv_pow]
    ring
  have hinv := DSmall.tr_pos h.2.inv
  rw [htr'] at hinv
  have hscale : r^2 * (2-u^2) < 3/2 := by
    field_simp at hinv
    linarith
  have hm : mass (A*A) = 2*(3*(r^2-(2-u^2))^2+2*(1-(2-u^2)^2)) := by
    rw [SevenRepeated.mass_eq,f2,trace_add,trace_add,trace_smul,trace_smul,
      trace_smul,trace_one,Fintype.card_fin,htr,htr']
    simp only [smul_eq_mul,Nat.cast_ofNat]
    field_simp
    ring
  have hpos := SevenRepeated.mass_pos _ h.2
  rw [hm] at hpos
  have hwide : 1+2*(1-u^2) < r^2 := by
    by_contra! hle
    have hs : (r^2-(2-u^2))^2 ≤ (1-u^2)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ r^2-1 by nlinarith)
        (show 0 ≤ 1+2*(1-u^2)-r^2 by linarith)]
    nlinarith [mul_pos (show 0 < 1-u^2 by linarith) (show 0 < 3+u^2 by positivity)]
  have hru : 1 < r*u := by
    have hh : 1/2 < u^2 := by
      nlinarith [mul_nonneg (show 0 ≤ r^2-1 by nlinarith) (show 0 ≤ 2-u^2 by linarith)]
    have hs : 1 < (r*u)^2 := by
      linarith only [mul_lt_mul_of_pos_right hwide (pow_pos hu 2),
        mul_pos (show 0 < 1-u^2 by linarith) (show 0 < 2*u^2-1 by linarith)]
    nlinarith [mul_pos hr0 hu]
  have rk := rank_bound A r u hr hu hc ht ht'
  refine ⟨by linarith,rk,?_,by linarith,?_,f⟩
  · intro i
    have hi := congrArg (fun X : M => X i i) g
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq] at hi
    linarith only [hi,mul_pos (sub_pos.mpr hru) (DSmall.diag_pos h.1.inv i),
      mul_pos hr0 (DSmall.diag_pos h.2.inv i)]
  by_cases heps : 1-u^2 < (r-u)^2
  · rw [SevenRepeated.mass_eq,ht,ht']
    linarith
  obtain ⟨z,b,hz,hb,hz',hb',hb'',hm1,hm2,hz5⟩ :=
    SevenParameters.thresholds r u hr hu hu' hscale (by linarith) (le_of_not_gt heps)
  have rk' : (A*A - r^2 • 1).rank ≤ 4 := by
    have eq : A*A - r^2 • 1 = (A-r • 1)*(A+r • 1) := by
      rw [Matrix.sub_mul,Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.smul_mul,Matrix.mul_smul,one_mul,one_mul,mul_one,smul_smul,sq]
      abel
    rw [eq]
    exact (rank_mul_le_left _ _).trans rk
  exfalso
  refine square_test (A*A) h.2 (r^2) (2-u^2) z b rk' htr hz hb hz' hb' hb''
    (hm.trans_lt hm1) (by linarith) hz5 ?_
  intro i
  have hs : ∑ j, cost (A*A) i j =
      (A*A) i i * (A*A).trace - ((A*A)*(A*A)) i i := by
    simp only [cost,Finset.sum_sub_distrib,Matrix.trace,Matrix.diag_apply,Finset.mul_sum,
      Matrix.mul_apply]
  rw [hs,f2,htr]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq]
  linarith only [mul_pos (pow_pos hr0 2) (DSmall.diag_pos h.2.inv i)]

/-- In the remaining parameter range it suffices to treat a signed
matrix with fewer than five diagonal lower bounds squared in total
over the unordered principal pairs. -/
theorem reduce_repeated (A : M) (h : IsP2 A) (r u : ℝ)
    (hr : 0 < r) (hu : 0 < u) (hu' : u < 2)
    (hc : (A - r • 1) * (A*A + u • A + 1) = 0)
    (ht : A.trace = 3*r - 2*u) (ht' : (A*A).trace = 3*r^2 + 2*(u^2-2)) :
    ∃ (B : M) (s d g : ℝ), IsP B ∧ 0 < s ∧ 0 < d ∧ (B - s • 1).rank ≤ 4 ∧
      (∀ i, d < B i i) ∧ B.trace = s + 2*d ∧ mass B < 10*d^2 ∧
      B*B = d • B + s • B⁻¹ + g • 1 := by
  rcases lt_or_ge u 1 with h1|h1
  · rcases le_total 1 r with hle | hle
    · exact ⟨A,r,r-u,r*u-1,h.1,hr,reduceGe A h r u hle hu h1 hc ht ht'⟩
    obtain ⟨hi,ht1,ht2⟩ := SevenRepeated.reverse A h.1 r u hr hc ht ht'
    exact ⟨A⁻¹,r⁻¹,r⁻¹-u,r⁻¹*u-1,h.inv.1,inv_pos.mpr hr,
      reduceGe A⁻¹ h.inv r⁻¹ u ((one_le_inv₀ hr).mpr hle) hu h1 hi ht1 ht2⟩
  exact (seven_repeated A h r u hr h1 hu' hc ht ht').elim

end
end MF31.SevenGraph
