module
public import RA18.Direct
@[expose] public section

/-! A pivot in a rank-three projection. The Schur complement
has a rank-one loss which can be covered by two diagonal allowances. -/

open Matrix Finset
noncomputable section
namespace RA18.Anchor
variable {ι : Type} [Fintype ι]

def rem (P : Matrix ι ι ℝ) (i : ι) : Matrix ι ι ℝ :=
  Matrix.of fun j k => P j k - P i j * P i k / P i i

omit [Fintype ι] in
lemma rem_apply (P : Matrix ι ι ℝ) (i j k) :
    rem P i j k = P j k - P i j * P i k / P i i := rfl

lemma rem_square (P : Matrix ι ι ℝ) (hy : ∀ j k, P j k = P k j)
    (h2 : P * P = P) (i : ι) (hp : 0 < P i i) :
    rem P i * rem P i = rem P i := by
  have h (j k) : ∑ l, P j l * P l k = P j k :=
    congrArg (fun M : Matrix ι ι ℝ => M j k) h2
  ext j k
  rw [Matrix.mul_apply]
  have eq (l) : rem P i j l * rem P i l k = P j l * P l k -
      (P i j / P i i) * (P i l * P l k) - (P i k / P i i) * (P j l * P l i) +
      (P i j * P i k / (P i i)^2) * (P i l * P l i) := by
    simp only [rem_apply,hy l i]
    ring
  simp_rw [eq]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
    h,h,h,h,hy j i,rem_apply]
  field_simp
  ring

lemma projector_psd (P : Matrix ι ι ℝ) (hy : ∀ j k, P j k = P k j)
    (h2 : P * P = P) : P.PosSemidef := by
  have ht : Pᴴ = P := by ext i j; simp [hy i j]
  simpa only [ht,h2] using posSemidef_conjTranspose_mul_self P

lemma off_sq (P : Matrix ι ι ℝ) (hy : ∀ j k, P j k = P k j) (h2 : P * P = P) (i : ι) :
    ∑ j, (P i j)^2 = P i i := by
  have h : ∑ j, P i j * P j i = P i i :=
    congrArg (fun M : Matrix ι ι ℝ => M i i) h2
  exact (sum_congr rfl fun j _ => by rw [sq,hy i j]).trans h

lemma off_sum [DecidableEq ι] (i : ι) (f : ι → ℝ) :
    ∑ j : {j // j ≠ i}, f j.val = (∑ j, f j) - f i := by
  rw [← sum_subtype (univ.erase i) (by simp) f,sum_erase_eq_sub (mem_univ i)]

lemma off_rem [DecidableEq ι] (P : Matrix ι ι ℝ) (hy : ∀ j k, P j k = P k j)
    (h2 : P * P = P) (htr : P.trace = 3) (i : ι) (hp : 0 < P i i) :
    ((rem P i).submatrix (Subtype.val : {j // j ≠ i} → ι) Subtype.val).trace = 2 := by
  change ∑ j : {j // j ≠ i}, (rem P i) j.val j.val = 2
  rw [off_sum i (fun j => rem P i j j)]
  simp only [rem_apply,← sq,sum_sub_distrib,← sum_div]
  rw [off_sq P hy h2]
  change P.trace - P i i / P i i - (P i i - (P i i)^2 / P i i) = 2
  rw [htr]
  field_simp
  ring

def allowance (P : Matrix ι ι ℝ) (w : ι → ℝ) (i j : ι) :=
  w j + (2*w i / (P i i-w i) / P i i) * (P i j)^2

lemma budget [DecidableEq ι] (P : Matrix ι ι ℝ) (hy : ∀ j k, P j k = P k j)
    (h2 : P * P = P) (w : ι → ℝ) (i : ι)
    (hwi : 0 < w i) (hs : ∑ j, w j < 1) (hp : w i < P i i)
    (h : w i + 2*w i*(1-w i)/(1-(∑ j,w j)+3*w i) ≤ P i i) :
    ∑ j : {j // j ≠ i}, allowance P w i j.val ≤ 1 := by
  have hpi := hwi.trans hp
  have hden : 0 < 1-(∑ j,w j)+3*w i := by linarith
  have hpw := sub_pos.mpr hp
  have hb := (div_le_iff₀ hden).mp (le_sub_left_of_add_le h)
  unfold allowance
  rw [sum_add_distrib,off_sum i w,← mul_sum,off_sum i (fun j => (P i j)^2),off_sq P hy h2]
  have he : 2*w i / (P i i-w i) / P i i * (P i i-(P i i)^2) =
      2*w i*(1-P i i)/(P i i-w i) := by
    field_simp
  rw [he]
  apply add_le_of_le_sub_left
  rw [div_le_iff₀ hpw]
  linarith only [hb]

lemma choose_pair [DecidableEq ι] (P : Matrix ι ι ℝ) (hy : ∀ j k, P j k = P k j)
    (h2 : P * P = P) (htr : P.trace = 3) (i : ι) (hp : 0 < P i i)
    (d : ι → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hs : ∑ j : {j // j ≠ i}, d j.val ≤ 1) :
    ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ ∀ y z : ℝ,
      0 ≤ (rem P i j j - d j)*y^2 + 2*rem P i j k*y*z + (rem P i k k - d k)*z^2 := by
  let v := (Subtype.val : {j // j ≠ i} → ι)
  have hh (j k) : rem P i j k = rem P i k j := by rw [rem_apply,rem_apply,hy j k,mul_comm]
  have hr := rem_square P hy h2 i hp
  have hr' : (1-rem P i).PosSemidef := by
    apply projector_psd
    · intro j k
      by_cases h : j = k
      · subst k; rfl
      simp [hh j k,h,Ne.symm h]
    · rw [sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,hr,sub_self,sub_zero]
  have hr'' : (1-(rem P i).submatrix v v).PosSemidef := by
    have hu : (1 : Matrix ι ι ℝ).submatrix v v = 1 := by
      ext j k
      simp [Matrix.one_apply,v,Subtype.val_inj]
    rw [← hu]
    exact hr'.submatrix v
  obtain ⟨e,he⟩ := Direct.fractional_pair_psd ((rem P i).submatrix v v)
    ((projector_psd _ hh hr).submatrix v) hr'' (off_rem P hy h2 htr i hp)
    (fun j => d j.val) (fun j => hd _) hs
  have h01 : e 0 ≠ e 1 := e.injective.ne (by norm_num)
  refine ⟨(e 0).val,(e 1).val,(e 0).property,(e 1).property,
    fun h => h01 (Subtype.ext h),fun y z => ?_⟩
  have he' := (posSemidef_iff_dotProduct_mulVec.mp he).2 ![y,z]
  simp [star_trivial,dotProduct,mulVec,Fin.sum_univ_succ,h01,v,
    hh (e 1).val (e 0).val] at he'
  linarith only [he']

set_option maxHeartbeats 600000 in
lemma schur {p u : ℝ} (hp : 0 < p) (hu : 0 < u) (h : u < p) (a b c d e x y z : ℝ)
    (hpair : 0 ≤ (c-a*a/p-2*u/(p-u)/p*a^2)*y^2 +
      2*(d-a*b/p)*y*z + (e-b*b/p-2*u/(p-u)/p*b^2)*z^2) :
    0 ≤ (p-u)*x^2 + 2*a*x*y + 2*b*x*z + c*y^2 + 2*d*y*z + e*z^2 := by
  have h₁ := div_nonneg (sq_nonneg ((p-u)*x+a*y+b*z)) (sub_pos.mpr h).le
  have h₂ := mul_nonneg (div_nonneg (div_nonneg hu.le (sub_pos.mpr h).le) hp.le)
    (sq_nonneg (a*y-b*z))
  refine (add_nonneg (add_nonneg hpair h₁) h₂).trans_eq ?_
  have h' := sub_pos.mpr h
  field_simp
  ring

omit [Fintype ι] in
lemma triple (U : Frame ι 3) (w : ι → ℝ) (P : Matrix ι ι ℝ)
    (he : U * Uᵀ = P) (hy : ∀ j k, P j k = P k j)
    (i j k : ι) (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    (h : ∀ x y z : ℝ,
      0 ≤ (P i i-w i)*x^2 + 2*P i j*x*y + 2*P i k*x*z +
        (P j j-w j)*y^2 + 2*P j k*y*z + (P k k-w k)*z^2) :
    ∃ e : Fin 3 ↪ ι, ((rows U e * (rows U e)ᵀ) - diagonal (w ∘ e)).PosSemidef := by
  let e : Fin 3 ↪ ι := ⟨![i,j,k],by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hji,hki,hjk,hji.symm,hki.symm,hjk.symm]⟩
  have hm : rows U e * (rows U e)ᵀ = P.submatrix e e := by
    rw [← he,submatrix_mul U Uᵀ e id e Function.bijective_id]
    rfl
  refine ⟨e,?_⟩
  rw [hm]
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · rw [isHermitian_iff_isSymm]
    ext a b
    by_cases hab : a = b
    · subst b; simp
    simp [hy (e a) (e b),hab,Ne.symm hab]
  intro x
  simp [star_trivial,dotProduct,mulVec,Fin.sum_univ_succ,show e 0 = i from rfl,
    show e 1 = j from rfl,show e 2 = k from rfl,hy j i,hy k i,hy k j]
  linarith only [h (x 0) (x 1) (x 2)]

theorem pivot (U : Frame ι 3) (ho : ortho U) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i < 1)
    (hbad : ∀ e : Fin 3 ↪ ι, ¬ ((rows U e * (rows U e)ᵀ) - diagonal (w ∘ e)).PosSemidef)
    (i : ι) : (U * Uᵀ) i i < w i + 2*w i*(1-w i)/(1-(∑ j,w j)+3*w i) := by
  classical
  let P := U * Uᵀ
  have h2 : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc,Matrix.mul_assoc U Uᵀ U,show Uᵀ * U = 1 from ho,
      Matrix.mul_one]
  have htr : P.trace = 3 := by
    unfold P
    rw [trace_mul_comm,show Uᵀ * U = 1 from ho]
    simp
  have hy (j k) : P j k = P k j := by simp [P,Matrix.mul_apply,mul_comm]
  have hi := hw i
  have hu : w i < 1 :=
    (single_le_sum (s := univ) (f := w) (fun j _ => (hw j).le) (mem_univ i)).trans_lt hs
  by_contra! h
  have hp : w i < P i i := by
    apply lt_of_lt_of_le _ h
    have hden : 0 < 1-(∑ j,w j)+3*w i := by linarith
    have hnum := sub_pos.mpr hu
    exact lt_add_of_pos_right _ (by positivity)
  have hd (j) : 0 ≤ allowance P w i j := by
    unfold allowance
    have := hw j
    have := hi.trans hp
    have := sub_pos.mpr hp
    positivity
  obtain ⟨j,k,hji,hki,hjk,hp'⟩ := choose_pair P hy h2 htr i (hi.trans hp)
    _ hd (budget P hy h2 w i hi hs hp h)
  have h3 : ∀ x y z : ℝ,
      0 ≤ (P i i-w i)*x^2 + 2*P i j*x*y + 2*P i k*x*z +
        (P j j-w j)*y^2 + 2*P j k*y*z + (P k k-w k)*z^2 := by
    intro x y z
    apply schur (hi.trans hp) hi hp
    specialize hp' y z
    unfold allowance at hp'
    simp only [rem_apply] at hp'
    linarith only [hp']
  obtain ⟨e,he⟩ := triple U w P rfl hy i j k hji hki hjk h3
  exact hbad e he

#print axioms pivot
end RA18.Anchor
