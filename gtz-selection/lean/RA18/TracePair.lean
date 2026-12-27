module
public import RA18.Anchor
@[expose] public section
/-! A strengthened necessary condition for failure of weighted
two-row selection on five slots. The normalized entrywise-square
matrix has two nonpositive directions. Its diagonal then obeys a
strictly stronger trace restriction than the rank bound alone. -/
open Finset Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace RA18.TracePair
variable {ι : Type} [Fintype ι]

def a (L : Matrix ι ι ℝ) (w : ι → ℝ) (i : ι) : ℝ := max (L i i - w i) 0

private lemma perpendicular (hn : Fintype.card ι = 5) (X : Frame ι 3) :
    ∃ y z : ι → ℝ, Xᵀ *ᵥ y = 0 ∧ Xᵀ *ᵥ z = 0 ∧ y ⬝ᵥ y = 1 ∧ z ⬝ᵥ z = 1 ∧ y ⬝ᵥ z = 0 := by
  obtain ⟨C,hc,hk⟩ := kernel_frame (k := 2) X (by omega)
  let Z := normalizeFrame C
  have hz : Zᵀ * Z = 1 := normalized hc
  have he : Xᵀ * Z = 0 := by unfold Z normalizeFrame; rw [← Matrix.mul_assoc,hk,Matrix.zero_mul]
  refine ⟨Zᵀ 0,Zᵀ 1,?_,?_,?_,?_,?_⟩
  · ext i
    exact congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ => M i 0) he
  · ext i
    exact congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ => M i 1) he
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hz
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hz
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hz

private lemma bess {y z : ι → ℝ} (hy : y ⬝ᵥ y = 1) (hz : z ⬝ᵥ z = 1)
    (hyz : y ⬝ᵥ z = 0) (u : ι → ℝ) : (u ⬝ᵥ y)^2 + (u ⬝ᵥ z)^2 ≤ u ⬝ᵥ u := by
  have h := self_nn (u - (u ⬝ᵥ y) • y - (u ⬝ᵥ z) • z)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm z y,dotProduct_comm y u,dotProduct_comm z u,hy,hz,hyz] at h
  linarith only [h]

private lemma energy_sum (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = ∑ i, (B i ⬝ᵥ x)^2 := by
  rw [←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  simp only [dotProduct,mulVec,sq]

private lemma bound_sum (B : Matrix ι ι ℝ) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i)
    (hh : ∀ x, x ⬝ᵥ ((B * Bᵀ) *ᵥ x) ≤ 2 * ∑ i, d i * (x i)^2)
    (z : ι → ℝ) (hz : z ⬝ᵥ z = 1) :
    ∑ i, (B i ⬝ᵥ z)^2 / d i ≤ 2 := by
  let x i := (B i ⬝ᵥ z) / d i
  let K := ∑ i, (B i ⬝ᵥ z)^2 / d i
  have h1 : ∑ i, d i * (x i)^2 = K := by
    refine sum_congr rfl fun i _ => ?_
    have hi := hd i
    unfold x
    field_simp
  have h2 : (Bᵀ *ᵥ x) ⬝ᵥ z = K := by
    rw [mulVec_transpose,← dotProduct_mulVec]
    refine sum_congr rfl fun i _ => ?_
    change ((B i ⬝ᵥ z)/d i)*(B i ⬝ᵥ z) = _
    ring
  have h3 := hh x
  rw [h1,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose] at h3
  have h4 := Direct.cs (Bᵀ *ᵥ x) z
  rw [hz,h2,mul_one] at h4
  change K ≤ 2
  nlinarith only [h3,h4]

private lemma norm_estimate (hn : Fintype.card ι = 5) (B : Matrix ι ι ℝ) (d : ι → ℝ)
    (hb : ∀ i, B i ⬝ᵥ B i = d i) {r : ℝ} (hr : 0 < r) (hd : ∀ i, r ≤ d i)
    (hh : ∀ x, x ⬝ᵥ ((B * Bᵀ) *ᵥ x) ≤ 2 * ∑ i, d i * (x i)^2)
    (y z : ι → ℝ) (hy : y ⬝ᵥ y = 1) (hz : z ⬝ᵥ z = 1) (hyz : y ⬝ᵥ z = 0) :
    r + (∑ i, (B i ⬝ᵥ y)^2) + (∑ i, (B i ⬝ᵥ z)^2) ≤ ∑ i, d i := by
  have hp (i) := hr.trans_le (hd i)
  have h1 := bound_sum B d hp hh y hy
  have h2 := bound_sum B d hp hh z hz
  have hi (i) : r*(1-(B i ⬝ᵥ y)^2/d i-(B i ⬝ᵥ z)^2/d i) +
      (B i ⬝ᵥ y)^2 + (B i ⬝ᵥ z)^2 ≤ d i := by
    have hu := (bess hy hz hyz (B i)).trans_eq (hb i)
    have hv := mul_nonneg (sub_nonneg.mpr (hd i)) (sub_nonneg.mpr hu)
    have hdi := hp i
    field_simp
    linarith only [hv]
  have hs := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_sub_distrib,
    sum_const,card_univ,hn,nsmul_eq_mul] at hs
  norm_num at hs
  linarith only [hs,mul_le_mul_of_nonneg_left h1 hr.le,mul_le_mul_of_nonneg_left h2 hr.le]



private lemma expansion (N : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (N *ᵥ x) = ∑ i, ∑ j, x i * (N i j * x j) := by
  simp only [dotProduct,mulVec,mul_sum]

private lemma signed_est (N : Matrix ι ι ℝ) (hn : ∀ i j, 0 ≤ N i j)
    (hc : ∀ x, x ⬝ᵥ (N *ᵥ x) ≤ x ⬝ᵥ x) (x : ι → ℝ) :
    2 * (∑ i, N i i * (x i)^2) ≤ x ⬝ᵥ (N *ᵥ x) + x ⬝ᵥ x := by
  let u := fun i => |x i|
  have hu : u ⬝ᵥ u = x ⬝ᵥ x := by simp [u,dotProduct,← sq]
  have hh := (hc u).trans_eq hu
  apply le_trans _ (add_le_add le_rfl hh)
  rw [expansion,expansion,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  have he (j) (_ : j ∈ univ) : 0 ≤ x i*(N i j*x j)+u i*(N i j*u j) := by
    have ha := neg_le_abs (x i*(N i j*x j))
    rw [abs_mul,abs_mul,abs_of_nonneg (hn i j)] at ha
    unfold u
    linarith only [ha]
  apply le_trans _ (single_le_sum he (mem_univ i))
  have hid : u i * (N i i * u i) = N i i*(x i)^2 := by
    rw [mul_left_comm,← sq]; exact congrArg (fun z => N i i*z) (sq_abs (x i))
  rw [hid]
  linarith only

private lemma on_kernel (N : Matrix ι ι ℝ) (X : Frame ι 3)
    (b : ι → ℝ) (he : ∀ i j, N i j = (X i ⬝ᵥ X j) - b i*b j)
    (x : ι → ℝ) (hx : Xᵀ *ᵥ x = 0) : x ⬝ᵥ (N *ᵥ x) ≤ 0 := by
  have hm : N *ᵥ x = (X * Xᵀ) *ᵥ x - (b ⬝ᵥ x) • b := by
    ext i
    change (∑ j, N i j*x j) = (∑ j, (X*Xᵀ) i j*x j) - (∑ j, b j*x j)*b i
    rw [sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [he]
    change ((X i ⬝ᵥ X j)-_)*_ = (X i ⬝ᵥ X j)*_ - _
    ring
  rw [hm,← mulVec_mulVec,hx,mulVec_zero,zero_sub,dotProduct_neg,dotProduct_smul,
    smul_eq_mul,dotProduct_comm b x]
  exact neg_nonpos.mpr (mul_self_nonneg _)

variable [DecidableEq ι]

/-- A nonnegative symmetric contraction N on five slots, nonpositive on
a two-plane, has diagonal sum at most two after deleting one slot. -/
theorem trace_erase (hn : Fintype.card ι = 5) (N : Matrix ι ι ℝ)
    (hy : ∀ i j, N i j = N j i) (hN : ∀ i j, 0 ≤ N i j)
    (hc : ∀ x, x ⬝ᵥ (N *ᵥ x) ≤ x ⬝ᵥ x) (X : Frame ι 3)
    (b : ι → ℝ) (he : ∀ i j, N i j = (X i ⬝ᵥ X j) - b i*b j) :
    ∃ j, ∑ i ∈ univ.erase j, N i i ≤ 2 := by
  obtain ⟨y,z,hky,hkz,hu,hv,horth⟩ := perpendicular hn X
  have hn' : (univ : Finset ι).Nonempty := card_pos.mp (by rw [card_univ,hn]; omega)
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => N i i) hn'
  refine ⟨j,?_⟩
  let M := 1-N
  have hm : M.PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    have hh : N.IsHermitian := by ext i k; simp [hy i k]
    exact ⟨isHermitian_one.sub hh,fun x => by
      rw [star_trivial,sub_mulVec,one_mulVec,dotProduct_sub]; exact sub_nonneg.mpr (hc x)⟩
  let B := CFC.sqrt M
  have hb : Bᵀ = B := isHermitian_iff_isSymm.mp
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).1
  have hmul : B * B = M := CFC.sqrt_mul_sqrt_self M hm.nonneg
  let d i := 1-N i i
  have hdiag (i) : B i ⬝ᵥ B i = d i := by
    change (B * Bᵀ) i i = _
    rw [hb,hmul]
    simp [M,d]
  have hbound (x : ι → ℝ) : x ⬝ᵥ ((B * Bᵀ) *ᵥ x) ≤ 2 * ∑ i, d i*(x i)^2 := by
    rw [hb,hmul]
    have h1 := signed_est N hN hc x
    have hdot : x ⬝ᵥ x = ∑ i, (x i)^2 := by simp [dotProduct,sq]
    simp only [M,d,sub_mulVec,one_mulVec,dotProduct_sub,sub_mul,one_mul,sum_sub_distrib]
    linarith only [h1,hdot]
  have hsum (x : ι → ℝ) (hx : Xᵀ *ᵥ x = 0) (hxx : x ⬝ᵥ x = 1) :
      1 ≤ ∑ i, (B i ⬝ᵥ x)^2 := by
    rw [← energy_sum,hb,hmul]
    simp only [M,sub_mulVec,one_mulVec,dotProduct_sub,hxx]
    linarith only [on_kernel N X b he x hx]
  have hmain : d j + (∑ i, (B i ⬝ᵥ y)^2) + (∑ i, (B i ⬝ᵥ z)^2) ≤ ∑ i, d i := by
    rcases le_or_gt (d j) 0 with hd|hd
    · rw [add_assoc,← sum_add_distrib]
      exact add_le_of_nonpos_of_le hd (sum_le_sum fun i _ => (bess hu hv horth (B i)).trans_eq (hdiag i))
    exact norm_estimate hn B d hdiag hd (fun i => sub_le_sub_left (hj i (mem_univ i)) 1)
      hbound y z hu hv horth
  unfold d at hmain
  rw [sum_sub_distrib,sum_const,card_univ,hn,nsmul_eq_mul] at hmain
  rw [sum_erase_eq_sub (mem_univ j)]
  norm_num at hmain
  linarith only [hmain,hsum y hky hu,hsum z hkz hv]


omit [DecidableEq ι] in
private lemma peel (L : Matrix ι ι ℝ) (hs : ∀ i j, L i j = L j i)
    (hi : L * L = L) (ht : 0 < L.trace) :
    ∃ (u : ι → ℝ) (R : Matrix ι ι ℝ), (∀ i j, R i j = R j i) ∧ R * R = R ∧
      R.trace = L.trace - 1 ∧ ∀ i j, L i j = u i * u j + R i j := by
  have hp : ∃ i, 0 < L i i := by
    by_contra! hh
    exact ht.not_ge (sum_nonpos fun i _ => hh i)
  obtain ⟨k,hk⟩ := hp
  let u i := L k i / Real.sqrt (L k k)
  refine ⟨u,Anchor.rem L k,?_,Anchor.rem_square L hs hi k hk,?_,?_⟩
  · intro i j
    rw [Anchor.rem_apply,Anchor.rem_apply,hs i j,mul_comm]
  · simp only [Matrix.trace,diag_apply,Anchor.rem_apply,sum_sub_distrib,← sq,← sum_div,
      Anchor.off_sq _ hs hi,div_self hk.ne']
  intro i j
  unfold u
  rw [Anchor.rem_apply,div_mul_div_comm,← sq,Real.sq_sqrt hk.le]
  ring

omit [DecidableEq ι] in
private lemma factors (L : Matrix ι ι ℝ) (hs : ∀ i j, L i j = L j i)
    (hi : L * L = L) (ht : L.trace = 2) :
    ∃ X : Frame ι 3, ∀ i j, (L i j)^2 = X i ⬝ᵥ X j := by
  obtain ⟨u,R,hR,hR2,hRt,hE⟩ := peel L hs hi (by linarith)
  obtain ⟨v,W,hW,hW2,hWt,hF⟩ := peel R hR hR2 (by linarith)
  have hz : W = 0 := (Anchor.projector_psd _ hW hW2).trace_eq_zero_iff.mp (by linarith)
  let X : Frame ι 3 := Matrix.of fun i => ![(u i)^2,(v i)^2,Real.sqrt 2 * u i * v i]
  refine ⟨X,fun i j => ?_⟩
  rw [hE,hF,hz]
  simp [X,dotProduct,Fin.sum_univ_three]
  have hh := congrArg (fun s : ℝ => s*u i*u j*v i*v j) (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))
  linarith only [hh]

omit [DecidableEq ι] in
private lemma row_contraction (B : Matrix ι ι ℝ) (hs : ∀ i j, B i j = B j i)
    (hn : ∀ i j, 0 ≤ B i j) (r : ι → ℝ)
    (hr : ∀ i, (∑ j, B i j) * (r i)^2 ≤ 1)
    (x : ι → ℝ) :
    ∑ i, ∑ j, x i * (r i * B i j * r j * x j) ≤ x ⬝ᵥ x := by
  let F i j := B i j * (r i * x i)^2
  have hh : ∑ i, ∑ j, F i j ≤ x ⬝ᵥ x := by
    refine sum_le_sum fun i _ => ?_
    simp only [F,← sum_mul,mul_pow,← mul_assoc,← sq]
    exact (mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)).trans_eq (one_mul _)
  have he : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := sum_comm
  have hterm (i j) : 2*(x i*(r i*B i j*r j*x j)) ≤ F i j + F j i := by
    unfold F
    rw [hs j i]
    linarith only [mul_nonneg (hn i j) (sq_nonneg (r i*x i-r j*x j))]
  have hall := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hterm i j
  simp only [sum_add_distrib,← mul_sum,he] at hall
  simp only [← mul_sum]
  linarith only [hall,hh]


omit [Fintype ι] in
private lemma pair_off (L : Matrix ι ι ℝ) (hs : ∀ i j, L i j = L j i)
    (w : ι → ℝ) (hb : ∀ e : Fin 2 ↪ ι, ¬ ((L - Matrix.diagonal w).submatrix e e).PosSemidef)
    {i j} (hij : i ≠ j) (ha : w i < L i i) (_hp : w j < L j j) :
    (L i i - w i)*(L j j - w j) ≤ (L i j)^2 := by
  by_contra! hlt
  let e : Fin 2 ↪ ι := ⟨![i,j],by
    intro k l
    fin_cases k <;> fin_cases l <;> simp [hij,hij.symm]⟩
  apply hb e
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · have h1 : L.IsHermitian := by ext k l; simp [hs k l]
    have h2 : (Matrix.diagonal w).IsHermitian := by
      ext k l
      by_cases he : k = l
      · subst l; simp
      simp [he,Ne.symm he]
    exact (h1.sub h2).submatrix e
  intro x
  simp [star_trivial,dotProduct,mulVec,Fin.sum_univ_succ,submatrix_apply,show e 0 = i from rfl,
    show e 1 = j from rfl,hs j i,hij,hij.symm]
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr ha)
  linarith only [sq_nonneg ((L i i - w i)*x 0 + L i j*x 1),
    mul_le_mul_of_nonneg_right hlt.le (sq_nonneg (x 1))]

private lemma fracsum (L : Matrix ι ι ℝ) (hs : ∀ i j, L i j = L j i)
    (hi : L * L = L) (ht : L.trace = 2) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hb : ∀ e : Fin 2 ↪ ι, ¬ ((L - Matrix.diagonal w).submatrix e e).PosSemidef) :
    (∑ i, a L w i) ≤ 1 := by
  have hL := Anchor.projector_psd L hs hi
  have hI : (1-L).PosSemidef := by
    apply Anchor.projector_psd
    · intro i j
      by_cases h : i = j
      · subst j; rfl
      simp [hs i j,h,Ne.symm h]
    · rw [sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]
  by_contra! h
  obtain ⟨i,j,hij,hu,hv,hlt⟩ :=
    Direct.fractional_pair_strict L hL hI ht.le w (fun j => (hw j).le) h
  exact hlt.not_ge (pair_off L hs w hb hij hu hv)

omit [DecidableEq ι] in
private lemma clamped (L : Matrix ι ι ℝ) (hs : ∀ i j, L i j = L j i)
    (hi : L * L = L) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (i) :
    0 ≤ a L w i ∧ a L w i ≤ L i i ∧ (0 < L i i → a L w i < L i i) := by
  have hn : 0 ≤ L i i := (sum_nonneg (fun _ _ => sq_nonneg _)).trans_eq (Anchor.off_sq L hs hi i)
  exact ⟨le_max_right _ _,max_le (sub_le_self _ (hw i).le) hn,
    fun hp => max_lt (sub_lt_self _ (hw i)) hp⟩

private lemma positive (L : Matrix ι ι ℝ) (hs : ∀ i j, L i j = L j i)
    (hi : L * L = L) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hb : ∀ e : Fin 2 ↪ ι, ¬ ((L - Matrix.diagonal w).submatrix e e).PosSemidef) (i j) :
    0 ≤ (L i j)^2 - a L w i * a L w j := by
  apply sub_nonneg.mpr
  by_cases h : i = j
  · subst j
    obtain ⟨hp,hq,_⟩ := clamped L hs hi w hw i
    rw [sq]
    exact mul_self_le_mul_self hp hq
  by_cases ha : w i < L i i
  · by_cases hp : w j < L j j
    · rw [a,a,max_eq_left (sub_nonneg.mpr ha.le),max_eq_left (sub_nonneg.mpr hp.le)]
      exact pair_off L hs w hb h ha hp
    unfold a
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hp)),mul_zero]
    exact sq_nonneg _
  unfold a
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt ha)),zero_mul]
  exact sq_nonneg _

private lemma diagonal_value {q v S : ℝ} (hv : 0 ≤ v) (hvq : v ≤ q)
    (hp : 0 < q → v < q) (hS : S ≤ 1) :
    (Real.sqrt (q-v*S))⁻¹*(q^2-v*v)*(Real.sqrt (q-v*S))⁻¹ =
    (q+v)/(1+(1-S)*v/(q-v)) := by
  rcases (hv.trans hvq).eq_or_lt with h|h
  · have he : v = 0 := by linarith
    simp [he,← h]
  have hd := sub_pos.mpr (hp h)
  have hu : 0 < q-v*S := by linarith only [hd,mul_le_mul_of_nonneg_left hS hv]
  have he : 1+(1-S)*v/(q-v) = (q-v*S)/(q-v) := by field_simp; ring
  rw [he,mul_right_comm,←sq,inv_pow,Real.sq_sqrt hu.le]
  field_simp
  ring


/-- Quantitative obstruction for a rank-two projection on five slots.
The formula also handles zero diagonal entries. -/
theorem bound (hn : Fintype.card ι = 5) (L : Matrix ι ι ℝ) (hs : ∀ i j, L i j = L j i)
    (hi : L * L = L) (ht : L.trace = 2) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hb : ∀ e : Fin 2 ↪ ι, ¬ ((L - Matrix.diagonal w).submatrix e e).PosSemidef) :
    (∑ i, a L w i) ≤ 1 ∧ ∃ j, ∑ i ∈ univ.erase j,
      (L i i + a L w i) / (1 + (1 - ∑ k, a L w k) * a L w i / (L i i - a L w i)) ≤ 2 := by
  let S := ∑ k, a L w k
  have hS : S ≤ 1 := fracsum L hs hi ht w hw hb
  let B := Matrix.of fun i j => (L i j)^2 - a L w i * a L w j
  have hB (i j) : 0 ≤ B i j := positive L hs hi w hw hb i j
  have hsym (i j) : B i j = B j i := by simp only [B,of_apply,hs i j,mul_comm (a L w i)]
  let r i := (Real.sqrt (L i i - a L w i*S))⁻¹
  have hsum (i) : ∑ j, B i j = L i i - a L w i*S := by
    simp only [B,of_apply,sum_sub_distrib,← mul_sum,S,Anchor.off_sq L hs hi i]
  have hr (i) : (∑ j, B i j)*(r i)^2 ≤ 1 := by
    have hh := (sum_nonneg fun j _ => hB i j).trans_eq (hsum i)
    rw [hsum]
    unfold r
    rw [inv_pow,Real.sq_sqrt hh]
    rcases hh.eq_or_lt with h|h
    · simp [← h]
    exact (mul_inv_cancel₀ h.ne').le
  let N := Matrix.of fun i j => r i * B i j * r j
  have hn1 (i j) : N i j = N j i := by
    simp only [N,of_apply,hsym i j]; ring
  have hr0 (i) : 0 ≤ r i := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hn2 (i j) : 0 ≤ N i j := mul_nonneg (mul_nonneg (hr0 i) (hB i j)) (hr0 j)
  have hn3 (x) : x ⬝ᵥ (N *ᵥ x) ≤ x ⬝ᵥ x := by
    rw [expansion]
    exact row_contraction B hsym hB r hr x
  obtain ⟨Y,hy⟩ := factors L hs hi ht
  let X : Frame ι 3 := Matrix.of fun i => r i • Y i
  let b i := r i * a L w i
  have hn4 (i j) : N i j = (X i ⬝ᵥ X j) - b i * b j := by
    change r i * ((L i j)^2 - a L w i * a L w j) * r j =
      (r i • Y i) ⬝ᵥ (r j • Y j) - b i * b j
    rw [hy,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    unfold b
    ring
  obtain ⟨j,hj⟩ := trace_erase hn N hn1 hn2 hn3 X b hn4
  refine ⟨hS,j,le_trans ?_ hj⟩
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨h1,h2,h3⟩ := clamped L hs hi w hw i
  exact (diagonal_value h1 h2 h3 hS).symm

end RA18.TracePair
#print axioms RA18.TracePair.bound

