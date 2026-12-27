module
public import RA18.Asymptotic
public import RA18.Rational
@[expose] public section

/-! A quantitative consequence of an integer polynomial for the fixed-rank gap.
The existence and height bound for that polynomial remain external hypotheses.
The bound is on the sum of the absolute values of all coefficients. -/

open Matrix Finset Polynomial
noncomputable section
namespace RA18.Height

variable {n m r H : ℕ}

def weight (p : Polynomial ℤ) : ℕ :=
  ∑ i ∈ p.support, (p.coeff i).natAbs

/-- A positive root in the unit interval is separated from zero by the reciprocal
of the coefficient sum. This also handles polynomials vanishing at zero. -/
theorem root_bound {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    {p : Polynomial ℤ} (hp : p ≠ 0)
    (he : p.eval₂ (Int.castRingHom ℝ) x = 0) :
    1 ≤ x * (weight p : ℝ) := by
  have hn : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
  let k := p.support.min' hn
  have hk : k ∈ p.support := min'_mem _ _
  have hc : 1 ≤ |(p.coeff k : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Polynomial.mem_support_iff.mp hk)
  have hcancel :
      -(p.coeff k : ℝ) * x ^ k =
        ∑ i ∈ p.support.erase k, (p.coeff i : ℝ) * x ^ i := by
    rw [eval₂_eq_sum,Polynomial.sum_def] at he
    change ∑ i ∈ p.support, (p.coeff i : ℝ) * x ^ i = 0 at he
    rw [← add_sum_erase _ _ hk] at he
    rw [neg_mul]
    exact neg_eq_of_add_eq_zero_right he
  apply le_of_mul_le_mul_right _ (pow_pos hx k)
  calc
    _ ≤ |(p.coeff k : ℝ)| * x ^ k := mul_le_mul_of_nonneg_right hc (pow_pos hx _).le
    _ = |-(p.coeff k : ℝ) * x ^ k| := by rw [abs_mul,abs_neg,abs_of_pos (pow_pos hx _)]
    _ ≤ ∑ i ∈ p.support.erase k, |(p.coeff i : ℝ) * x ^ i| := by
      rw [hcancel]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ p.support.erase k, |(p.coeff i : ℝ)| * x ^ (k+1) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hne,hm⟩ := mem_erase.mp hi
      have hk' : k < i := lt_of_le_of_ne (min'_le _ _ hm) (Ne.symm hne)
      rw [abs_mul,abs_of_pos (pow_pos hx _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le hx1 hk') (abs_nonneg _)
    _ ≤ ∑ i ∈ p.support, |(p.coeff i : ℝ)| * x ^ (k+1) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun i _ _ => by positivity)
    _ = x * (weight p : ℝ) * x ^ k := by
      rw [← sum_mul,pow_succ,weight]
      have hcast (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
        rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      simp only [Nat.cast_sum,hcast]
      ring

/-- Integer polynomial hypothesis for the fixed-rank limit, with an arbitrary
natural height bound. No degree restriction is needed for the transfer. -/
def HasPolynomial (r H : ℕ) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ weight p ≤ H ∧
    p.eval₂ (Int.castRingHom ℝ) (1 - (ceilingSq r)⁻¹) = 0

theorem separation (hp : HasPolynomial r H) (hg : 1 < ceilingSq r) :
    1 ≤ (1 - (ceilingSq r)⁻¹) * (H : ℝ) := by
  obtain ⟨p,hp,hw,he⟩ := hp
  have hx := sub_pos.mpr (inv_lt_one_of_one_lt₀ hg)
  have hx1 := sub_le_self (1 : ℝ) (inv_nonneg.mpr (zero_le_one.trans hg.le))
  exact (root_bound hx hx1 hp he).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hw) hx.le)

def rowsNeeded (r H : ℕ) := 2 * Higher.count r * H

lemma rank_le_count (r : ℕ) : r ≤ Higher.count r := by
  unfold Higher.count
  rw [Nat.choose_succ_succ,Nat.choose_one_right]
  omega

lemma enough_rows (hr : 0 < r) (hH : 0 < H) : r < rowsNeeded r H := by
  have h := rank_le_count r
  have hc := Nat.mul_le_mul_left (2 * Higher.count r) (show 1 ≤ H from hH)
  unfold rowsNeeded
  omega


lemma budget (hr : 0 < r) (hp : HasPolynomial r H) (hg : 1 < ceilingSq r)
    (hn : n = rowsNeeded r H) :
    (n : ℝ) + 2 < ceilingSq r * (n + 1 - (Higher.count r : ℝ)) := by
  have hc : 0 < ceilingSq r := zero_lt_one.trans hg
  have hm : (1:ℝ) ≤ Higher.count r := by
    exact_mod_cast show 1 ≤ Higher.count r from hr.trans_le (rank_le_count r)
  have hh := mul_le_mul_of_nonneg_left (separation hp hg) hc.le
  rw [← mul_assoc,mul_sub,mul_one,mul_inv_cancel₀ hc.ne'] at hh
  have he : (n:ℝ) = 2 * Higher.count r * (H:ℝ) := by
    rw [hn,rowsNeeded]
    push_cast
    rfl
  rw [he]
  have h1 := mul_le_mul_of_nonneg_left hh
    (show (0:ℝ) ≤ 2 * Higher.count r by positivity)
  linarith [mul_le_mul_of_nonneg_left hm hc.le]

theorem margin_sq (hr : 0 < r) (hp : HasPolynomial r H) (hg : 1 < ceilingSq r)
    (hn : n = rowsNeeded r H) : (n:ℝ) + 2 < (t r n)^2 := by
  linarith [budget hr hp hg hn, (finite_error hr (n := n) (by
    rw [hn]
    apply enough_rows hr
    by_contra! h
    have hh := separation hp hg
    norm_num [Nat.eq_zero_of_le_zero h] at hh)).2]

theorem failure (hr : 0 < r) (hp : HasPolynomial r H) (hm : r < m)
    (h : ¬statement m r) : ¬ statement (rowsNeeded r H) r := by
  have hg : 1 < ceilingSq r := lt_of_le_of_ne (ceiling_ge_one hr) (fun e =>
    h ((ceiling_iff hr).mp e.symm m hm))
  have hH : 0 < H := by
    by_contra! hh
    have hu := separation hp hg
    norm_num [Nat.eq_zero_of_le_zero hh] at hu
  intro hf
  linarith [margin_sq hr hp hg rfl, (t_sq_le_n_iff hr (enough_rows hr hH)).mpr hf]


theorem sparse_rows (hr : 0 < r) (hm : 0 < m) (U : Frame (Fin m) r) (ho : ortho U)
    (hn : Higher.count r ≤ n) :
    ∃ f : Fin n → Fin m, (Set.range f).ncard ≤ Higher.count r ∧ ∀ x : Fin r → ℝ,
      (((n:ℝ)+1-Higher.count r)/m) * (x ⬝ᵥ x) ≤ ∑ i, ((U *ᵥ x) (f i))^2 := by
  classical
  let c : ℝ := ((n:ℝ)+1-Higher.count r)/m
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hc : 0 < c := div_pos (by linarith [show (Higher.count r:ℝ) ≤ n by exact_mod_cast hn]) hm'
  obtain ⟨s,u,hsc,hpu,hmass,he⟩ := Higher.moments U (fun _ => c) (fun _ => hc.le)
  let p : s → ℕ := fun i => ⌈u i⌉₊
  have hc' : (m:ℝ)*c = (n:ℝ)+1-Higher.count r := mul_div_cancel₀ _ hm'.ne'
  have hcard : ∑ i : s, p i ≤ n := by
    by_cases hs : Nonempty s
    · have hsum : ∑ i : s, (p i:ℝ) < ∑ i : s, (u i + 1) := by
        exact sum_lt_sum_of_nonempty univ_nonempty (fun i _ =>
          Nat.ceil_lt_add_one (hpu i i.property).le)
      rw [sum_add_distrib,sum_coe_sort,sum_const,card_univ,Fintype.card_coe,
        nsmul_eq_mul,mul_one] at hsum
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hc'] at hmass
      have hlt : (∑ i : s, (p i:ℝ)) < (n:ℝ)+1 := by
        linarith [show (s.card:ℝ) ≤ Higher.count r by exact_mod_cast hsc]
      have ht : ∑ i : s, p i < n+1 := by exact_mod_cast hlt
      omega
    have : IsEmpty s := not_nonempty_iff.mp hs
    simp
  let T := (i : s) × Fin (p i)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := T) (β := Fin n)
    (by simpa [T,Fintype.card_sigma] using hcard)
  obtain ⟨i,hi⟩ : s.Nonempty := by
    by_contra hempty
    let x : Fin r → ℝ := fun _ => 1
    have hx : x ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0,hr⟩)
    have hne := mul_pos hc (self_pos hx)
    have hh := he x
    rw [not_nonempty_iff_eq_empty.mp hempty,sum_empty,← mul_sum] at hh
    rw [← norm_eq ho x] at hne
    simp only [dotProduct,sq] at hh hne
    exact hne.ne hh
  let g := Function.extend e (fun j : T => j.1) (fun _ => (⟨i,hi⟩ : s))
  let f := fun k : Fin n => (g k).val
  have hf (j : T) : f (e j) = j.1.val :=
    congrArg Subtype.val (e.injective.extend_apply (fun j : T => j.1) (fun _ => (⟨i,hi⟩ : s)) j)
  have hs : Set.range f ⊆ (s : Set (Fin m)) := by
    rintro _ ⟨i,rfl⟩
    exact (g i).property
  refine ⟨f,(Set.ncard_le_ncard hs).trans ((Set.ncard_coe_finset _).trans_le hsc),
    fun x => ?_⟩
  calc
    _ = ∑ i ∈ s, u i * ((U *ᵥ x) i)^2 := by
      rw [he,← mul_sum,← norm_eq ho x]
      simp only [dotProduct,sq,c]
    _ ≤ ∑ i : s, (p i:ℝ) * ((U *ᵥ x) i)^2 := by
      rw [← sum_coe_sort]
      exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _))
    _ = ∑ i ∈ univ.map e, ((U *ᵥ x) (f i))^2 := by
      rw [sum_map]
      simp [T,hf,Fintype.sum_sigma,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- Quantitative fixed-rank transfer using only isometries with few row types. -/
theorem ceiling_of_sparse {b : ℝ} (hr : 0 < r) (hd : Higher.count r ≤ n)
    (h : ∀ U : Frame (Fin n) r, ortho U → (Set.range U).ncard ≤ Higher.count r →
      ∃ e : Fin r ↪ Fin n, ∀ x, x ⬝ᵥ x ≤ b * ((rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x))) :
    ceilingSq r ≤ b / ((n:ℝ)+1-Higher.count r) := by
  apply csSup_le (ratios_nonempty r)
  rintro _ ⟨m,hm,rfl⟩
  change r < m at hm
  unfold normalizedSq
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hd' : 0 < (n:ℝ)+1-Higher.count r := by
    linarith [show (Higher.count r:ℝ) ≤ n by exact_mod_cast hd]
  let c := ((n:ℝ)+1-Higher.count r)/m
  have hc : 0 < c := div_pos hd' hm'
  rw [div_le_iff₀ hm',show b / ((n:ℝ)+1-Higher.count r) * m = b / c by
    unfold c; rw [div_div_eq_mul_div,div_mul_eq_mul_div]]
  apply (t_sq_le_iff hr hm _).mpr
  intro U ho
  obtain ⟨f,hcard,hf⟩ := sparse_rows hr (by omega) U ho hd
  let B := U.submatrix f id
  have hb : full B := by
    intro x y he
    apply sub_eq_zero.mp
    by_contra hn'
    have hz : B *ᵥ (x-y) = 0 := by rw [mulVec_sub,he,sub_self]
    have h := (mul_pos hc (self_pos hn')).trans_le (hf _)
    have h' (i : Fin n) : (U *ᵥ (x-y)) (f i) = 0 := congrFun hz i
    simp [h'] at h
  have hcard' : (Set.range (normalizeFrame B)).ncard ≤ Higher.count r := by
    let g : Fin m → Fin r → ℝ := fun i j => ∑ k, U i k * (root B)⁻¹ k j
    have heq : normalizeFrame B = g ∘ f := by
      ext i j
      simp [normalizeFrame,B,Matrix.mul_apply,g]
    rw [heq,Set.range_comp]
    exact (Set.ncard_image_le (Set.finite_range f)).trans hcard
  obtain ⟨e,hgood⟩ := h _ (normalized hb) hcard'
  have he (x : Fin r → ℝ) : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤
      b * ((rows B e *ᵥ x) ⬝ᵥ (rows B e *ᵥ x)) := by
    let z := root B *ᵥ x
    have hz : normalizeFrame B *ᵥ z = B *ᵥ x := by
      unfold normalizeFrame z
      rw [mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul _ (root_unit hb),Matrix.mul_one]
    have hz' : rows (normalizeFrame B) e *ᵥ z = rows B e *ᵥ x :=
      funext fun i => congrFun hz (e i)
    specialize hgood z
    rw [← norm_eq (normalized hb) z,hz,hz'] at hgood
    exact hgood
  have hfloor (x) : x ⬝ᵥ x ≤ (b/c) * ((rows B e *ᵥ x) ⬝ᵥ (rows B e *ᵥ x)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm _ c]
    refine le_trans (hf x) (le_trans ?_ (he x))
    simp only [dotProduct,sq]
    exact le_rfl
  have hdet : (rows B e).det ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hz⟩ := exists_mulVec_eq_zero_iff.mpr hz
    specialize hfloor x
    rw [hz,zero_dotProduct,mul_zero] at hfloor
    exact (self_pos hx).not_ge hfloor
  have hi : Function.Injective (f ∘ e) := by
    intro i j hij
    by_contra hne
    exact hdet (det_zero_of_row_eq hne (show rows B e i = rows B e j from congrArg U hij))
  let g : Fin r ↪ Fin m := ⟨f ∘ e,hi⟩
  refine ⟨g,hdet,fun y => ?_⟩
  change ((rows B e)⁻¹ *ᵥ y) ⬝ᵥ ((rows B e)⁻¹ *ᵥ y) ≤ _ * _
  simpa only [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),one_mulVec]
    using hfloor ((rows B e)⁻¹ *ᵥ y)


lemma probe {U : Frame (Fin n) r} (ho : ortho U) (hn : 2 ≤ n)
    (e : Fin r ↪ Fin n) (x : Fin r → ℝ)
    (h : ((n:ℝ)+2) * ((rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x)) < x ⬝ᵥ x) :
    ∃ y : Fin r → ℝ, y ⬝ᵥ y = 1 ∧ gap U e y ≤ -1 / (n:ℝ) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hx := lt_of_le_of_lt
    (mul_nonneg (show 0 ≤ (n:ℝ)+2 by positivity) (self_nn _)) h
  let a := (Real.sqrt (x ⬝ᵥ x))⁻¹
  let y := a • x
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hx)
  have hy : y ⬝ᵥ y = 1 := by
    simp only [y,smul_dotProduct,dotProduct_smul,smul_eq_mul,← mul_assoc,← sq,a,
      inv_pow,Real.sq_sqrt hx.le,inv_mul_cancel₀ hx.ne']
  have h1 : ((n:ℝ)+2) * ((rows U e *ᵥ y) ⬝ᵥ (rows U e *ᵥ y)) < 1 := by
    rw [← hy]
    simp only [y,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    linarith only [mul_lt_mul_of_pos_left h (mul_pos ha ha)]
  refine ⟨y,hy,?_⟩
  rw [gap,norm_eq ho,hy]
  have he : ((rows U e *ᵥ y) ⬝ᵥ (rows U e *ᵥ y)) ≤ 1/((n:ℝ)+2) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact h1.le
  refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left he hp.le) 1) ?_
  field_simp
  linarith

theorem sparse_margin (hr : 0 < r) (hp : HasPolynomial r H) (hm : r < m)
    (h : ¬statement m r) (hn : n = rowsNeeded r H) :
    ∃ U : Frame (Fin n) r, ortho U ∧ (Set.range U).ncard ≤ Higher.count r ∧
      ∀ e : Fin r ↪ Fin n, ∃ x : Fin r → ℝ, x ⬝ᵥ x = 1 ∧ gap U e x ≤ -1 / (n:ℝ) := by
  have hg : 1 < ceilingSq r := lt_of_le_of_ne (ceiling_ge_one hr) (fun e =>
    h ((ceiling_iff hr).mp e.symm m hm))
  have hH : 0 < H := by
    by_contra! hh
    have hu := separation hp hg
    norm_num [Nat.eq_zero_of_le_zero hh] at hu
  have hn' : 2 ≤ n := by
    rw [hn]
    have hh := enough_rows hr hH
    omega
  have hd : Higher.count r ≤ n := by
    have hh := Nat.mul_le_mul_left (2 * Higher.count r) (show 1 ≤ H from hH)
    rw [hn,rowsNeeded]
    omega
  by_contra hbad
  have hupper : ceilingSq r ≤ ((n:ℝ)+2) / ((n:ℝ)+1-Higher.count r) := by
    apply ceiling_of_sparse hr hd
    intro U ho hc
    by_contra! htest
    apply hbad
    refine ⟨U,ho,hc,fun e => ?_⟩
    obtain ⟨x,hx⟩ := htest e
    exact probe ho hn' e x hx
  exact (budget hr hp hg hn).not_ge ((le_div_iff₀
    (by linarith [show (Higher.count r:ℝ) ≤ n by exact_mod_cast hd])).mp hupper)

/-- The explicit degree bound used in the height estimate. -/
def degreeBound (r : ℕ) : ℕ := (4*r+1) ^ (Higher.count r * (r+1))

/-- The coefficient-sum bound in the fixed-rank integer test. -/
def height (r : ℕ) : ℕ :=
  let m := Higher.count r
  let l := m * (r+1)
  let q := 2*l + 2*r^2 + 1 + m.choose r
  let A := m + 1 + r.factorial * (r+1)^r
  let K := 1 + 2*r*q*A^2
  let T := 1 + 2*r*(l-1)
  ((m+2)*K^T)^(degreeBound r)

lemma four_le_height (hr : 0 < r) : 4 ≤ height r := by
  let m := Higher.count r
  let l := m * (r+1)
  let q := 2*l + 2*r^2 + 1 + m.choose r
  let A := m + 1 + r.factorial * (r+1)^r
  let K := 1 + 2*r*q*A^2
  let T := 1 + 2*r*(l-1)
  have hq : 0 < q := by unfold q; positivity
  have ha : 0 < A := by unfold A; positivity
  have hk : 2 ≤ K := Nat.succ_le_succ (show 0 < 2*r*q*A^2 by positivity) |>.trans
    (by unfold K; omega)
  have ht : 0 < T := by unfold T; omega
  have hd : 0 < degreeBound r := by unfold degreeBound; positivity
  calc
    4 = 2 * 2 := rfl
    _ ≤ (m+2)*K^T := Nat.mul_le_mul (by omega) (hk.trans (Nat.le_self_pow ht.ne' _))
    _ ≤ height r := Nat.le_self_pow hd.ne' _

lemma grid_size (hr : 0 < r) :
    8 ≤ rowsNeeded r (height r) ∧ r < rowsNeeded r (height r) := by
  have h := four_le_height hr
  exact ⟨Nat.mul_le_mul (show 2 ≤ 2 * Higher.count r by
    have := hr.trans_le (rank_le_count r)
    omega) h, enough_rows hr (by omega)⟩

#print axioms root_bound
#print axioms failure
#print axioms ceiling_of_sparse
#print axioms sparse_margin
end RA18.Height
