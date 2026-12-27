module
public import RA18.Isotropic
@[expose] public section

/-! Finite spherical transfer with fixed surplus. -/

open Matrix Finset
noncomputable section
namespace RA18.Surplus

variable {m n k r d : ℕ}

/-- The reciprocal spectral bound for unit row directions of a Parseval
frame. The weights in this isotropic decomposition are the row leverages. -/
def Spherical (n k : ℕ) (B : ℝ) : Prop :=
  ∀ V : Frame (Fin n) k, ortho V → (∀ i, 0 < (V * Vᵀ) i i) →
    ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ x,
      x ⬝ᵥ x ≤ B * ∑ i ∈ S, ((V *ᵥ x) i)^2 / (V * Vᵀ) i i

/-- The same test restricted to leverages at least 1-1/d. -/
def Spread (n k : ℕ) (B : ℝ) (d : ℕ) : Prop :=
  ∀ V : Frame (Fin n) k, ortho V → (∀ i, 1-(d:ℝ)⁻¹ ≤ (V * Vᵀ) i i) →
    ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ x,
      x ⬝ᵥ x ≤ B * ∑ i ∈ S, ((V *ᵥ x) i)^2 / (V * Vᵀ) i i

/-- Moment compression followed by rounding with at least d copies per group. -/
private theorem rounded (hr : 0 < r) (hm : 0 < m) (U : Frame (Fin m) r) (ho : ortho U)
    (hd : 2 ≤ d) (hn : d * Higher.count r ≤ n) :
    ∃ (f : Fin n → Fin m) (p : Fin n → ℕ), (∀ i, d ≤ p i) ∧
      (∀ i, ∃ g : Fin (p i) ↪ Fin n, ∀ j, f (g j) = f i ∧ p (g j) = p i) ∧
      ∀ x : Fin r → ℝ, (((n:ℝ)+1-d*Higher.count r)/m) * (x ⬝ᵥ x) ≤
        ∑ i, (1-(p i:ℝ)⁻¹) * ((U *ᵥ x) (f i))^2 := by
  classical
  let c : ℝ := ((n:ℝ)+1-d*Higher.count r)/m
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hc : 0 < c := div_pos (by
    linarith [show (d:ℝ)*(Higher.count r:ℝ) ≤ n by exact_mod_cast hn]) hm'
  obtain ⟨s,u,hsc,hpu,hmass,he⟩ := Higher.moments U (fun _ => c) (fun _ => hc.le)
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
  let i₀ : s := ⟨i,hi⟩
  have : Nonempty s := ⟨i₀⟩
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  let p : s → ℕ := fun t => ⌈u t⌉₊ + (d-1)
  have hc' : (m:ℝ)*c = (n:ℝ)+1-d*Higher.count r := mul_div_cancel₀ _ hm'.ne'
  have hcard : ∑ t : s, p t ≤ n := by
    have hsum : ∑ t : s, (p t:ℝ) < ∑ t : s, (u t + d) := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro t _
      simp only [p,Nat.cast_add,Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (hpu t t.property).le]
    rw [sum_add_distrib,sum_coe_sort,sum_const,card_univ,Fintype.card_coe,
      nsmul_eq_mul] at hsum
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hc'] at hmass
    have hlt : (∑ t : s, (p t:ℝ)) < (n:ℝ)+1 := by
      linarith [mul_le_mul_of_nonneg_right
        (show (s.card:ℝ) ≤ Higher.count r by exact_mod_cast hsc) (Nat.cast_nonneg (α := ℝ) d)]
    have ht : ∑ t : s, p t < n+1 := by exact_mod_cast hlt
    omega
  let q : s → ℕ := fun t => p t + if t = i₀ then n - ∑ j, p j else 0
  have hsumq : ∑ t, q t = n := by
    simp only [q,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    omega
  have hpq (t) : p t ≤ q t := Nat.le_add_right _ _
  have hq (t : s) : d ≤ q t := by
    have hpos := Nat.ceil_pos.mpr (hpu t t.property)
    exact le_trans (show d ≤ p t by unfold p; omega) (hpq t)
  let T := (t : s) × Fin (q t)
  let E : Fin n ≃ T := Fintype.equivOfCardEq (by simp only [T,Fintype.card_sigma,Fintype.card_fin,hsumq])
  let f := fun l => (E l).1.val
  let p' := fun l => q (E l).1
  refine ⟨f,p',fun _ => hq _,?_,fun x => ?_⟩
  · intro l
    let g : Fin (p' l) → Fin n := fun j => E.symm ⟨(E l).1, j⟩
    have hg : Function.Injective g := by
      intro j k heq
      have h := E.symm.injective heq
      exact Fin.ext (congrArg (fun x : T => x.2.val) h)
    refine ⟨⟨g,hg⟩,fun j => ?_⟩
    change f (g j) = _ ∧ p' (g j) = _
    simp [f,p',g]
  calc
    _ = ∑ t ∈ s, u t * ((U *ᵥ x) t)^2 := by
      rw [he,← mul_sum,← norm_eq ho x]
      simp only [dotProduct,sq,c]
    _ ≤ ∑ t : s, (q t:ℝ) * ((1-(q t:ℝ)⁻¹) * ((U *ᵥ x) t)^2) := by
      rw [← sum_coe_sort]
      apply sum_le_sum
      intro t _
      rw [← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀
        (by exact_mod_cast (show q t ≠ 0 by have := hq t; omega))]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have he : (p t:ℝ) ≤ q t := by exact_mod_cast hpq t
      simp only [p,Nat.cast_add,Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one] at he
      linarith [Nat.le_ceil (u t)]
    _ = _ := by
      refine Eq.trans ?_ (E.sum_comp
        (fun j : T => (1 - (q j.1:ℝ)⁻¹) * ((U *ᵥ x) j.1.val)^2)).symm
      simp [T,Fintype.sum_sigma,nsmul_eq_mul]

/-- Identical rows in an isometry have total leverage at most one. -/
private theorem leverage {V : Frame (Fin n) r} (hv : ortho V)
    (i : Fin n) (e : Fin m ↪ Fin n) (he : ∀ j, V (e j) = V i)
    (hm : 0 < m) : (V * Vᵀ) i i ≤ (m:ℝ)⁻¹ := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let a := V i ⬝ᵥ V i
  have h : (m:ℝ) * a^2 ≤ a := by
    calc
      _ = ∑ j ∈ univ.map e, ((V *ᵥ V i) j)^2 := by
        rw [sum_map]
        have hh (j) : (V *ᵥ V i) (e j) = a :=
          congrArg (fun u => u ⬝ᵥ V i) (he j)
        simp [hh,nsmul_eq_mul]
      _ ≤ ∑ j, ((V *ᵥ V i) j)^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = _ := by simpa only [sq,dotProduct,a] using RA18.norm_eq hv (V i)
  change a ≤ _
  by_contra! hgt
  have ha := lt_trans (inv_pos.mpr hm') hgt
  have hma := (inv_lt_iff_one_lt_mul₀ hm').mp hgt
  nlinarith [mul_lt_mul_of_pos_right hma ha]

private def damp (A : Frame (Fin n) r) (w : Fin n → ℝ) : Frame (Fin n) r :=
  Matrix.of fun i j => Real.sqrt (1-w i) * A i j

private lemma damp_eval (A : Frame (Fin n) r) (w : Fin n → ℝ)
    (x : Fin r → ℝ) (i : Fin n) :
    (damp A w *ᵥ x) i = Real.sqrt (1-w i) * ((A *ᵥ x) i) := by
  simp only [damp,mulVec,dotProduct,of_apply,mul_assoc,← mul_sum]

private lemma damp_full {A : Frame (Fin n) r} (ha : full A)
    {w : Fin n → ℝ} (hw : ∀ i, w i < 1) : full (damp A w) := by
  intro x y h
  apply ha
  funext i
  have he := congrFun h i
  rw [damp_eval,damp_eval] at he
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr (hw i))).ne' he

private lemma damp_sel {B : ℝ} (hb : 1 < B) {V : Frame (Fin n) k} (hv : ortho V)
    (h : Spread n k B d) (hm : ∀ i, 1-(d:ℝ)⁻¹ ≤ (V * Vᵀ) i i)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hl : ∀ i, w i < 1) (hd : ∀ i, B * w i ≤ (V * Vᵀ) i i) :
    Weighted (rescale (damp V w) w) w := by
  have hp := zero_lt_one.trans hb
  have hy (i) := lt_of_lt_of_le (mul_pos hp (hw i)) (hd i)
  obtain ⟨S,hS,he⟩ := h V hv hm
  refine ⟨S,hS,fun x => ?_⟩
  have eq (i) : ((rescale (damp V w) w *ᵥ x) i)^2 = ((V *ᵥ x) i)^2 / w i := by
    rw [rescale_sq _ _ hw hl,damp_eval,mul_pow,Real.sq_sqrt (sub_nonneg.mpr (hl i).le)]
    have h0 := (hw i).ne'
    have h1 := (sub_pos.mpr (hl i)).ne'
    field_simp
  simp_rw [eq,fun i => mul_div_cancel₀ (((V *ᵥ x) i)^2) (hw i).ne']
  have hsum : ∑ i, ((V *ᵥ x) i)^2 = x ⬝ᵥ x := by
    simpa only [dotProduct,sq] using RA18.norm_eq hv x
  rw [hsum]
  apply (he x).trans
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (hy i) (hw i),mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _) |>.trans_eq (mul_comm _ _)

/-- Complementary selection using the reciprocal number of copies as
a diagonal bound, before normalizing the columns. -/
private theorem chosen {B : ℝ} (hb : 1 < B) (hn : r < n) (hd : 2 ≤ d) (hs : Spread n (n-r) B d)
    (A : Frame (Fin n) r) (ha : full A) (p : Fin n → ℕ)
    (hp : ∀ i, d ≤ p i) (hg : ∀ i, ∃ g : Fin (p i) ↪ Fin n,
      ∀ j, A (g j) = A i ∧ p (g j) = p i) :
    ∃ e : Fin r ↪ Fin n, ∀ x,
      ∑ i, (1-(p i:ℝ)⁻¹) * ((A *ᵥ x) i)^2 ≤
        B * ((rows A e *ᵥ x) ⬝ᵥ (rows A e *ᵥ x)) := by
  let w := fun i => (1-(p i:ℝ)⁻¹) / B
  have hb' := zero_lt_one.trans hb
  have hp' (i) : 1 < (p i:ℝ) := by exact_mod_cast (show 1 < p i from hd.trans (hp i))
  have hw (i) : 0 < w i :=
    div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (hp' i))) hb'
  have hl (i) : w i < 1 := by
    apply (div_lt_iff₀ hb').mpr
    have hn := inv_pos.mpr (zero_lt_one.trans (hp' i))
    linarith
  let Q := normalizeFrame (damp A w)
  have hf := damp_full ha hl
  have hq : ortho Q := normalized hf
  obtain ⟨V,hv,he,hor⟩ := Uniform.other Q hq hn.le
  have hdiag (i) : B * w i ≤ (V * Vᵀ) i i := by
    obtain ⟨g,hg⟩ := hg i
    have hrow (j) : Q (g j) = Q i := by
      funext l
      simp only [Q,normalizeFrame,Matrix.mul_apply,damp,of_apply,w,(hg j).1,(hg j).2]
    have h := leverage hq i g hrow (show 0 < p i by have := hp i; omega)
    rw [he, Matrix.sub_apply, Matrix.one_apply_eq]
    unfold w
    rw [mul_div_cancel₀ _ hb'.ne']
    exact sub_le_sub_left h _
  have hm (i) : 1-(d:ℝ)⁻¹ ≤ (V * Vᵀ) i i := by
    apply le_trans _ (hdiag i)
    unfold w
    rw [mul_div_cancel₀ _ hb'.ne']
    rw [← one_div,← one_div]
    exact sub_le_sub_left (one_div_le_one_div_of_le
      (show 0 < (d:ℝ) by exact_mod_cast (by omega : 0 < d))
      (show (d:ℝ) ≤ p i by exact_mod_cast hp i))
      _
  have hc : Aᵀ * damp V w = 0 := by
    have heq : damp A w = Q * root (damp A w) := by
      unfold Q normalizeFrame
      rw [Matrix.mul_assoc,nonsing_inv_mul _ (root_unit hf),Matrix.mul_one]
    have hc' : Aᵀ * damp V w = (damp A w)ᵀ * V := by
      ext i j
      simp only [damp,Matrix.mul_apply,transpose_apply,of_apply]
      exact sum_congr rfl fun _ _ => by ring
    rw [hc',heq,transpose_mul,Matrix.mul_assoc,hor,Matrix.mul_zero]
  obtain ⟨S,hS,hg⟩ := complement_at A (damp V w) (by rw [Fintype.card_fin];omega)
    (damp_full (ortho_full hv) hl) hc w hw hl (damp_sel hb hv hs hm hw hl hdiag)
  obtain ⟨T,hST,_,ht⟩ := exists_subsuperset_card_eq (subset_univ S) hS
    (show r ≤ (univ : Finset (Fin n)).card by simpa using hn.le)
  let F : Fin r ≃ T := Fintype.equivOfCardEq (by simp [ht])
  let e : Fin r ↪ Fin n := F.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨e,fun x => ?_⟩
  have h1 : ∑ i, w i * ((A *ᵥ x) i)^2 ≤ ∑ i ∈ T, ((A *ᵥ x) i)^2 :=
    (hg x).trans (sum_le_sum_of_subset_of_nonneg hST fun _ _ _ => sq_nonneg _)
  have h2 : ((rows A e *ᵥ x) ⬝ᵥ (rows A e *ᵥ x)) = ∑ i ∈ T, ((A *ᵥ x) i)^2 := by
    rw [← sum_coe_sort]
    simp only [dotProduct,← sq]
    exact F.sum_comp (fun j : T => ((A *ᵥ x) j.val)^2)
  rw [h2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hb'.le)
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => by
    rw [← mul_assoc]
    unfold w
    rw [mul_div_cancel₀ _ hb'.ne'])

/-- Every uniform bound for selecting among the unit directions with surplus
r bounds the entire rank-r problem with an explicit finite-size error. -/
theorem spread {B : ℝ} (hb : 1 < B) (hr : 0 < r) (hn : r < n)
    (hd : d * Higher.count r ≤ n) (hd0 : 2 ≤ d) (hs : Spread n (n-r) B d) :
    ceilingSq r * ((n:ℝ)+1-d*Higher.count r) ≤ B := by
  have hd' : 0 < (n:ℝ)+1-d*Higher.count r := by
    linarith [show (d:ℝ)*(Higher.count r:ℝ) ≤ n by exact_mod_cast hd]
  rw [← le_div_iff₀ hd']
  apply csSup_le (ratios_nonempty r)
  rintro _ ⟨m,hm,rfl⟩
  change r < m at hm
  unfold normalizedSq
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let c := ((n:ℝ)+1-d*Higher.count r)/m
  have hc : 0 < c := div_pos hd' hm'
  rw [div_le_iff₀ hm',show B / ((n:ℝ)+1-d*Higher.count r) * m = B / c by
    unfold c; rw [div_div_eq_mul_div,div_mul_eq_mul_div]]
  apply (t_sq_le_iff hr hm _).mpr
  intro U ho
  obtain ⟨f,p,hp,hg,hf⟩ := rounded hr (by omega) U ho hd0 hd
  let A := U.submatrix f id
  have ha : full A := by
    intro x y he
    apply sub_eq_zero.mp
    by_contra hn'
    have hz : A *ᵥ (x-y) = 0 := by rw [mulVec_sub,he,sub_self]
    have h := (mul_pos hc (self_pos hn')).trans_le (hf _)
    have h' (i : Fin n) : (U *ᵥ (x-y)) (f i) = 0 := congrFun hz i
    simp [h'] at h
  have hg' (i) : ∃ g : Fin (p i) ↪ Fin n, ∀ j, A (g j) = A i ∧ p (g j) = p i := by
    obtain ⟨g,hg⟩ := hg i
    exact ⟨g,fun j => ⟨congrArg U (hg j).1,(hg j).2⟩⟩
  obtain ⟨e,he⟩ := chosen hb hn hd0 hs A ha p hp hg'
  have hfloor (x) : x ⬝ᵥ x ≤ (B/c) * ((rows A e *ᵥ x) ⬝ᵥ (rows A e *ᵥ x)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm _ c]
    exact (hf x).trans (he x)
  have hdet : (rows A e).det ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hz⟩ := exists_mulVec_eq_zero_iff.mpr hz
    specialize hfloor x
    rw [hz,zero_dotProduct,mul_zero] at hfloor
    exact (self_pos hx).not_ge hfloor
  have hi : Function.Injective (f ∘ e) := by
    intro i j hij
    by_contra hne
    exact hdet (det_zero_of_row_eq hne (show rows A e i = rows A e j from congrArg U hij))
  let g : Fin r ↪ Fin m := ⟨f ∘ e,hi⟩
  refine ⟨g,hdet,fun y => ?_⟩
  change ((rows A e)⁻¹ *ᵥ y) ⬝ᵥ ((rows A e)⁻¹ *ᵥ y) ≤ _ * _
  simpa only [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),one_mulVec]
    using hfloor ((rows A e)⁻¹ *ᵥ y)

/-- No leverage hypothesis on the tested frames is necessary. -/
theorem finite {B : ℝ} (hb : 1 < B) (hr : 0 < r) (hn : r < n)
    (hd : 2 * Higher.count r ≤ n) (hs : Spherical n (n-r) B) :
    ceilingSq r * ((n:ℝ)+1-2*Higher.count r) ≤ B := by
  have h : Spread n (n-r) B 2 :=
    fun V hv hy => hs V hv fun i => lt_of_lt_of_le (by norm_num) (hy i)
  simpa only [Nat.cast_ofNat] using spread hb hr hn hd le_rfl h

#print axioms spread
#print axioms finite

/-- The matching upper bound uses weighted selection in the complementary rank. -/
theorem upper {B : ℝ} (hb : 1 < B) (hr : 0 < r) (hn : n = k+r)
    (h : ceilingSq r * k ≤ B) : Spherical n k B := by
  intro V hv hy
  have hb' := zero_lt_one.trans hb
  let y := fun i => (V * Vᵀ) i i
  let w := fun i => y i / B
  have hw (i) : 0 < w i := div_pos (hy i) hb'
  have hl (i) : w i < 1 := by
    apply (div_lt_iff₀ hb').mpr
    rw [one_mul]
    have h1 := leverage hv i (⟨fun _ : Fin 1 => i,fun _ _ _ => Subsingleton.elim _ _⟩)
      (fun j => rfl) zero_lt_one
    exact lt_of_le_of_lt (by simpa [y] using h1) hb
  have hsum : ∑ i, w i = (k:ℝ)/B := by
    simp only [w, ← sum_div]
    exact congrArg (fun a : ℝ => a / B) (Projector.properties hv).2.2
  have hs : ceilingSq r * (∑ i, w i) ≤ 1 := by
    rw [hsum, ← mul_div_assoc,div_le_iff₀ hb', one_mul]
    exact h
  let A : Frame (Fin n) k := Matrix.of fun i j => (Real.sqrt (w i))⁻¹ * V i j
  have hsize : Fintype.card (Fin n) = k + r := by simpa using hn
  obtain ⟨C,hf,ho⟩ := kernel_frame A hsize.ge
  have hh : Higher.Mass r (∑ i, w i) := mass_of_le hr (sum_nonneg (fun i _ => (hw i).le)) hs
  obtain ⟨S,hS,he⟩ := complement_at A C hsize hf ho w hw hl
    (hh (rescale C w) w (fun i => (hw i).le) le_rfl)
  refine ⟨S,hS,fun x => ?_⟩
  have eq (i) : ((A *ᵥ x) i)^2 = ((V *ᵥ x) i)^2 / w i := by
    simp only [A,mulVec,dotProduct,of_apply,mul_assoc,← mul_sum,mul_pow,inv_pow,
      Real.sq_sqrt (hw i).le,div_eq_mul_inv]
    exact mul_comm _ _
  specialize he x
  simp_rw [eq,fun i => mul_div_cancel₀ (((V *ᵥ x) i)^2) (hw i).ne'] at he
  have hnorm : ∑ i, ((V *ᵥ x) i)^2 = x ⬝ᵥ x := by
    simpa only [dotProduct,sq] using RA18.norm_eq hv x
  rw [hnorm] at he
  refine he.trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by
    unfold w y
    rw [div_div_eq_mul_div,← mul_div_assoc,mul_comm _ B]

#print axioms upper

open Filter

/-- The entire rank-r constant can be tested on arbitrarily large dimensions
using unit directions and exactly r excess rows. -/
theorem cofinal {C : ℝ} (hC : 1 ≤ C) (hr : 0 < r) :
    ceilingSq r ≤ C ↔ ∃ᶠ k : ℕ in atTop, Spherical (k+r) k (C*k) := by
  have hp (k : ℕ) (hk : 1 < k) : 1 < C * (k:ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hk : 1 < (k:ℝ))
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hC)
  constructor
  · intro h
    exact ((eventually_gt_atTop 1).mono fun k hk =>
      upper (hp k hk) hr rfl (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))).frequently
  intro h
  by_contra! he
  have hc : 0 < ceilingSq r := zero_lt_one.trans_le (ceiling_ge_one hr)
  obtain ⟨K,hK⟩ := exists_nat_gt (ceilingSq r * (2*Higher.count r) / (ceilingSq r - C))
  apply h
  filter_upwards [eventually_gt_atTop K,eventually_gt_atTop (2*Higher.count r+1)] with k hk hk' hs
  have h1 := finite (hp k (by omega)) hr (show r < k+r by omega) (by omega)
    (by simpa only [Nat.add_sub_cancel] using hs)
  rw [Nat.cast_add] at h1
  have h2 := (div_lt_iff₀ (sub_pos.mpr he)).mp
    (hK.trans (show (K:ℝ) < k by exact_mod_cast hk))
  linarith [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) r)]

theorem fixed (hr : 0 < r) :
    (∀ n, r < n → statement n r) ↔ ∃ᶠ k : ℕ in atTop, Spherical (k+r) k k := by
  have h := cofinal (C := 1) le_rfl hr
  simp only [one_mul] at h
  rw [← h, ← ceiling_iff hr]
  exact ⟨Eq.le,fun h => le_antisymm h (ceiling_ge_one hr)⟩

#print axioms fixed

/-- An upper bound on the absolute inner products of the unit directions.
The hypothesis only involves the leverages. -/
theorem coherence {V : Frame (Fin n) k} (hv : ortho V) (hn : k ≤ n) (hd : 2 ≤ d)
    (hy : ∀ i, 1-(d:ℝ)⁻¹ ≤ (V * Vᵀ) i i) {i j : Fin n} (hij : i ≠ j) :
    |(V * Vᵀ) i j| / (Real.sqrt ((V * Vᵀ) i i) * Real.sqrt ((V * Vᵀ) j j))
      ≤ ((d:ℝ)-1)⁻¹ := by
  obtain ⟨Q,_,he,_⟩ := RA18.Uniform.other V hv hn
  have hd' : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d from hd)
  have hd0 := zero_lt_one.trans hd'
  have hq (l) : Q l ⬝ᵥ Q l ≤ (d:ℝ)⁻¹ := by
    change (Q * Qᵀ) l l ≤ _
    rw [he,Matrix.sub_apply,Matrix.one_apply_eq]
    linarith [hy l]
  have hcross : |(V * Vᵀ) i j| ≤ (d:ℝ)⁻¹ := by
    have hcs : (Q i ⬝ᵥ Q j)^2 ≤ (Q i ⬝ᵥ Q i) * (Q j ⬝ᵥ Q j) := by
      simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (Q i) (Q j)
    have hcs' := hcs.trans (mul_le_mul (hq i) (hq j) (self_nn _) (inv_nonneg.mpr hd0.le))
    have hh : (Q * Qᵀ) i j = -(V * Vᵀ) i j := by
      rw [he,Matrix.sub_apply,Matrix.one_apply_ne hij,zero_sub]
    change ((Q * Qᵀ) i j)^2 ≤ _ at hcs'
    rw [hh,neg_sq,← sq] at hcs'
    exact (sq_le_sq₀ (abs_nonneg _) (inv_nonneg.mpr hd0.le)).mp (by rwa [sq_abs])
  have hp : 0 < 1-(d:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hd')
  have hden : 1-(d:ℝ)⁻¹ ≤ Real.sqrt ((V * Vᵀ) i i) * Real.sqrt ((V * Vᵀ) j j) := by
    exact (Real.mul_self_sqrt hp.le).symm.le.trans
      (mul_le_mul (Real.sqrt_le_sqrt (hy i)) (Real.sqrt_le_sqrt (hy j))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  apply le_trans (div_le_div_of_nonneg_right hcross (hp.le.trans hden))
  apply le_trans (div_le_div_of_nonneg_left (inv_nonneg.mpr hd0.le) hp hden)
  apply le_of_eq
  have hd1 := sub_pos.mpr hd'
  field_simp

/-- Fixed-rank testing remains equivalent after imposing near-unit leverages,
provided the constant in the O(1/k) error may be arbitrarily large. -/
theorem spread_iff {C : ℝ} (hc : 1 ≤ C) (hr : 0 < r) :
    ceilingSq r ≤ C ↔ ∀ A : ℕ, 0 < A →
      ∃ᶠ k : ℕ in atTop, Spread (k+r) k (C*k) (k/A) := by
  constructor
  · intro h A hA
    apply (((cofinal hc hr).mp h).and_eventually (eventually_ge_atTop (2*A))).mono
    rintro k ⟨hs,hk⟩ V hv hy
    have hd : 1 < ((k/A:ℕ):ℝ) :=
      by exact_mod_cast (show 1 < k/A from (Nat.le_div_iff_mul_le hA).mpr hk)
    exact hs V hv fun i => (sub_pos.mpr (inv_lt_one_of_one_lt₀ hd)).trans_le (hy i)
  intro h
  by_contra! hl
  obtain ⟨A,hA⟩ := exists_nat_gt
    (ceilingSq r * Higher.count r / (ceilingSq r - C))
  let M := A + Higher.count r + 1
  have hm : 0 < M := by unfold M; omega
  have hM : ceilingSq r * Higher.count r < (M:ℝ) * (ceilingSq r - C) :=
    (div_lt_iff₀ (sub_pos.mpr hl)).mp
      (hA.trans_le (show (A:ℝ) ≤ M by exact_mod_cast (by unfold M; omega : A ≤ M)))
  apply h M hm
  filter_upwards [eventually_ge_atTop (2*M)] with k hk hs
  have hd : 2 ≤ k/M := (Nat.le_div_iff_mul_le hm).mpr hk
  have hd' : 0 < ((k/M:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < k/M)
  have hb : 1 < C*k := lt_of_lt_of_le
    (by exact_mod_cast (by omega : 1 < k) : 1 < (k:ℝ)) (le_mul_of_one_le_left (Nat.cast_nonneg _) hc)
  have hkm := Nat.div_mul_le_self k M
  have hdD := Nat.mul_le_mul_left (k/M) (show Higher.count r ≤ M by unfold M; omega)
  have h1 := spread hb hr (show r < k+r by omega) (hdD.trans (by omega)) hd
    (by simpa only [Nat.add_sub_cancel] using hs)
  rw [Nat.cast_add] at h1
  have h2 := mul_lt_mul_of_pos_left hM hd'
  have h3 := mul_le_mul_of_nonneg_right (show ((k/M:ℕ):ℝ) * M ≤ k by exact_mod_cast hkm)
    (sub_pos.mpr hl).le
  have hcr := zero_lt_one.trans_le (ceiling_ge_one hr)
  linarith [mul_nonneg hcr.le (Nat.cast_nonneg (α := ℝ) r)]

#print axioms coherence
#print axioms spread_iff

end RA18.Surplus
