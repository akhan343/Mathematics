module
public import RA18.ThreeBridge
public import RA18.Reduction
public import RA18.Price
@[expose] public section

/-! A rank recurrence for weighted square selection after the pivot
and moment reduction of Samuil Petkov. The input mass and output mass
are independent parameters. -/
open Matrix Finset
noncomputable section
namespace RA18.Higher

variable {r k : ℕ} {b s : ℝ} {ι : Type} [Fintype ι]

def Mass (r : ℕ) (s : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι], ∀ A : Frame ι r, ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
    (∑ i, w i) ≤ s → Weighted A w

def CoMass (k : ℕ) (s : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {r : ℕ}, ∀ A : Frame ι r, Fintype.card ι = r+k →
    ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) ≤ s → Weighted A w

def count (r : ℕ) := (r+1).choose 2

def tag (r : ℕ) : Fin (count r) ≃ Sym2 (Fin r) :=
  (Fintype.equivFinOfCardEq (by simp [Sym2.card,count])).symm

lemma moments (A : Frame ι r) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ (t : Finset ι) (u : ι → ℝ), t.card ≤ count r ∧
      (∀ i ∈ t, 0 < u i) ∧ ∑ i ∈ t, u i ≤ ∑ i, w i ∧
      ∀ x, ∑ i ∈ t, u i * ((A *ᵥ x) i)^2 = ∑ i, w i * ((A *ᵥ x) i)^2 := by
  classical
  obtain ⟨t,u,_,hc,hu,hm,he⟩ := compress (fun i j => products (A i) (tag r j))
    univ w (fun i _ => hw i)
  let v := t.filter (fun i => 0 < u i)
  have hsub : v ⊆ t := filter_subset _ _
  refine ⟨v,u,(card_le_card hsub).trans hc,fun _ h => (mem_filter.mp h).2,
    (sum_le_sum_of_subset_of_nonneg hsub (fun i h _ => hu i h)).trans hm,fun x => ?_⟩
  have hg (j k : Fin r) :
      ∑ i ∈ v, u i * (A i j * A i k) = ∑ i, w i * (A i j * A i k) := by
    have hf := he ((tag r).symm s(j,k))
    simp only [Equiv.apply_symm_apply] at hf
    apply Eq.trans _ hf
    apply sum_subset hsub
    intro i hi hn
    have hz : u i = 0 := (hu i hi).eq_or_lt.resolve_right
      (fun h => hn (mem_filter.mpr ⟨hi,h⟩)) |>.symm
    simp [hz]
  have ho (S : Finset ι) (a : ι → ℝ) :
      ∑ i ∈ S, a i * ((A *ᵥ x) i)^2 =
      ∑ j, ∑ k, (∑ i ∈ S, a i * (A i j * A i k)) * (x j * x k) := by
    simp only [mulVec,dotProduct,sq,sum_mul,mul_sum]
    rw [sum_comm (s := S)]
    apply sum_congr rfl
    intro j _
    rw [sum_comm (s := S)]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  rw [ho,ho]
  simp_rw [hg]

lemma compression (h : ∀ {ι : Type} [Fintype ι], ∀ A : Frame ι r, Fintype.card ι ≤ count r →
    ∀ w : ι → ℝ, (∀ i, 0 < w i) → (∑ i,w i) ≤ s → Weighted A w) :
    Mass r s := by
  intro ι inst A w hw hs
  obtain ⟨t,u,hc,hu,hm,he⟩ := moments A w hw
  obtain ⟨v,hv,hf⟩ : On A t u := On.extend (h _
    (by rw [Fintype.card_coe]; exact hc) _ (fun i => hu _ i.property)
    (by rw [sum_coe_sort]; exact hm.trans hs))
  exact ⟨v,hv,fun x => (he x).symm.le.trans (hf x)⟩

lemma dependent (h : Mass r b) (A : Frame ι (r+1)) (v : Fin (r+1) → ℝ)
    (hv : v ≠ 0) (hz : A *ᵥ v = 0) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : (∑ i,w i) ≤ b) :
    ∃ t : Finset ι, t.card ≤ r ∧
      ∀ x, ∑ i, w i * ((A *ᵥ x) i)^2 ≤ ∑ i ∈ t, ((A *ᵥ x) i)^2 := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  let B := A.submatrix id j.succAbove
  obtain ⟨t,ht,hh⟩ := h B w hw hs
  refine ⟨t,ht,fun x => ?_⟩
  let y := x - (x j/v j) • v
  have he : A *ᵥ x = A *ᵥ y := by
    unfold y
    rw [mulVec_sub,mulVec_smul,hz,smul_zero,sub_zero]
  have hy : y j = 0 := by
    unfold y
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hj,sub_self]
  have eq : A *ᵥ y = B *ᵥ (y ∘ j.succAbove) := by
    ext i
    unfold mulVec dotProduct
    rw [Fin.sum_univ_succAbove _ j,hy,mul_zero,zero_add]
    rfl
  rw [he,eq]
  exact hh _

/-- Sufficient scalar condition for one step, with previous rank r. -/
def Criterion (r : ℕ) (b s : ℝ) : Prop :=
  let u := s / (count (r+1) : ℝ)
  s * (b-s+r+u) ≤ ((r:ℝ)+1) * (b-s+((r:ℝ)+1)*u)

lemma tangent {a q x u : ℝ} (ha : 0 < a) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hu : 0 ≤ u) :
    x + q*x*(1-x)/(a+(q+1)*x) ≤
      (a*(a+q)+2*a*u+(q+1)*u^2)/(a+(q+1)*u)^2 * x +
      q*(a+q+1)*u^2/(a+(q+1)*u)^2 := by
  have h : 0 ≤ a*q*(a+q+1)*(x-u)^2 := by positivity
  field_simp
  linarith only [h]

lemma pivot_exists [Nonempty ι] (r : ℕ) (hr : 0 < r)
    (hbs : s < b) (hb : b ≤ 1) (hc : Criterion r b s)
    (hn : Fintype.card ι ≤ count (r+1))
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i,w i ≤ s)
    (p : ι → ℝ) (hp : ∑ i, p i = (r:ℝ)+1) :
    ∃ i, w i < p i ∧
      s-w i + (r:ℝ)*w i*(1-p i)/(p i-w i) ≤ b := by
  have hpos := (sum_pos (s := univ) (fun i _ => hw i) univ_nonempty).trans_le hs
  have hm : 0 < (count (r+1) : ℝ) :=
    by exact_mod_cast Fintype.card_pos.trans_le hn
  let q : ℝ := r
  let a := b-s
  let m := (count (r+1) : ℝ)
  let u := s / m
  have hq : 0 < q := by unfold q; exact_mod_cast hr
  have ha : 0 < a := sub_pos.mpr hbs
  have hu : 0 < u := div_pos hpos hm
  have hu' : u * m = s := div_mul_cancel₀ _ hm.ne'
  let slope := (a*(a+q)+2*a*u+(q+1)*u^2)/(a+(q+1)*u)^2
  let intercept := q*(a+q+1)*u^2/(a+(q+1)*u)^2
  have hsl : 0 ≤ slope := by unfold slope; positivity
  have hin : 0 ≤ intercept := by unfold intercept; positivity
  have hbound : slope*s + m*intercept ≤ q+1 := by
    have he : slope*s + m*intercept = s*(a+q+u)/(a+(q+1)*u) := by
      unfold slope intercept
      rw [← hu']
      field_simp
      ring
    rw [he]
    exact (div_le_iff₀ (by positivity)).mpr hc
  have he : ∃ i, w i + q*w i*(1-w i)/(a+(q+1)*w i) ≤ p i := by
    by_contra! h
    have hl := sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
      (h i).trans_le (tangent ha hq.le (hw i).le hu.le)
    change ∑ i, p i < ∑ i, (slope * w i + intercept) at hl
    rw [hp,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hl
    have hm' : (Fintype.card ι:ℝ) ≤ m := by unfold m; exact_mod_cast hn
    exact hl.not_ge ((add_le_add (mul_le_mul_of_nonneg_left hs hsl)
      (mul_le_mul_of_nonneg_right hm' hin)).trans hbound)
  obtain ⟨i,hi⟩ := he
  have hwi := hw i
  have hw' : 0 < 1-w i := sub_pos.mpr
    (((single_le_sum (s := univ) (f := w) (fun j _ => (hw j).le) (mem_univ i)).trans
      hs).trans_lt (hbs.trans_le hb))
  have hpi : w i < p i := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hi
  refine ⟨i,hpi,?_⟩
  have hh := (div_le_iff₀ (show 0 < a+(q+1)*w i by positivity)).mp
    (le_sub_left_of_add_le hi)
  apply add_le_of_le_sub_left
  rw [div_le_iff₀ (sub_pos.mpr hpi)]
  unfold q a at hh
  linarith only [hh]

def allowance [DecidableEq ι] (w g : ι → ℝ) (i : ι) (r p : ℝ) (j : ι) :=
  if j = i then 0 else w j + r*w i/((p-w i)*p) * (g j)^2

lemma allowance_sum [DecidableEq ι] (w g : ι → ℝ) (i : ι) (q p : ℝ)
    (hwi : 0 < w i) (hp : w i < p) (hs : ∑ j, w j ≤ s)
    (hg : g i = p) (he : g ⬝ᵥ g = p)
    (h : s-w i + q*w i*(1-p)/(p-w i) ≤ b) :
    ∑ j, allowance w g i q p j ≤ b := by
  have htotal : ∑ j, (g j)^2 = p := by simpa [sq,dotProduct] using he
  rw [← sum_erase_add _ _ (mem_univ i)]
  have hj (j) (hj : j ∈ univ.erase i) :
      allowance w g i q p j = w j + q*w i/((p-w i)*p) * (g j)^2 := by
    simp [allowance,(mem_erase.mp hj).1]
  rw [sum_congr rfl hj,sum_add_distrib,← mul_sum,sum_erase_eq_sub (mem_univ i),
    sum_erase_eq_sub (mem_univ i),htotal,hg,show allowance w g i q p i = 0 by simp [allowance],
    add_zero]
  have h₁ := hwi.trans hp
  have h₂ := sub_pos.mpr hp
  have he' : q*w i/((p-w i)*p) * (p-p^2) = q*w i*(1-p)/(p-w i) := by
    field_simp
  rw [he']
  linarith only [h,hs]

lemma scalar {w v : ℝ} (hw : 0 < w) (hv : 0 < v) (a t g : ℝ) :
    (a-t*g)^2/(w+v*g^2) ≤ a^2/w + t^2/v := by
  field_simp
  nlinarith only [sq_nonneg (a*v*g+t*w)]

def drop (U : Frame ι (r+1)) (a : Fin (r+1) → ℝ)
    (d : ι → ℝ) (p : ℝ) : Frame ι (r+1) :=
  Matrix.of fun j k => (U j k - ((U *ᵥ a) j/p) * a k) / Real.sqrt (d j)

omit [Fintype ι] in
lemma drop_eval (U : Frame ι (r+1)) (a : Fin (r+1) → ℝ)
    (d : ι → ℝ) (p : ℝ) (x) (j) :
    (drop U a d p *ᵥ x) j = ((U *ᵥ x) j - ((U *ᵥ a) j/p)*(a ⬝ᵥ x))/Real.sqrt (d j) := by
  unfold mulVec dotProduct
  simp only [drop,of_apply,div_mul_eq_mul_div,sub_mul,← sum_div,sum_sub_distrib,mul_assoc,← mul_sum]
  rfl

omit [Fintype ι] in
lemma drop_sq (U : Frame ι (r+1)) (a : Fin (r+1) → ℝ)
    (d : ι → ℝ) (p : ℝ) (x) (j) (hd : 0 ≤ d j) :
    ((drop U a d p *ᵥ x) j)^2 =
      ((U *ᵥ x) j - ((a ⬝ᵥ x)/p)*(U *ᵥ a) j)^2/d j := by
  rw [drop_eval,div_pow,Real.sq_sqrt hd]
  ring

lemma residual (h : Mass r b) (U : Frame ι (r+1)) (ho : ortho U)
    (i : ι) (p : ℝ) (hp : 0 < p) (he : U i ⬝ᵥ U i = p)
    (d : ι → ℝ) (hd : d i = 0) (hd' : ∀ j, j ≠ i → 0 < d j) (hs : ∑ j,d j ≤ b) :
    ∃ t : Finset ι, t.card ≤ r ∧ i ∉ t ∧
      ∀ x, x ⬝ᵥ x - p * ((U i ⬝ᵥ x)/p)^2 ≤
        ∑ j ∈ t, ((U *ᵥ x) j - ((U i ⬝ᵥ x)/p)*(U *ᵥ U i) j)^2/d j := by
  classical
  let V := drop U (U i) d p
  have hna : U i ≠ 0 := by
    intro h
    rw [h,zero_dotProduct] at he
    exact hp.ne he
  have hz : V *ᵥ U i = 0 := by
    ext j
    rw [show V = drop U (U i) d p from rfl,drop_eval,he,div_mul_cancel₀ _ hp.ne',sub_self,
      zero_div]
    rfl
  have hw (j) : 0 ≤ d j := by
    by_cases e : j = i
    · rw [e,hd]
    exact (hd' j e).le
  obtain ⟨S,hS,hh⟩ := dependent h V _ hna hz d hw hs
  refine ⟨S.erase i,card_erase_le.trans hS,notMem_erase _ _,fun x => ?_⟩
  let q := (U i ⬝ᵥ x)/p
  let y := x - q • U i
  have heq (j) : ((V *ᵥ x) j)^2 = ((U *ᵥ y) j)^2/d j := by
    rw [show V = drop U (U i) d p from rfl,drop_sq _ _ _ _ _ _ (hw j)]
    simp only [y,q,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have hi : (U *ᵥ y) i = 0 := by
    change U i ⬝ᵥ (x-q • U i) = 0
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,he,div_mul_cancel₀ _ hp.ne',sub_self]
  have ha (j) : d j * ((V *ᵥ x) j)^2 = (U *ᵥ y) j * (U *ᵥ y) j := by
    rw [heq,← sq]
    by_cases e : j = i
    · rw [e,hi]; simp
    exact mul_div_cancel₀ _ (hd' j e).ne'
  have hn : y ⬝ᵥ y = x ⬝ᵥ x - p * ((U i ⬝ᵥ x)/p)^2 := by
    unfold y q
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      dotProduct_comm x (U i),smul_eq_mul,he]
    field_simp
    ring
  rw [← hn,← norm_eq ho]
  have hu := hh x
  simp_rw [ha] at hu
  apply le_trans hu
  have hi' : ((V *ᵥ x) i)^2 = 0 := by rw [heq,hd,div_zero]
  have eq : ∑ j ∈ S.erase i, ((V *ᵥ x) j)^2 = ∑ j ∈ S, ((V *ᵥ x) j)^2 := by
    apply sum_subset (erase_subset _ _)
    intro j hj he'
    have ej : j = i := Classical.byContradiction fun hne => he' (mem_erase.mpr ⟨hne,hj⟩)
    rw [ej,hi']
  rw [← eq]
  exact sum_le_sum fun j _ => (drop_sq U (U i) d p x j (hw j)).le

lemma lift_pivot (h : Mass r b) (hr : 0 < r) (U : Frame ι (r+1)) (ho : ortho U)
    (w : ι → ℝ) (hw : ∀ j, 0 < w j) (hs : ∑ j,w j ≤ s)
    (i : ι) (p : ℝ) (he : U i ⬝ᵥ U i = p) (hp : w i < p)
    (hcut : s - w i + (r:ℝ)*w i*(1-p)/(p-w i) ≤ b) :
    ∃ t : Finset ι, t.card ≤ r+1 ∧
      ∀ x, x ⬝ᵥ x ≤ ∑ j ∈ t, ((U *ᵥ x) j)^2 / w j := by
  classical
  have hi := hw i
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hpi := hi.trans hp
  have hw' := sub_pos.mpr hp
  let g := U *ᵥ U i
  let v := (r:ℝ)*w i/((p-w i)*p)
  have hv : 0 < v := by unfold v; positivity
  let d := allowance w g i r p
  have heq (j) (hj : j ≠ i) : d j = w j + v*(g j)^2 := ite_eq_right hj
  have hd (j) (hj : j ≠ i) : 0 < d j := by
    rw [heq j hj]
    have := hw j
    positivity
  have ht : ∑ j,d j ≤ b := allowance_sum w g i _ p hi hp hs he
    ((norm_eq ho _).trans he) hcut
  obtain ⟨t,hc,hn,hq⟩ := residual h U ho i p hpi he d (by simp [d,allowance]) hd ht
  refine ⟨insert i t,by rw [card_insert_of_notMem hn]; omega,fun x => ?_⟩
  let z := (U i ⬝ᵥ x)/p
  have hl (j) (hj : j ∈ t) :
      ((U *ᵥ x) j - z*g j)^2 / d j ≤ ((U *ᵥ x) j)^2 / w j + z^2/v := by
    rw [heq j (fun hji => hn (hji ▸ hj))]
    exact scalar (hw j) hv _ _ _
  have h₁ := (hq x).trans (sum_le_sum hl)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (show (t.card:ℝ) ≤ r by exact_mod_cast hc)
    (show 0 ≤ z^2/v by positivity)
  have h₃ : (r:ℝ)*(z^2/v) + p*z^2 = ((U *ᵥ x) i)^2/w i := by
    change _ = (U i ⬝ᵥ x)^2/w i
    unfold z v
    field_simp
    ring
  rw [sum_insert hn]
  change x ⬝ᵥ x - p*z^2 ≤ _ at h₁
  linarith only [h₁,h₂,h₃]

lemma full_step [Nonempty ι] (h : Mass r b) (hr : 0 < r)
    (hbs : s < b) (hb : b ≤ 1) (hc : Criterion r b s)
    (A : Frame ι (r+1)) (hn : Fintype.card ι ≤ count (r+1)) (ha : full A)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i,w i ≤ s) :
    Weighted A w := by
  let C := Three.scale w A
  let U := normalizeFrame C
  have hf : full C := Three.scale_full w hw _ ha
  have ho : ortho U := normalized hf
  have he : ∑ i, U i ⬝ᵥ U i = (r:ℝ)+1 := by
    change (U * Uᵀ).trace = _
    rw [trace_mul_comm,show Uᵀ * U = 1 from ho]
    simp
  obtain ⟨i,hi,hcut⟩ := pivot_exists r hr hbs hb hc hn w hw hs _ he
  obtain ⟨t,ht,hq⟩ := lift_pivot h hr U ho w hw hs i _ rfl hi hcut
  refine ⟨t,ht,fun x => ?_⟩
  have hy : U *ᵥ (root C *ᵥ x) = C *ᵥ x := by
    rw [mulVec_mulVec]
    unfold U normalizeFrame
    rw [Matrix.mul_assoc,nonsing_inv_mul _ (root_unit hf),Matrix.mul_one]
  have hg := hq (root C *ᵥ x)
  rw [← norm_eq ho,hy] at hg
  have hx (j) : ((C *ᵥ x) j)^2 = w j * ((A *ᵥ x) j)^2 := by
    unfold C
    rw [Three.scale_eval,mul_pow,Real.sq_sqrt (hw j).le]
  have hx' (j) : ((C *ᵥ x) j)^2/w j = ((A *ᵥ x) j)^2 := by
    rw [hx,mul_div_cancel_left₀ _ (hw j).ne']
  simp_rw [hx'] at hg
  simpa only [dotProduct,← sq,hx] using hg

/-- One pivot gives a new mass in rank r+1. The only arithmetic
test on the two masses is the rational inequality Criterion. -/
theorem step (h : Mass r b) (hr : 0 < r) (hbs : s < b) (hb : b ≤ 1)
    (hc : Criterion r b s) : Mass (r+1) s := by
  apply compression
  intro ι inst A hn w hw hs
  cases isEmpty_or_nonempty ι with
  | inl h0 => exact ⟨∅,by simp,fun x => by simp⟩
  | inr h0 =>
    by_cases ha : full A
    · exact full_step h hr hbs hb hc A hn ha w hw hs
    unfold full Function.Injective at ha
    push Not at ha
    obtain ⟨x,y,hxy,hn⟩ := ha
    have hz : A *ᵥ (x-y) = 0 := by rw [mulVec_sub,hxy,sub_self]
    obtain ⟨t,ht,hh⟩ := dependent h A _ (sub_ne_zero.mpr hn) hz w
      (fun i => (hw i).le) (hs.trans hbs.le)
    exact ⟨t,by omega,hh⟩

theorem dual_step (h : CoMass r b) (hsb : s < b) (hb : b ≤ 1)
    (hnext : Mass (r+1) s) : CoMass (r+1) s := by
  classical
  intro ι inst k A hn w hw hs
  by_cases he : ∃ i, w i = 0
  · obtain ⟨i,hi⟩ := he
    have hh : On A (univ.erase i) w := by
      apply On.extend
      apply h _ (by rw [Fintype.card_coe,card_erase_of_mem (mem_univ i),card_univ]; omega)
        _ (fun j => hw _)
      rw [sum_coe_sort,sum_erase_eq_sub (mem_univ i),hi,sub_zero]
      exact hs.trans hsb.le
    obtain ⟨t,ht,hx⟩ := hh
    exact ⟨t,ht,fun x => by
      simpa [sum_erase_eq_sub (mem_univ i),hi] using hx x⟩
  push Not at he
  have hp (i) : 0 < w i := lt_of_le_of_ne (hw i) (he i).symm
  have hl (i) : w i < 1 :=
    ((single_le_sum (fun j _ => hw j) (mem_univ i)).trans hs).trans_lt (hsb.trans_le hb)
  obtain ⟨N,hN,ho⟩ := kernel_frame A hn.ge
  exact complement_at A N hn hN ho w hp hl (hnext _ _ hw hs)

def Both (r : ℕ) (s : ℝ) : Prop := Mass r s ∧ CoMass r s

theorem Both.next (h : Both r b) (hr : 0 < r) (hbs : s < b) (hb : b ≤ 1)
    (hc : Criterion r b s) : Both (r+1) s :=
  let hn : Mass (r+1) s := step h.1 hr hbs hb hc
  ⟨hn,dual_step h.2 hbs hb hn⟩

theorem start (h : Three.SixAt s) (hs : s < 1) : Both 3 s :=
  ⟨fun A w hw hw' => Three.weightedAt h hs A w hw hw',
    fun A hn w hw hw' => Three.corankAt h hs A hn w hw hw'⟩

theorem three : Both 3 0.78 := start Three.six_selection (by norm_num)

theorem four : Both 4 0.5486997 :=
  three.next (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Criterion,count,Nat.choose])

theorem five : Both 5 0.3637364 :=
  four.next (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Criterion,count,Nat.choose])

theorem six : Both 6 0.2314577 :=
  five.next (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Criterion,count,Nat.choose])

/-- The uniform mass gives an explicit squared inverse spectral bound
in either rank or complementary rank. -/
theorem Both.inverse (h : Both k s) (hs : 0 < s) {n : ℕ} (hn : 0 < n)
    (hr : r ≤ n) (hk : r = k ∨ n = r+k)
    (U : Frame (Fin n) r) (ho : ortho U) :
    ∃ e : Fin r ↪ Fin n, (rows U e).det ≠ 0 ∧
      ∀ y, ((rows U e)⁻¹ *ᵥ y) ⬝ᵥ ((rows U e)⁻¹ *ᵥ y) ≤
        (n:ℝ)/s * (y ⬝ᵥ y) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let w := fun _ : Fin n => s/n
  have hw (i) : 0 ≤ w i := (div_pos hs hp).le
  have ht : ∑ i, w i ≤ s := by
    unfold w
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
  have hW : Weighted U w := by
    rcases hk with he|he
    · subst r
      exact h.1 U _ hw ht
    exact h.2 U (by simpa using he) _ hw ht
  obtain ⟨t,hc,hh⟩ := hW
  have hg : Captures (signals U) r (s/n) :=
    ⟨t,hc,fun x => by rw [mul_sum]; exact hh x⟩
  obtain ⟨e,he⟩ := matrix_capture ho (by simpa using hr) hg
  have hfloor (x) : x ⬝ᵥ x ≤ (n:ℝ)/s * ((rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x)) := by
    apply (inv_mul_le_iff₀ (div_pos hp hs)).mp
    rw [inv_div]
    exact he x
  have hd : (rows U e).det ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hz⟩ := exists_mulVec_eq_zero_iff.mpr hz
    specialize hfloor x
    rw [hz,zero_dotProduct,mul_zero] at hfloor
    exact (self_pos hx).not_ge hfloor
  refine ⟨e,hd,fun y => ?_⟩
  simpa only [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
    using hfloor ((rows U e)⁻¹ *ᵥ y)


/-- Decimal coefficients are rounded upwards. -/
def Coefficient (k : ℕ) (c : ℝ) : Prop :=
  ∀ {n r : ℕ}, 1 ≤ r → r < n → min r (n-r) = k →
    ∀ U : Frame (Fin n) r, ortho U →
    ∃ e : Fin r ↪ Fin n, (rows U e).det ≠ 0 ∧
      ∀ y, ((rows U e)⁻¹ *ᵥ y) ⬝ᵥ ((rows U e)⁻¹ *ᵥ y) ≤ c^2 * n * (y ⬝ᵥ y)

theorem Both.coefficient (h : Both k s) (hs : 0 < s) (c : ℝ)
    (hc : 1 ≤ s * c^2) : Coefficient k c := by
  intro n r hr hn hk U ho
  obtain ⟨e,hd,he⟩ := h.inverse hs (by omega) hn.le (by omega) U ho
  refine ⟨e,hd,fun y => (he y).trans (mul_le_mul_of_nonneg_right ?_ (self_nn y))⟩
  rw [div_le_iff₀ hs]
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ (n:ℝ) by positivity)]

theorem coefficients :
    Coefficient 3 1.132278 ∧ Coefficient 4 1.349997 ∧
    Coefficient 5 1.658085 ∧ Coefficient 6 2.078568 :=
  ⟨three.coefficient (by norm_num) _ (by norm_num),
   four.coefficient (by norm_num) _ (by norm_num),
   five.coefficient (by norm_num) _ (by norm_num),
   six.coefficient (by norm_num) _ (by norm_num)⟩

#print axioms step
#print axioms Both.inverse
#print axioms three
#print axioms four
#print axioms five
#print axioms six
#print axioms coefficients

end RA18.Higher
