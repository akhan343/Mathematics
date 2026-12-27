module
public import RA18.SplitEquality
@[expose] public section
/-! Complementary transport of a failed strict comparison at a fixed index set. -/
open Matrix Finset
noncomputable section
namespace RA18.Equality
open Contact Complete Cuts
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ℕ}
variable {A : Frame ι r} {C : Frame ι k} {S : Finset ι} {w : ι → ℝ}

def Paid (A : Frame ι r) (w : ι → ℝ) (S : Finset ι) :=
  ∀ x, Contact.cost A w x ≤ sample A S x

def Blocked (A : Frame ι r) (w : ι → ℝ) (S : Finset ι) :=
  ∃ x, x ≠ 0 ∧ sample A S x ≤ Contact.cost A w x

def Spanning (A : Frame ι r) (w : ι → ℝ) :=
  ∀ x, x ≠ 0 → 0 < Contact.cost A w x

omit [DecidableEq ι] in
lemma spanning (h : full A) (hw : ∀ i, 0 < w i) : Spanning A w := by
  intro x hx
  have hn : A *ᵥ x ≠ 0 := fun e => hx (h (e.trans A.mulVec_zero.symm))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact sum_pos' (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))
    ⟨i,mem_univ _,mul_pos (hw i) (sq_pos_of_ne_zero hi)⟩

omit [DecidableEq ι] in
lemma full_of_spanning (hp : Spanning A w) : full A := by
  intro x y h
  by_contra hn
  have hl := hp _ (sub_ne_zero.mpr hn)
  simp [Contact.cost,mulVec_sub,h] at hl

omit [DecidableEq ι] in
lemma RowBasis.of_paid (hp : Spanning A w) (hc : Paid A w S) : Cuts.RowBasis A S := by
  intro x hx
  by_contra! hn
  have hz : sample A S x = 0 := sum_eq_zero fun i hi => by change (A i ⬝ᵥ x)^2 = 0; rw [hn i hi];norm_num
  exact (hp x hx).not_ge ((hc x).trans_eq hz)

omit [DecidableEq ι] in
lemma solve_on (hs : S.card = k) (hb : Cuts.RowBasis (rescale C w) S)
    (hw : ∀ i, 0 < w i) (hl : ∀ i, w i < 1) (x : ι → ℝ) :
    ∃ z, ∀ i ∈ S, (C *ᵥ z) i = w i * x i := by
  let M := C.submatrix (fun i : S => i.val) id
  have inj : Function.Injective M.mulVecLin := by
    intro u v h
    by_contra hn
    obtain ⟨i,hi,he⟩ := hb _ (sub_ne_zero.mpr hn)
    have hz : (C *ᵥ (u-v)) i = 0 := by
      rw [mulVec_sub,Pi.sub_apply,sub_eq_zero]; exact congrFun h ⟨i,hi⟩
    apply he
    have hz' := rescale_sq C w hw hl (u-v) i
    rw [hz] at hz'
    exact sq_eq_zero_iff.mp (hz'.trans (by ring))
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := M.mulVecLin)
    (by simp [hs])).mp inj (fun i : S => w i * x i) |>.imp fun _ h i hi => congrFun h ⟨i,hi⟩

lemma defect (ho : Aᵀ * C = 0) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i < 1)
    {x : Fin r → ℝ} {z : Fin k → ℝ}
    (he : ∀ i ∈ S, (C *ᵥ z) i = w i * (A *ᵥ x) i) :
    sample (rescale C w) S z - Contact.cost (rescale C w) w z ≤ sample A Sᶜ x - Contact.cost A w x := by
  let a := A *ᵥ x
  let b := C *ᵥ z
  have horth : b ⬝ᵥ a = 0 := by
    unfold b a
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,ho,zero_mulVec,zero_dotProduct]
  let d i := ((rescale C w *ᵥ z) i)^2
  have hleft (i : ι) (hi : i ∈ S) :
      d i - w i * d i + w i * (a i)^2 = 2 * (b i * a i) := by
    unfold d a b
    rw [rescale_sq C w hw hl,he i hi]
    have h1 := (hw i).ne'
    have h2 := (sub_pos.mpr (hl i)).ne'
    field_simp;ring
  have hright (i : ι) (_hi : i ∈ Sᶜ) :
      (w i * (a i)^2 - (a i)^2) - w i * d i ≤ 2 * (b i * a i) := by
    have h1 := (hw i).ne'
    have h2 := sub_pos.mpr (hl i)
    have heq : w i * d i = (b i)^2/(1-w i) := by
      unfold d b;rw [rescale_sq C w hw hl];field_simp
    rw [heq,sub_le_comm,le_div_iff₀ h2]
    nlinarith [sq_nonneg ((1-w i)*a i + b i)]
  have hL := sum_congr (s₁:=S) rfl hleft
  have hR := sum_le_sum hright
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at hL hR
  unfold dotProduct at horth
  rw [← sum_add_sum_compl S] at horth
  change (∑ i ∈ S, d i) - (∑ i, w i * d i) ≤
    (∑ i ∈ Sᶜ, (a i)^2) - (∑ i, w i * (a i)^2)
  rw [← sum_add_sum_compl S (fun i => w i * d i),← sum_add_sum_compl S (fun i => w i * (a i)^2)]
  linarith

lemma paid_complement (hs : S.card=k) (ho : Aᵀ * C = 0)
    (hc : full C) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i < 1)
    (hg : Paid (rescale C w) w S) : Paid A w Sᶜ := by
  intro x
  have hb := RowBasis.of_paid (spanning (full_rescale C hc w hw hl) hw) hg
  obtain ⟨z,hz⟩ := solve_on hs hb hw hl (A *ᵥ x)
  exact sub_nonneg.mp ((sub_nonneg.mpr (hg z)).trans (defect ho hw hl hz))

lemma blocked_complement (hs : S.card=k) (ho : Aᵀ * C = 0)
    (ha : full A) (hc : full C) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i < 1)
    (hg : Blocked A w Sᶜ) : Blocked (rescale C w) w S := by
  by_contra hn
  unfold Blocked at hn
  push Not at hn
  have hg' : Paid (rescale C w) w S := by
    intro z
    by_cases he : z = 0
    · simp [he,Contact.cost,sample]
    exact (hn z he).le
  have hb := RowBasis.of_paid (spanning (full_rescale C hc w hw hl) hw) hg'
  obtain ⟨x,hx,ht⟩ := hg
  obtain ⟨z,hz⟩ := solve_on hs hb hw hl (A *ᵥ x)
  have hnz : z ≠ 0 := by
    intro he
    rw [he,mulVec_zero] at hz
    have h0 (i : ι) (hi : i ∈ S) : (A *ᵥ x) i = 0 :=
      (mul_eq_zero.mp (hz i hi).symm).resolve_left (hw i).ne'
    have hx' := spanning ha hw x hx
    have hz' : ∑ i ∈ S, w i * ((A *ᵥ x) i)^2 = 0 := sum_eq_zero fun i hi => by simp [h0 i hi]
    unfold Contact.cost at ht hx'
    rw [← sum_add_sum_compl S,hz',zero_add] at ht hx'
    have hne : ∃ j ∈ Sᶜ, 0 < ((A *ᵥ x) j)^2 := by
      by_contra! h
      exact hx'.not_ge (sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i).le (h i hi))
    obtain ⟨j,hj,hp⟩ := hne
    exact ht.not_gt (sum_lt_sum (fun i _ => mul_le_of_le_one_left (sq_nonneg _) (hl i).le)
      ⟨j,hj,mul_lt_of_lt_one_left hp (hl j)⟩)
  exact (sub_pos.mpr (hn z hnz)).not_ge ((defect ho hw hl hz).trans (sub_nonpos.mpr ht))

theorem feasible_complement (hn : Fintype.card ι = r+k) (ho : Aᵀ * C = 0)
    (ha : full A) (hc : full C) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i < 1)
    (hf : Feasible A w) : Feasible (rescale C w) w := by
  refine ⟨hf.1,hf.2.1,fun ⟨T,hT⟩ => blocked_complement hT ho ha hc hw hl ?_⟩
  exact hf.2.2 ⟨Tᶜ,by rw [card_compl,hT,hn]; omega⟩

#print axioms paid_complement
#print axioms feasible_complement
end RA18.Equality

