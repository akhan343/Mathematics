module
public import RA18.Plane
public import RA18.Spectral
@[expose] public section

/-! A bound for a repeated local construction. There is no row normalization
hypothesis in the energy form, even on the parent. -/
open Finset Matrix
noncomputable section
namespace RA18
variable {ι κ X Y : Type} [Fintype ι] [Fintype κ] {k q r : ℕ}

def Captures (a : ι → X → ℝ) (k : ℕ) (p : ℝ) : Prop :=
  ∃ s : Finset ι, s.card ≤ k ∧ ∀ x, p * (∑ i, (a i x)^2) ≤ ∑ i ∈ s, (a i x)^2

lemma Good.capture {a : ι → X → ℝ} (ha : Good a k) :
    Captures a k (Fintype.card ι : ℝ)⁻¹ := by
  obtain ⟨s,hs,h⟩ := ha (fun _ => (Fintype.card ι : ℝ)⁻¹) (fun _ => 1)
    (fun _ => by positivity) (by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      rcases eq_or_ne (Fintype.card ι : ℝ) 0 with he|he
      · simp [he]
      · rw [mul_inv_cancel₀ he]) (fun _ => zero_le_one)
  exact ⟨s,hs,fun x => by simpa only [demand,cost,one_mul,← mul_sum] using h x⟩

omit [Fintype ι] in
lemma all_count (a : ι → X → ℝ) (x : X) (s : Finset ι) {e : Fin r ≃ s} :
    ∑ j, (a (e j) x)^2 = ∑ i ∈ s, (a i x)^2 :=
  (e.sum_comp (fun i => (a i x)^2)).trans (s.sum_coe_sort (fun i => (a i x)^2))

def signals (U : Frame ι r) := fun i x => (U *ᵥ x) i

theorem matrix_capture {U : Frame ι r} (ho : ortho U) (hr : r ≤ Fintype.card ι)
    {p : ℝ} (h : Captures (signals U) r p) :
    ∃ e : Fin r ↪ ι, ∀ x, p * (x ⬝ᵥ x) ≤ (rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x) := by
  obtain ⟨s,hs,h⟩ := h
  obtain ⟨u,hsub,_,hu⟩ := exists_subsuperset_card_eq (subset_univ s) hs
    (show r ≤ (univ : Finset ι).card by simpa)
  let e := (equivFinOfCardEq hu).symm
  refine ⟨⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩,fun x => ?_⟩
  have hh := (h x).trans (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sq_nonneg _)
  rw [← all_count _ _ _ (e := e)] at hh
  rw [← norm_eq ho x]
  simp only [signals,sq] at hh
  exact hh

theorem structured {U : Frame ι r} (ho : ortho U) (hr : r ≤ Fintype.card ι)
    (hn : 0 < Fintype.card ι) (h : Good (signals U) r) :
    ∃ e : Fin r ↪ ι, inverseBound (Fintype.card ι) (rows U e) := by
  obtain ⟨e,he⟩ := matrix_capture ho hr h.capture
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  exact ⟨e, floor_iff_inverse.mp fun x => (inv_mul_le_iff₀ hp).mp (he x)⟩

/-- A repeated scalar interface, with q private coordinates per parent row.
The output data take values in any space X. -/
theorem transfer {a : ι → X → ℝ} {p : ℝ} (ha : Captures a k p)
    (hp : 0 ≤ p) (hp' : p < 1) (hm : 0 < Fintype.card κ)
    (b : κ → Y → ℝ) (t : Y → ℝ) (ht : ∃ y, t y ≠ 0) (hb : Good (mark t b) (q+1))
    (v : ι → X → Y) (hv : ∀ i x, t (v i x) = a i x) :
    Captures (fun ij : ι × κ => fun x => b ij.2 (v ij.1 x))
      (Fintype.card ι * q + k) (p / Fintype.card κ) := by
  classical
  let m : ℝ := Fintype.card κ
  have hm' : 0 < m := by unfold m; exact_mod_cast hm
  obtain ⟨s,hs,he⟩ := ha
  have hsum : 1-p + ∑ _ : κ, (p/m) ≤ 1 := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change 1-p + m * (p/m) ≤ 1
    rw [mul_div_cancel₀ _ hm'.ne']
    linarith
  obtain ⟨z,hz,⟨u,hu,hu'⟩,⟨w,hw,hw'⟩⟩ := balance hb ht
    (fun _ => div_nonneg hp hm'.le) (fun _ => zero_le_one) (sub_pos.mpr hp') hsum
  let S := fun i => if i ∈ s then u else w
  let F := (Equiv.sigmaEquivProd ι κ).toEmbedding
  refine ⟨(univ.sigma (α := fun _ : ι => κ) S).map F,?_,fun x => ?_⟩
  · rw [card_map,card_sigma]
    calc
      _ ≤ ∑ i, (q + if i ∈ s then 1 else 0) := by
        refine sum_le_sum fun i _ => ?_
        unfold S; split
        · exact hu
        · simpa only [add_zero] using hw
      _ = Fintype.card ι * q + s.card := by
        rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul]
        simp
      _ ≤ _ := by omega
  · have localBound (i) :
        p/m * (∑ j, (b j (v i x))^2) +
          z * ((if i ∈ s then (a i x)^2 else 0) - p*(a i x)^2) ≤
          ∑ j ∈ S i, (b j (v i x))^2 := by
      by_cases hi : i ∈ s
      · specialize hu' (v i x)
        simp only [demand,cost,one_mul,hv,← mul_sum] at hu'
        simp only [S,hi,ite_true]
        linarith
      · specialize hw' (v i x)
        simp only [demand,cost,one_mul,hv,← mul_sum] at hw'
        simp only [S,hi,ite_false]
        linarith
    have hg := sum_le_sum (s := univ) (fun i _ => localBound i)
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_ite_mem,univ_inter,← mul_sum] at hg
    rw [Fintype.sum_prod_type,sum_map,sum_sigma]
    exact (le_add_of_nonneg_right (mul_nonneg hz (sub_nonneg.mpr (he x)))).trans hg

/-- A scalar mixture with one fresh real variable per row cannot lower the
captured fraction faster than division by the block size. -/
theorem real_lift {a : ι → X → ℝ} {p : ℝ} (ha : Captures a k p)
    (hp : 0 ≤ p) (hp' : p < 1) (hm : 0 < Fintype.card κ)
    (u v : κ → ℝ) (y : ι → X → ℝ) :
    Captures (fun ij : ι × κ => fun x => u ij.2 * a ij.1 x + v ij.2 * y ij.1 x)
      (Fintype.card ι + k) (p / Fintype.card κ) := by
  let b : κ → ℝ × ℝ → ℝ := fun j x => u j * x.1 + v j * x.2
  have hb : Good (mark Prod.fst b) (1+1) := by
    apply plane _ Prod.fst Prod.snd (Option.elim' 1 u) (Option.elim' 0 v)
    rintro (_|i) x
    · simp [mark,Option.elim']
    · rfl
  simpa only [mul_one] using transfer ha hp hp' hm b Prod.fst
    ⟨(1,0),one_ne_zero⟩ hb (fun i x => (a i x,y i x)) (fun _ _ => rfl)

end RA18
