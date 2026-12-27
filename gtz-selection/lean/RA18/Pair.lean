module
public import RA18.Ellipsoid
@[expose] public section

/-! Simultaneous primal and complementary interpolation on a six-row obstruction. -/
open Matrix Finset
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
def fits (B : Frame ι 3) (d : ι → ℝ) : Prop :=
  full (design B) ∧ ∃ z, design B *ᵥ z = d ∧ positiveQuad z

lemma mono_scale (c : ℝ) (v : V3) : mono3 (c • v) = c^2 • mono3 v := by
  ext i
  fin_cases i <;> simp [mono3] <;> ring

omit [Fintype ι] in
lemma design_scale (N : Frame ι 3) (u : ι → ℝ) (hp : ∀ i, 0 < u i)
    (hl : ∀ i, u i < 1) (z : V6) (i : ι) :
    (design (rescale N u) *ᵥ z) i =
      (u i * (1-u i))⁻¹ * (design N *ᵥ z) i := by
  have he : mono3 (rescale N u i) = (u i * (1-u i))⁻¹ • mono3 (N i) := by
    have h := Real.sq_sqrt (inv_pos.mpr (mul_pos (hp i) (sub_pos.mpr (hl i)))).le
    exact (mono_scale _ (N i)).trans (congrArg (· • mono3 (N i)) h)
  change mono3 (rescale N u i) ⬝ᵥ z = _ * (mono3 (N i) ⬝ᵥ z)
  rw [he,smul_dotProduct,smul_eq_mul]

theorem complementary_fit (B : Frame ι 3) (hc : Fintype.card ι = 6)
    (u : ι → ℝ) (hp : ∀ i, 0 < u i) (hl : ∀ i, u i < 1) (hs : ∑ i, u i ≤ 1)
    (h : ¬ Weighted B u) (N : Frame ι 3) (hf : full N) (ho : Bᵀ * N = 0) :
    fits N (fun i => u i * (1-u i)) := by
  have hb : ¬ Weighted (rescale N u) u := fun hg =>
    h (complement_at B N hc hf ho u hp hl hg)
  obtain ⟨hi,z,hz,hq⟩ := six_ellipsoid _ hc u (fun i => (hp i).le) hs hb
  refine ⟨fun x y hxy => hi ?_,z,?_,hq⟩
  · ext i
    rw [design_scale N u hp hl,design_scale N u hp hl,hxy]
  · ext i
    have he := congrFun hz i
    rw [design_scale N u hp hl,Pi.one_apply] at he
    exact ((inv_mul_eq_one₀ (mul_pos (hp i) (sub_pos.mpr (hl i))).ne').mp he).symm

lemma normalize_failure (B : Frame ι 3) (hc : Fintype.card ι = 6)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1) (h : ¬ Weighted B w) :
    ∃ u, (∀ i, 0 < u i) ∧ (∀ i, u i < 1) ∧ ∑ i, u i = 1 ∧ ¬ Weighted B u := by
  classical
  let u := fun i => w i + (1 - ∑ j, w j) / 6
  have le (i) : w i ≤ u i := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hs) (by norm_num))
  have ht : ∑ i, u i = 1 := by
    simp only [u,sum_add_distrib,sum_const,card_univ,hc,nsmul_eq_mul]
    push_cast
    ring
  have hn : ¬ Weighted B u := by
    rintro ⟨t,ht,hx⟩
    exact h ⟨t,ht,fun x => (sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (le i) (sq_nonneg _))).trans (hx x)⟩
  have hu (i) := (hw i).trans (le i)
  have hp (i) : 0 < u i := by
    refine (hu i).lt_of_ne fun hz => ?_
    have hm : ∑ j ∈ univ.erase i, u j ≤ 1 := by
      rw [sum_erase_eq_sub (mem_univ i),ht,← hz,sub_zero]
    obtain ⟨t,ht',hx⟩ := small B (univ.erase i)
      (by rw [card_erase_of_mem (mem_univ i),card_univ,hc]) u (fun j _ => hu j) hm
    exact hn ⟨t,ht',fun x => by
      simpa only [sum_erase_eq_sub (mem_univ i),← hz,zero_mul,sub_zero] using hx x⟩
  refine ⟨u,hp,fun i => ?_,ht,hn⟩
  have ne : (univ.erase i).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ i),card_univ,hc]
    decide
  have hsum := sum_pos (fun j (_ : j ∈ univ.erase i) => hp j) ne
  rw [sum_erase_eq_sub (mem_univ i),ht] at hsum
  exact sub_pos.mp hsum

/-- Only six rows and two prescribed positive definite interpolants need be tested. -/
theorem paired_reduction (A : Frame ι 3) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1) (h : ¬ Weighted A w) :
    ∃ s : Finset ι, s.card = 6 ∧
      let B := A.submatrix (fun i : s => i.val) id
      fits B 1 ∧ ∃ u : s → ℝ, (∀ i, 0 < u i) ∧ (∀ i, u i < 1) ∧
        ∑ i, u i = 1 ∧ ¬ Weighted B u ∧
        ∃ N : Frame s 3, full N ∧ Bᵀ * N = 0 ∧ fits N (fun i => u i * (1-u i)) := by
  obtain ⟨s,hn,hf,hq,w',hw',hs',h'⟩ := ellipsoid_reduction A w hw hs h
  let B := A.submatrix (fun i : s => i.val) id
  have hc : Fintype.card s = 6 := by rw [Fintype.card_coe,hn]
  obtain ⟨u,hp,hl,ht,hu⟩ := normalize_failure B hc w' hw' hs' h'
  obtain ⟨N,hN,ho⟩ := kernel_frame (k := 3) B hc.ge
  exact ⟨s,hn,⟨hf,hq⟩,u,hp,hl,ht,hu,N,hN,ho,complementary_fit B hc u hp hl ht.le hu N hN ho⟩

end RA18
