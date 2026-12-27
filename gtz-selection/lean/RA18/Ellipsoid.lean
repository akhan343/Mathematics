module
public import RA18.Dual
public import RA18.Lift
@[expose] public section

/-! An order-preserving reduction in rank three. In a minimal obstruction,
a unique centered ellipsoid must pass through the six unscaled rows. -/
open Matrix Finset
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι]

abbrev V3 := Fin 3 → ℝ
abbrev V6 := Fin 6 → ℝ

def mono3 (u : V3) : V6 :=
  ![(u 0)^2,(u 1)^2,(u 2)^2,u 0*u 1,u 0*u 2,u 1*u 2]
def eval3 (x : V3) : V6 :=
  ![(x 0)^2,(x 1)^2,(x 2)^2,2*x 0*x 1,2*x 0*x 2,2*x 1*x 2]
def design (A : Frame ι 3) : Frame ι 6 := Matrix.of fun i => mono3 (A i)
def positiveQuad (z : V6) : Prop := ∀ u : V3, u ≠ 0 → 0 < mono3 u ⬝ᵥ z

lemma mono3_ne {u : V3} (hu : u ≠ 0) : mono3 u ≠ 0 := by
  intro h
  apply hu
  ext i
  fin_cases i
  · simpa [mono3] using congrFun h 0
  · simpa [mono3] using congrFun h 1
  · simpa [mono3] using congrFun h 2

lemma square_eval (u x : V3) : mono3 u ⬝ᵥ eval3 x = (u ⬝ᵥ x)^2 := by
  simp [mono3,eval3,dotProduct,Fin.sum_univ_succ]
  ring

lemma moment3 (A : Frame ι 3) (f : ι → ℝ) (x : V3) :
    ((design A)ᵀ *ᵥ f) ⬝ᵥ eval3 x = ∑ i, f i * ((A *ᵥ x) i)^2 := by
  rw [mulVec_transpose,← dotProduct_mulVec]
  exact sum_congr rfl (fun i _ => congrArg (f i * ·) (square_eval (A i) x))

lemma immovable (A : Frame ι 3) (hsize : Fintype.card ι = 6)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1) (h : ¬ Weighted A w)
    (f : ι → ℝ) (hn : 0 ≤ ∑ i, f i)
    (hf : ∀ x, ∑ i, f i * ((A *ᵥ x) i)^2 ≤ 0) : f = 0 := by
  classical
  by_contra hne
  have hp : ∃ i, 0 < f i := by
    by_contra! hall
    have hneg : ∀ i ∈ univ, f i ≤ 0 := fun i _ => hall _
    exact hne (funext fun i => (sum_eq_zero_iff_of_nonpos hneg).mp
      (le_antisymm (sum_nonpos hneg) hn) i (mem_univ i))
  obtain ⟨i,hi,hmin⟩ := exists_min_image (univ.filter fun i => 0 < f i)
    (fun i => w i / f i) (by simpa [Finset.Nonempty] using hp)
  have hfi := (mem_filter.mp hi).2
  let z := w i / f i
  have hz : 0 ≤ z := div_nonneg (hw _) hfi.le
  let u := fun j => w j - z * f j
  have hui : u i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ (w i) hfi.ne').symm
  have hu (j) (_ : j ∈ univ.erase i) : 0 ≤ u j := by
    apply sub_nonneg.mpr
    rcases le_or_gt (f j) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos hz h).trans (hw _)
    exact (le_div_iff₀ h).mp (hmin j (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hsum : ∑ j ∈ univ.erase i, u j ≤ 1 := by
    rw [sum_erase_eq_sub (mem_univ i),hui,sub_zero]
    simp only [u,sum_sub_distrib,← mul_sum]
    exact (sub_le_self _ (mul_nonneg hz hn)).trans hs
  obtain ⟨t,ht,hh⟩ := small A (univ.erase i)
    (by rw [card_erase_of_mem (mem_univ i),card_univ,hsize]) u hu hsum
  apply h
  refine ⟨t,ht,fun x => le_trans ?_ (hh x)⟩
  rw [sum_erase_eq_sub (mem_univ i),hui,zero_mul,sub_zero]
  simp only [u,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  linarith [mul_nonpos_of_nonneg_of_nonpos hz (hf x)]

/-- A bad six-row instance has a unique interpolating quadratic form, which
is strictly positive in every nonzero direction. -/
theorem six_ellipsoid (A : Frame ι 3) (hsize : Fintype.card ι = 6)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1) (h : ¬ Weighted A w) :
    full (design A) ∧ ∃ z : V6, design A *ᵥ z = 1 ∧ positiveQuad z := by
  let M := design A
  have hv (f : ι → ℝ) (he : Mᵀ *ᵥ f = 0) : f = 0 := by
    have eq (x) : ∑ i, f i * ((A *ᵥ x) i)^2 = 0 := by
      rw [← moment3, he, zero_dotProduct]
    rcases le_total 0 (∑ i, f i) with hn|hn
    · exact immovable A hsize w hw hs h f hn (fun x => (eq x).le)
    · have hneg := immovable A hsize w hw hs h (-f) (by simpa using hn)
        (fun x => by simp [neg_mul,eq])
      simpa using hneg
  have hi : Function.Injective Mᵀ.mulVecLin := by
    intro a b hab
    apply sub_eq_zero.mp
    exact hv _ (by rw [mulVec_sub]; exact sub_eq_zero.mpr hab)
  have ht : Function.Surjective Mᵀ.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hsize])).mp hi
  have hin : Function.Injective M.mulVecLin := by
    intro a b hab
    obtain ⟨f,hf⟩ := ht (a-b)
    change Mᵀ *ᵥ f = a-b at hf
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    calc
      _ = (Mᵀ *ᵥ f) ⬝ᵥ (a-b) := congrArg (· ⬝ᵥ (a-b)) hf.symm
      _ = 0 := by
        rw [mulVec_transpose,← dotProduct_mulVec,mulVec_sub,
          show M *ᵥ a = M *ᵥ b from hab,sub_self,dotProduct_zero]
  have hu : Function.Surjective M.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hsize])).mp hin
  obtain ⟨z,hz⟩ := hu 1
  change M *ᵥ z = 1 at hz
  refine ⟨hin,z,hz,fun y hy => ?_⟩
  by_contra! hn
  obtain ⟨f,hf⟩ := ht (-mono3 y)
  change Mᵀ *ᵥ f = -mono3 y at hf
  have hsum : 0 ≤ ∑ i, f i := by
    have eq : (Mᵀ *ᵥ f) ⬝ᵥ z = ∑ i, f i := by
      rw [mulVec_transpose,← dotProduct_mulVec,hz]
      simp [dotProduct]
    rw [← eq,hf,neg_dotProduct]
    exact neg_nonneg.mpr hn
  have hf0 := immovable A hsize w hw hs h f hsum (fun x => by
    rw [← moment3,hf,neg_dotProduct,square_eval]
    exact neg_nonpos.mpr (sq_nonneg _))
  rw [hf0,mulVec_zero] at hf
  exact mono3_ne hy (neg_eq_zero.mp hf.symm)

theorem ellipsoid_reduction (A : Frame ι 3) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i ≤ 1) (h : ¬ Weighted A w) :
    ∃ s : Finset ι, s.card = 6 ∧
      let B := A.submatrix (fun i : s => i.val) id
      full (design B) ∧ (∃ z, design B *ᵥ z = 1 ∧ positiveQuad z) ∧
      ∃ u : s → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1 ∧ ¬ Weighted B u := by
  obtain ⟨s,u,_,hc,hu,hm,he⟩ := compress (fun i => mono3 (A i)) univ w (fun i _ => hw i)
  have heq (x) : ∑ i ∈ s, u i * ((A *ᵥ x) i)^2 = ∑ i, w i * ((A *ᵥ x) i)^2 := by
    have hx (i) : ((A *ᵥ x) i)^2 = ∑ j, mono3 (A i) j * eval3 x j := (square_eval _ _).symm
    simp only [hx,moment,he]
  have hbad : ¬ On A s u := by
    rintro ⟨t,ht,hx⟩
    exact h ⟨t,ht,fun x => (heq x).symm.le.trans (hx x)⟩
  have hn : s.card = 6 := by
    by_contra hne
    exact hbad (small A s (by omega) u hu (hm.trans hs))
  let B := A.submatrix (fun i : s => i.val) id
  have hB : ¬Weighted B (fun i => u i.val) := fun h => hbad (On.extend h)
  have ht : ∑ i : s, u i.val ≤ 1 := by rw [sum_coe_sort]; exact hm.trans hs
  have hp (i : s) := hu _ i.property
  obtain ⟨hf,hz⟩ := six_ellipsoid B (by rw [Fintype.card_coe,hn]) _ hp ht hB
  exact ⟨s,hn,hf,hz,_,hp,ht,hB⟩

theorem nonelliptic (A : Frame ι 3) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i ≤ 1) (z : V6) (hz : design A *ᵥ z = 1) (hn : ¬ positiveQuad z) :
    Weighted A w := by
  by_contra h
  obtain ⟨s,_,hf,⟨y,hy,hp⟩,_⟩ := ellipsoid_reduction A w hw hs h
  have he : z = y := hf (by rw [hy]; ext i; exact congrFun hz i.val)
  exact hn (he.symm ▸ hp)


lemma uniform_capture (A : Frame ι 3)
    (h : Weighted A (fun _ => (Fintype.card ι:ℝ)⁻¹)) :
    Captures (signals A) 3 (Fintype.card ι:ℝ)⁻¹ := by
  obtain ⟨t,ht,hx⟩ := h
  exact ⟨t,ht,fun x => by rw [mul_sum]; exact hx x⟩

theorem rank_three_quadric (U : Frame ι 3) (ho : ortho U)
    (hr : 3 ≤ Fintype.card ι) (z : V6) (hz : design U *ᵥ z = 1)
    (hn : ¬ positiveQuad z) :
    ∃ e : Fin 3 ↪ ι, inverseBound (Fintype.card ι) (rows U e) := by
  have hp : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have hw : ∑ _i : ι, (Fintype.card ι:ℝ)⁻¹ ≤ 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
  have h := uniform_capture U (nonelliptic U _ (fun _ => by positivity) hw z hz hn)
  obtain ⟨e,he⟩ := matrix_capture ho hr h
  exact ⟨e, floor_iff_inverse.mp fun x => (inv_mul_le_iff₀ hp).mp (he x)⟩

end RA18
