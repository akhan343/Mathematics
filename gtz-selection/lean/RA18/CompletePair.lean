module
public import RA18.Spectral
@[expose] public section

/-! Strict two-row exchange from an obtuse simplex. -/
open Finset Matrix
noncomputable section
namespace RA18.Complete

variable {ι : Type} [Fintype ι] {r : ℕ}
local notation "V" => (Fin r → ℝ)

private lemma scalar {s u g a b t : ℝ} (ht : 1 < t) (hg : g ≠ 0)
    (hp : g^2*t ≤ g*a*b) (hn : 0 < s^2+u^2) :
    2*(1+t)*g*s*u < (s*a+u*b)^2 := by
  have ht' : 0 < g^2*t := mul_pos (sq_pos_of_ne_zero hg) (by linarith)
  have ha : a ≠ 0 := by intro h; rw [h,mul_zero,zero_mul] at hp; linarith
  have hb : b ≠ 0 := by intro h; rw [h,mul_zero] at hp; linarith
  by_cases hc : g*s*u < 0
  · have h := mul_neg_of_pos_of_neg (show 0 < 2*(1+t) by linarith) hc
    linarith only [h,sq_nonneg (s*a+u*b)]
  rcases lt_or_eq_of_le (le_of_not_gt hc) with hx|hx
  · have hh : 0 < 2*g*(a*b)-(1+t)*g^2 := by
      linarith only [hp,mul_pos (sq_pos_of_ne_zero hg) (sub_pos.mpr ht)]
    have hm := mul_pos hx hh
    have hq : 0 < (2*a*b-(1+t)*g)*s*u := by
      apply pos_of_mul_pos_left _ (sq_nonneg g)
      linarith only [hm]
    linarith only [hq,sq_nonneg (s*a-u*b)]
  · have hj : s = 0 ∨ u = 0 := by simpa [hg] using hx.symm
    rcases hj with h|h
    · subst s
      have hu : u ≠ 0 := by intro h; simp [h] at hn
      simpa using sq_pos_of_ne_zero (mul_ne_zero hu hb)
    · subst u
      have hs : s ≠ 0 := by intro h; simp [h] at hn
      simpa using sq_pos_of_ne_zero (mul_ne_zero hs ha)

lemma square (x l y : V) :
    (l ⬝ᵥ y)^2 ≤ (1 + y ⬝ᵥ y) *
      (x ⬝ᵥ x + (y ⬝ᵥ x)^2 - 2 * (l ⬝ᵥ x) + l ⬝ᵥ l) := by
  let t := 1+y ⬝ᵥ y
  let d := (l ⬝ᵥ y)/t
  have ht : 0 < t := by unfold t; linarith [self_nn y]
  have he : d*t=l ⬝ᵥ y := div_mul_cancel₀ _ ht.ne'
  have h := add_nonneg (self_nn (x-l+d • y)) (sq_nonneg (y ⬝ᵥ x-d))
  simp only [add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,dotProduct_comm x y,dotProduct_comm x l,dotProduct_comm y l] at h
  change _ ≤ t * _
  have h' : d^2*t ≤ x ⬝ᵥ x + (y ⬝ᵥ x)^2 - 2 * (l ⬝ᵥ x) + l ⬝ᵥ l := by
    rw [← he] at h
    unfold t at *
    linarith only [h]
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right h' ht.le]

theorem two_rows (a b y : V) (ha : a ⬝ᵥ a=1) (hb : b ⬝ᵥ b=1)
    (hy : 1 < y ⬝ᵥ y) (hg : a ⬝ᵥ b ≠ 0)
    (hp : (a ⬝ᵥ b)^2 * (y ⬝ᵥ y) ≤ (a ⬝ᵥ b)*(a ⬝ᵥ y)*(b ⬝ᵥ y))
    (x : V) (hx : x ≠ 0) :
    (a ⬝ᵥ x)^2 + (b ⬝ᵥ x)^2 < x ⬝ᵥ x + (y ⬝ᵥ x)^2 := by
  let s := a ⬝ᵥ x
  let u := b ⬝ᵥ x
  by_contra! h
  have hn : 0 < s^2+u^2 := (add_pos_of_pos_of_nonneg (self_pos hx) (sq_nonneg _)).trans_le h
  have hs := scalar hy hg hp hn
  have hq := square x (s • a+u • b) y
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm b a,ha,hb] at hq
  unfold s u at *
  linarith only [hs,hq,mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + y ⬝ᵥ y by linarith)]

lemma kill {α β : Type} [Fintype α] [Fintype β] (A : Matrix α β ℝ)
    (h : Fintype.card α < Fintype.card β) : ∃ x, x ≠ 0 ∧ A *ᵥ x = 0 := by
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin)
      (by simpa [Module.finrank_pi] using h))
  exact ⟨x,hn,hx⟩


variable {B : Frame ι r}

def Spreads (B : Frame ι r) : Prop :=
  ∀ x, x ≠ 0 → x ⬝ᵥ x < (B *ᵥ x) ⬝ᵥ (B *ᵥ x)

lemma cancel (v : ι → ℝ) (x : V) :
    (Bᵀ *ᵥ v) ⬝ᵥ x = ∑ i, v i * (B i ⬝ᵥ x) := by
  rw [mulVec_transpose,← dotProduct_mulVec]
  rfl

private lemma two_sign (a b x : V) (ha : a ⬝ᵥ a=1) (hb : b ⬝ᵥ b=1)
    (hx : x ⬝ᵥ x < (a ⬝ᵥ x)^2 + (b ⬝ᵥ x)^2) :
    0 < (a ⬝ᵥ x)*(b ⬝ᵥ x)*(a ⬝ᵥ b) := by
  have h := self_nn (x - (a ⬝ᵥ x) • a - (b ⬝ᵥ x) • b)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm x a,dotProduct_comm x b,dotProduct_comm b a,ha,hb] at h
  linarith only [h,hx]

lemma obtuse (hc : Fintype.card ι = r+1) (hu : ∀ i, B i ⬝ᵥ B i =1)
    (hh : Spreads B) {z : ι → ℝ} (hz : Bᵀ *ᵥ z = 0) (i j : ι) (hij : i ≠ j)
    (hi : z i ≠ 0) : z i*z j*(B i ⬝ᵥ B j) < 0 := by
  classical
  let S := (univ.erase i).erase j
  have hj : j ∈ (univ.erase i) := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hs : Fintype.card ↥S < Fintype.card (Fin r) := by
    unfold S
    rw [Fintype.card_coe,card_erase_of_mem hj,card_erase_of_mem (mem_univ _),
      card_univ,hc,Fintype.card_fin]
    have ht := card_pos.mpr ⟨j,hj⟩
    rw [card_erase_of_mem (mem_univ _),card_univ,hc] at ht
    omega
  obtain ⟨x,hx,h0⟩ := kill (B.submatrix (fun k : ↥S => k.val) id) hs
  have hr (v : ι → ℝ) :
      v ⬝ᵥ (B *ᵥ x) = v i*(B i ⬝ᵥ x) + v j*(B j ⬝ᵥ x) := by
    unfold dotProduct
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ hj]
    have hd (k : ι) (hk : k ∈ S) : (B *ᵥ x) k = 0 := congrFun h0 ⟨k,hk⟩
    rw [sum_eq_zero (fun k hk => mul_eq_zero_of_right _ (hd k hk)),zero_add,add_comm]
    rfl
  let a := B i ⬝ᵥ x
  let b := B j ⬝ᵥ x
  have ha := hh x hx
  rw [hr] at ha
  change x ⬝ᵥ x < a*a + b*b at ha
  have hp : 0 < a*b*(B i ⬝ᵥ B j) := two_sign _ _ x (hu i) (hu j)
    (by simpa only [a,b,sq] using ha)
  have he : z i*a+z j*b = 0 := by
    rw [mulVec_transpose] at hz
    simpa only [dotProduct_mulVec,hz,zero_dotProduct] using (hr z).symm
  apply neg_of_mul_neg_left _ (sq_nonneg b)
  have hf := mul_pos (sq_pos_of_ne_zero hi) hp
  linarith only [hf,congrArg (fun s => z i*b*(B i ⬝ᵥ B j)*s) he]

lemma projected {z : ι → ℝ} (hz : Bᵀ *ᵥ z = 0) (hn : ∀ i, z i ≠ 0)
    (ho : ∀ i j, i ≠ j → z i*z j*(B i ⬝ᵥ B j) < 0)
    (y : V) (hy : y ≠ 0) (hh : ∃ h, Bᵀ *ᵥ h = y) :
    ∃ i j, i ≠ j ∧ B i ⬝ᵥ B j ≠ 0 ∧
      (B i ⬝ᵥ B j)^2 * (y ⬝ᵥ y) ≤ (B i ⬝ᵥ B j)*(B i ⬝ᵥ y)*(B j ⬝ᵥ y) := by
  classical
  obtain ⟨h,eh⟩ := hh
  let f := fun i => h i / z i
  have hm : (univ : Finset ι).Nonempty := by
    by_contra hc
    have he : h=0 := funext fun i => (hc ⟨i,mem_univ i⟩).elim
    exact hy (eh.symm.trans (by rw [he,mulVec_zero]))
  obtain ⟨i,_,hi⟩ := exists_min_image univ f hm
  let d := h - f i • z
  have hd : Bᵀ *ᵥ d = y := by simp [d,mulVec_sub,mulVec_smul,hz,eh]
  have eq (j : ι) : d j = z j * (f j - f i) := by
    simp only [d,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,f]
    field_simp [hn i,hn j]
  have he : ∃ j, d j ≠ 0 := by
    by_contra! hh'
    exact hy (hd.symm.trans (by rw [show d=0 from funext hh',mulVec_zero]))
  obtain ⟨k,hk⟩ := he
  let g := fun j => B j ⬝ᵥ B i
  let F := fun j => (y ⬝ᵥ y)*g j - (y ⬝ᵥ B i)*(B j ⬝ᵥ y)
  have ha : ∑ j, z i*z j*F j*(f j - f i) = 0 := by
    calc
      _ = z i * ((y ⬝ᵥ y) * ((Bᵀ *ᵥ d) ⬝ᵥ B i) -
              (y ⬝ᵥ B i)* ((Bᵀ *ᵥ d) ⬝ᵥ y)) := by
        rw [cancel,cancel,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
        refine sum_congr rfl fun j _ => ?_
        unfold F g; rw [eq]; ring
      _ = 0 := by rw [hd]; ring
  by_contra! hf
  have neg (j : ι) (hij : i ≠ j) : z i*z j*F j < 0 := by
    have hg : z i*z j*g j < 0 := by unfold g; rw [dotProduct_comm]; exact ho i j hij
    have h0 := right_ne_zero_of_mul hg.ne
    have hg' : 0 < F j*g j := by
      specialize hf j i hij.symm h0
      unfold F g; rw [dotProduct_comm y (B i)]
      linarith only [hf]
    apply neg_of_mul_neg_left _ (sq_nonneg (g j))
    linarith only [mul_neg_of_neg_of_pos hg hg']
  refine ha.not_lt (sum_neg' ?_ ⟨k,mem_univ _,?_⟩)
  · intro j hj
    by_cases e : i=j
    · subst j; simp
    exact mul_nonpos_of_nonpos_of_nonneg (neg j e).le (sub_nonneg.mpr (hi j hj))
  · have ht : f i ≠ f k := by intro e; apply hk; rw [eq,e,sub_self,mul_zero]
    exact mul_neg_of_neg_of_pos (neg k (fun h => ht (congrArg f h)))
      (sub_pos.mpr (lt_of_le_of_ne (hi k (mem_univ k)) ht))

theorem exchange (hc : Fintype.card ι = r+1) (hu : ∀ i, B i ⬝ᵥ B i =1)
    (hh : Spreads B) (y : V) (hy : 1 < y ⬝ᵥ y) :
    ∃ i j, i ≠ j ∧ ∀ x : V, x ≠ 0 →
      (B i ⬝ᵥ x)^2 + (B j ⬝ᵥ x)^2 < x ⬝ᵥ x + (y ⬝ᵥ x)^2 := by
  obtain ⟨z,hz,he⟩ := kill Bᵀ (by simp [hc])
  obtain ⟨k,hk⟩ : ∃ k, z k ≠ 0 := by
    by_contra! h; exact hz (funext h)
  have hn (i : ι) : z i ≠ 0 := by
    by_cases hki : k=i
    · rwa [← hki]
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (obtuse hc hu hh he k i hki hk).ne)
  have hd : (Bᵀ * B).det ≠ 0 := by
    intro h
    obtain ⟨x,hx,ht⟩ := exists_mulVec_eq_zero_iff.mpr h
    have hl := hh x hx
    rw [← gram_eval,ht,dotProduct_zero] at hl
    exact hl.not_ge (self_nn x)
  have hr : ∃ h, Bᵀ *ᵥ h = y := by
    refine ⟨B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ y),?_⟩
    rw [mulVec_mulVec,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  have hny : y ≠ 0 := by intro h; norm_num [h] at hy
  obtain ⟨i,j,hij,hg,hp⟩ := projected he hn
    (fun i j h => obtuse hc hu hh he i j h (hn i)) y hny hr
  exact ⟨i,j,hij,two_rows _ _ _ (hu i) (hu j) hy hg hp⟩

end RA18.Complete
