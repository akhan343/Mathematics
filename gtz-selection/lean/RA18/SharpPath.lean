module
public import RA18.CoherenceCore
@[expose] public section
/-! A forbidden pattern on four unit vectors. -/
open Matrix Finset
noncomputable section
namespace RA18.Coherence.Sharp

def quartic (a b g d e f : ℝ) : ℝ :=
  20736-144*(a^2+b^2+g^2+d^2+e^2+f^2)+24*(a*b*d+a*g*e+b*g*f+d*e*f)+
  (a*f)^2+(b*e)^2+(g*d)^2-2*(a*f*b*e+a*f*g*d+b*e*g*d)

set_option maxHeartbeats 1000000 in
lemma det_quartic (a b g d e f : ℝ) :
    (!![12,a,b,g; a,12,d,e; b,d,12,f; g,e,f,12] : Matrix (Fin 4) (Fin 4) ℝ).det =
      quartic a b g d e f := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, det_fin_three,
    submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,Fin.zero_succAbove,
    Fin.succ_succAbove_zero,Fin.succ_succAbove_one]
  norm_num [Fin.succAbove,Fin.succ,Fin.castSucc]
  unfold quartic
  ring

lemma gram_quartic {u : Fin 4 → Fin 3 → ℝ} (h : ∀ i, u i ⬝ᵥ u i = 1) :
    quartic (12*(u 0 ⬝ᵥ u 1)) (12*(u 0 ⬝ᵥ u 2)) (12*(u 0 ⬝ᵥ u 3))
      (12*(u 1 ⬝ᵥ u 2)) (12*(u 1 ⬝ᵥ u 3)) (12*(u 2 ⬝ᵥ u 3)) = 0 := by
  let A := Matrix.of u
  have he : (A * Aᵀ).det = 0 := by
    by_contra hn
    have hh := (Matrix.rank_mul_le_left A Aᵀ).trans (Matrix.rank_le_card_width A)
    rw [Matrix.rank_of_det_ne_zero hn] at hh
    norm_num at hh
  have hu : ((12:ℝ) • (A*Aᵀ)).det = 0 := by simp [he]
  rw [← det_quartic]
  refine Eq.trans (congrArg Matrix.det ?_) hu
  ext i j
  have eval (i j) : ((12:ℝ) • (A*Aᵀ)) i j = 12*(u i ⬝ᵥ u j) := rfl
  rw [eval]
  fin_cases i <;> fin_cases j <;> simp [h] <;> rw [dotProduct_comm]

private lemma choose {x l h p : ℝ} {Q : ℝ → ℝ} (hx : l ≤ x) (hx' : x ≤ h)
    (hp : p^2 ≤ 144)
    (eqn : (h-l)*Q x = (h-x)*Q l + (x-l)*Q h + (144-p^2)*(h-l)*(x-l)*(h-x)) :
    ∃ y, (y = l ∨ y = h) ∧ Q y ≤ Q x := by
  rcases (hx.trans hx').eq_or_lt with hh|hh
  · exact ⟨x,Or.inl (by linarith only [hx,hx',hh]),le_rfl⟩
  have h1 := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hh.le)
  have h2 := mul_nonneg (mul_nonneg h1 (sub_nonneg.mpr hx)) (sub_nonneg.mpr hx')
  rcases le_total (Q l) (Q h) with le|le
  · refine ⟨l,Or.inl rfl,le_of_mul_le_mul_left ?_ (sub_pos.mpr hh)⟩
    linarith only [eqn,h2,mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hx)]
  refine ⟨h,Or.inr rfl,le_of_mul_le_mul_left ?_ (sub_pos.mpr hh)⟩
  linarith only [eqn,h2,mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hx')]


set_option maxHeartbeats 3000000 in
private lemma all_corners {a b g d e f : ℝ}
    (ha : a = 0 ∨ a = 4)
    (hb : b = -7 ∨ b = -4)
    (hg : g = -7 ∨ g = -4)
    (hd : d = 0 ∨ d = 4)
    (he : e = -7 ∨ e = -4)
    (hf : f = 0 ∨ f = 4) :
    833 ≤ quartic a b g d e f := by
  rcases ha with rfl|rfl <;>
    rcases hb with rfl|rfl <;>
    rcases hg with rfl|rfl <;>
    rcases hd with rfl|rfl <;>
    rcases he with rfl|rfl <;>
    rcases hf with rfl|rfl <;> norm_num [quartic]

set_option maxHeartbeats 1500000 in
lemma quartic_pos {a b g d e f : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 4)
    (hb : -7 ≤ b ∧ b ≤ -4)
    (hg : -7 ≤ g ∧ g ≤ -4)
    (hd : 0 ≤ d ∧ d ≤ 4)
    (he : -7 ≤ e ∧ e ≤ -4)
    (hf : 0 ≤ f ∧ f ≤ 4) :
    833 ≤ quartic a b g d e f := by
  have hfsq : f^2 ≤ 144 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hf.1) (sub_nonneg.mpr hf.2)]
  obtain ⟨a₁,ha₁,lea⟩ := choose (Q := fun z => quartic z b g d e f)
    ha.1 ha.2 hfsq (by unfold quartic; ring)
  have hesq : e^2 ≤ 144 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr he.1) (sub_nonneg.mpr he.2)]
  obtain ⟨b₁,hb₁,leb⟩ := choose (Q := fun z => quartic a₁ z g d e f)
    hb.1 hb.2 hesq (by unfold quartic; ring)
  have hdsq : d^2 ≤ 144 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr hd.2)]
  obtain ⟨g₁,hg₁,leg⟩ := choose (Q := fun z => quartic a₁ b₁ z d e f)
    hg.1 hg.2 hdsq (by unfold quartic; ring)
  have hg₁sq : g₁^2 ≤ 144 := by
    rcases hg₁ with rfl|rfl <;> norm_num
  obtain ⟨d₁,hd₁,led⟩ := choose (Q := fun z => quartic a₁ b₁ g₁ z e f)
    hd.1 hd.2 hg₁sq (by unfold quartic; ring)
  have hb₁sq : b₁^2 ≤ 144 := by
    rcases hb₁ with rfl|rfl <;> norm_num
  obtain ⟨e₁,he₁,lee⟩ := choose (Q := fun z => quartic a₁ b₁ g₁ d₁ z f)
    he.1 he.2 hb₁sq (by unfold quartic; ring)
  have ha₁sq : a₁^2 ≤ 144 := by
    rcases ha₁ with rfl|rfl <;> norm_num
  obtain ⟨f₁,hf₁,lef⟩ := choose (Q := fun z => quartic a₁ b₁ g₁ d₁ e₁ z)
    hf.1 hf.2 ha₁sq (by unfold quartic; ring)
  exact (all_corners ha₁ hb₁ hg₁ hd₁ he₁ hf₁).trans
    (lef.trans (lee.trans (led.trans (leg.trans (leb.trans lea)))))

end RA18.Coherence.Sharp

