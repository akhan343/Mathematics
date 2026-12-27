module
public import RA18.Obstruction3
public import RA18.Anchor
public import RA18.Signs
@[expose] public section

/-! Exclusion of an obstruction of mass 39/50 on six coordinates. -/
open Matrix Finset
noncomputable section
namespace RA18.Three

theorem exclude {P : Matrix Ix Ix ℝ} {w x : Ix → ℝ} (h : Data P w x) : False := by
  let d := fun i j => (price P x i j - 0.15)/0.85
  have hsym (i j) : d i j = d j i := by unfold d; rw [price_sym h i j]
  have hd : 4 ≤ ∑ i, ∑ j ∈ univ.filter (i < ·), d i j := by
    refine Signs.four (fun i j => P i j) d h.sym hsym ?_
      (fun _ _ hne => (h.signed hne).1) (fun _ _ hne => (h.signed hne).2) ?_
    · intro i j hne
      exact div_nonneg (sub_nonneg.mpr (h.low hne)) (by norm_num)
    intro i j k hij hjk hki hp
    unfold d
    rw [← add_div,← add_div,le_div_iff₀ (by norm_num : (0:ℝ) < 0.85)]
    linarith only [h.triangle hij hjk hki hp]
  have hl : 8 ≤ ∑ i, ∑ j ∈ univ.erase i, d i j := by
    rw [sum_off d hsym]
    linarith only [hd]
  have card (i : Ix) : (univ.erase i).card = 5 := by simp [Ix]
  simp only [d,← sum_div,sum_sub_distrib,sum_const,card,card_univ,nsmul_eq_mul,
    show Fintype.card Ix = 6 from rfl] at hl
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.85)] at hl
  have hh := h.prices
  norm_num at hl hh
  linarith only [hl,hh]

theorem six_selection (U : Frame Ix 3) (ho : ortho U) (w : Ix → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 0.78) :
    ∃ e : Fin 3 ↪ Ix, ((rows U e * (rows U e)ᵀ) - diagonal (w ∘ e)).PosSemidef := by
  by_contra! hf
  let P := U * Uᵀ
  let x := fun i => P i i - w i
  have htr : P.trace = 3 := by
    unfold P
    rw [trace_mul_comm,show Uᵀ * U = 1 from ho]
    simp
  have hx : ∑ i, x i = 2.22 := by
    change (∑ i, (P i i - w i)) = _
    rw [sum_sub_distrib,hs]
    change P.trace - _ = _
    rw [htr]; norm_num
  have hy (j k) : P j k = P k j := by simp [P,Matrix.mul_apply,mul_comm]
  have h2 : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc,Matrix.mul_assoc U Uᵀ U,show Uᵀ * U = 1 from ho,
      Matrix.mul_one]
  apply exclude (P := P) (w := w) (x := x)
  refine ⟨⟨hs,hx,hw,?_⟩,hy,?_,fun i => by simp [x],?_⟩
  · intro i
    have hi := hw i
    have h := Anchor.pivot U ho w hw (by linarith) hf i
    rw [hs,show (1:ℝ)-0.78 = 0.22 by norm_num] at h
    exact (lt_div_iff₀ (by positivity)).mp ((sub_lt_iff_lt_add').mpr h)
  · intro i j
    calc
      _ = (P*P) i j := by
        rw [Matrix.mul_apply]
        exact sum_congr rfl fun k _ => by rw [hy j k]
      _ = _ := by rw [h2]
  intro e
  unfold P
  rw [submatrix_mul U Uᵀ e id e Function.bijective_id]
  exact hf e

#print axioms six_selection
end RA18.Three
