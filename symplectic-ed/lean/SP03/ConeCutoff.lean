module
public import SP03.CaseFlowJet
public import SP03.DiagLossEscape

/-! Recover the number of negative matrix orders from a cutoff profile.
The zero matrix has infinite order, so its contribution at cutoff t is t. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open DiagPhase DiagonalLoss Gauge.Plane.Pole HahnSeries

def cost (t : ℚ) (W : HF) : ℚ := by
  classical
  exact if h : W ≠ 0 then min t (leading h).choose else t

theorem cost_first {q t : ℚ} {W : HF} (v : low q W) (n : part q W ≠ 0) :
    cost t W = min t q := by
  have h : W ≠ 0 := fun e => n (by rw [e,part_zero])
  obtain ⟨l,m⟩ := (leading h).choose_spec
  have e : (leading h).choose = q :=
    le_antisymm (le_of_not_gt fun a => n (low_iff.mp l _ a))
      (le_of_not_gt fun a => m (low_iff.mp v _ a))
  rw [cost,dite_eq_left h,e]

theorem cost_zero {t : ℚ} (ht : t < 0) {W : HF} (h : low 0 W) :
    cost t W = t := by
  rw [cost]
  split
  next e =>
    apply min_eq_left
    exact ht.le.trans (le_of_not_gt fun p => (leading e).choose_spec.2 (low_iff.mp h _ p))
  rfl

private theorem border {ι : Type} (X : ι → HF) (s : Finset ι) :
    ∃ a : ℚ, a < 0 ∧ ∀ i ∈ s, ¬low 0 (X i) →
       ∃ q ≤ a, low q (X i) ∧ part q (X i) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨-1,by norm_num,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a,b,h⟩ := ih
    by_cases k : low 0 (X i)
    · refine ⟨a,b,?_⟩
      intro j g z
      rcases Finset.mem_insert.mp g with rfl|g
      · exact (z k).elim
      exact h j g z
    obtain ⟨q,v,n⟩ := leading (show X i ≠ 0 from fun e => k (by rw [e]; exact zero_low _))
    refine ⟨max a q,max_lt b (lt_of_not_ge fun r => k (v.mono r)),?_⟩
    intro j g z
    rcases Finset.mem_insert.mp g with rfl|g
    · exact ⟨q,le_max_right _ _,v,n⟩
    obtain ⟨p,c,d⟩ := h j g z
    exact ⟨p,c.trans (le_max_left _ _),d⟩

private def jump (t : ℚ) (W : HF) := t/2 - t - (cost (t/2) W - cost t W)

private theorem jump_sum {U : HF} (e : Fin (edDegree 4) ≃ DiagonalLoss.Solutions U) :
    ∃ a : ℚ, a < 0 ∧ ∀ t : ℚ, a ≤ t → t < 0 →
      (∑ i, jump t (e i).val) = (Nat.card (Esc U) : ℚ) * (t/2 - t) := by
  classical
  let := Fintype.ofEquiv _ e
  let d : Bdd U ⊕ Esc U ≃ DiagonalLoss.Solutions U := Equiv.sumCompl fun Z : DiagonalLoss.Solutions U => low 0 Z.val
  obtain ⟨a,b,h⟩ := border (fun i : DiagonalLoss.Solutions U => i.val) Finset.univ
  refine ⟨a,b,?_⟩
  intro t c ht
  have z (i : Bdd U) : jump t i.val.val = 0 := by
    rw [jump,cost_zero ht i.property,cost_zero (show t/2 < 0 by linarith) i.property,sub_self]
  have y (i : Esc U) : jump t i.val.val = t/2 - t := by
    obtain ⟨q,g,l,n⟩ := h i.val (Finset.mem_univ _) i.property
    rw [jump,cost_first l n,cost_first l n,min_eq_right (show q ≤ t/2 by linarith),
      min_eq_right (g.trans c),sub_self,sub_zero]
  rw [← Equiv.sum_comp (d.trans e.symm) (fun i => jump t (e i).val), Fintype.sum_sum_type]
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  change (∑ i : Bdd U, jump t i.val.val) + (∑ i : Esc U, jump t i.val.val) = _
  simp [z,y,Nat.card_eq_fintype_card,mul_sub]

theorem compare_counts {U Y : HF} (e : Fin (edDegree 4) ≃ DiagonalLoss.Solutions U)
    (f : Fin (edDegree 4) ≃ DiagonalLoss.Solutions Y)
    (w : ∀ t : ℚ, t < 0 → (∑ i, cost t (e i).val) = ∑ i, cost t (f i).val) :
    Nat.card (Esc U) = Nat.card (Esc Y) := by
  obtain ⟨a,b,h⟩ := jump_sum e
  obtain ⟨c,d,k⟩ := jump_sum f
  let t := max a c
  have ht : t < 0 := max_lt b d
  have s : (∑ i, jump t (e i).val) = ∑ i, jump t (f i).val := by
    simp only [jump,Finset.sum_sub_distrib,w t ht,w (t/2) (by linarith)]
  rw [h t (le_max_left _ _) ht,k t (le_max_right _ _) ht] at s
  have j := mul_right_cancel₀ (show t/2 - t ≠ 0 by linarith) s
  exact_mod_cast j

#print axioms cost_first
#print axioms cost_zero
#print axioms compare_counts

end SP03.Series.PoleVariation
end
