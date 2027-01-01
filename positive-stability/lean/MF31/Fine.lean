module

public import MF31.Signs

@[expose] public section
namespace MF31.Cube
noncomputable section
open Function
open CharTwo
variable {m : ℕ}

def width (x : Seg) : ℝ := x.2 - x.1
def whole : Cell m := fun _ => (-1,1)

theorem whole_good : Good (whole (m:=m)) := by
  simp [Good,Inside,Fits,Orderly,whole]

theorem mesh_zero {r : ℝ} (hr : 0 ≤ r) (f : Co m) (n : ℕ)
    (h : ∀ c, Inside c → (∀ i, width (c i) ≤ r * (1/3)^n) → f c = 0)
    (c : Cell m) (hc : Inside c) (hw : ∀ i, width (c i) ≤ r) : mesh n f c = 0 := by
  induction n generalizing r c with
  | zero => exact h _ hc (by simpa using hw)
  | succ n ih =>
    have step (l : List (Axis m)) (u : Cell m) (hu : Inside u)
        (w : ∀ i, width (u i) ≤ if i ∈ l then r else r/3) :
        refineAll l (mesh n f) u = 0 := by
      induction l generalizing u with
      | nil =>
        exact ih (r:=r/3) (by positivity) (by
          rw [show r/3 * (1/3)^n = r * (1/3)^(n+1) by ring]; exact h)
          u hu (by simpa using w)
      | cons i l hl =>
        have e (b : Seg → Seg) (hb : Third b) : refineAll l (mesh n f) (tr i b u) = 0 := by
          apply hl _ (hu.cut (.inr hb) i)
          intro j
          by_cases hj : j = i
          · subst j
            have wi : width (u i) ≤ r := by simpa using w i
            rw [tr_self]
            have e : width (b (u i)) = width (u i)/3 := by
              rcases hb with rfl|rfl|rfl <;> simp only [width,left,inner,right] <;> ring
            rw [e]
            split <;> linarith
          · rw [tr_other hj]; simpa [hj] using w j
        change R i (refineAll l (mesh n f)) u = 0
        rw [R,e left (.inl rfl), e inner (.inr (.inl rfl)), e right (.inr (.inr rfl)),add_zero,add_zero]
    exact step _ c hc (by simpa using hw)

theorem fine_zero {F : Point m → Point m} (h : Witness F) :
    ∃ n, D (mesh n (co F (m+1))) whole = 0 := by
  have cp : IsCompact (box (m:=m)) := isCompact_Icc
  obtain ⟨q,hq,hmin⟩ := cp.exists_isMinOn ⟨_,ctr_mem whole_good.1⟩ h.cont.norm
  have pos := norm_pos_iff.mpr (h.nz _ hq)
  obtain ⟨δ,hd,hd'⟩ := Metric.uniformContinuousOn_iff.mp
    (cp.uniformContinuousOn_of_continuous h.cont) _ pos
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ/2 by positivity) (show (1:ℝ)/3 < 1 by norm_num)
  refine ⟨n,?_⟩
  rw [D_mesh]
  apply mesh_zero (r:=2) (by norm_num) _ _ _ _ whole_good.1 (by simp [whole,width]; norm_num)
  intro c hc w
  have hctr := ctr_mem hc
  have big : ¬ ∀ i, ‖F (ctr c) i‖ < ‖F q‖ := by
    rw [← pi_norm_lt_iff pos]
    exact not_lt.mpr (hmin hctr)
  push Not at big
  obtain ⟨i,hi⟩ := big
  have hi' : idx m i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  apply flat hc i.val _ (by omega) (sign i (F (ctr c)))
  intro p hp
  have pm : p ∈ box :=
    ⟨fun j => (hc j).1.trans (hp j).1,fun j => (hp j).2.trans (hc j).2.2⟩
  have close : dist p (ctr c) < δ := by
    rw [dist_pi_lt_iff hd]
    intro j
    have hw := w j
    unfold width at hw
    rw [Real.dist_eq,abs_lt]
    have hj := ctr_in hc j
    constructor <;> linarith [(hp j).1,(hp j).2]
  have near := (dist_pi_lt_iff pos).mp (hd' p pm _ hctr close) i
  rw [Real.dist_eq,abs_lt] at near
  rw [Real.norm_eq_abs,le_abs] at hi
  rw [hi']
  unfold sign
  split_ifs <;> grind

end
end MF31.Cube
