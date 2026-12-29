module
public import FR11.HopfIndependent

/-!
# Right-dependent input pairs

All nonzero row values on the first input lie in a union of two real
planes determined by any one nonzero value. The scalar rows can be
ignored entirely on this stratum.
-/

@[expose] public section
noncomputable section
namespace FR11.Hopf.Generic
open Four

variable {n k : ℕ} {z w q : V} {X Y : Vec n} {j : Fin n}

private theorem pay_intertwine {a b : ℝ} (hb : b ≠ 0)
    (h : b • (w*I) = a • (I*w)) : Cost 2 (fun K => Known K w) := by
  have hr := congrArg QuaternionAlgebra.re h
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  simp [I] at hr hi hj hk
  by_cases he : b = a
  · subst a
    have h₁ : w.imJ = 0 := (mul_eq_zero.mp (show b*w.imJ = 0 from by linarith)).resolve_left hb
    have h₂ : w.imK = 0 := (mul_eq_zero.mp (show b*w.imK = 0 from by linarith)).resolve_left hb
    apply ((Cost.one w.re).merge (Cost.one w.imI)).map
    rintro K ⟨hK,hK'⟩
    exact ⟨hK,hK',by rw [h₁]; exact K.zero_mem,by rw [h₂]; exact K.zero_mem⟩
  have h₁ := hi.resolve_left he
  have h₂ := hr.resolve_left he
  apply ((Cost.one w.imJ).merge (Cost.one w.imK)).map
  intro K hK
  exact ⟨by rw [h₁]; exact K.zero_mem,by rw [h₂]; exact K.zero_mem,hK⟩

theorem pay_ratio (hq : q ≠ 0) (hz : z ≠ 0) (h : cross I z (z*q) = 0)
    (h' : cross I w (w*q) = 0) : Cost 2 (fun K => Known K z → Known K w) := by
  by_cases hw : w = 0
  · subst w
    exact Cost.free (fun K _ => Known.zero K)
  obtain ⟨b,hb⟩ := (i_axis.cross_iff hz).mp h
  obtain ⟨a,ha⟩ := (i_axis.cross_iff hw).mp h'
  have hb' : b ≠ 0 := by intro he; exact mul_ne_zero hz hq (by simpa [he] using hb)
  let v := w*z⁻¹
  have he : v*z = w := inv_mul_cancel_right₀ hz w
  have hp : b • (v*I) = a • (I*v) := by
    apply mul_right_cancel₀ hz
    rw [smul_mul_assoc,smul_mul_assoc,mul_assoc,mul_assoc I,← mul_smul_comm,← hb,← mul_assoc,he,ha]
  exact (pay_intertwine hb' hp).map (fun K hv hK => he ▸ hv.mul hK)

theorem pay_dependent_values (A : Fin k → Vec n) (X : Vec n) (hq : q ≠ 0)
    (hb : ∀ i, cross I (eval (A i) X) (eval (A i) X*q) = 0) :
    Cost (4+(k-1)*2) (fun K => ∀ i, Known K (eval (A i) X)) := by
  by_cases h : ∃ i, eval (A i) X ≠ 0
  · obtain ⟨i,hi⟩ := h
    have hp := Cost.omit i (P := fun j K => Known K (eval (A i) X) → Known K (eval (A j) X))
      (fun j => pay_ratio hq hi (hb i) (hb j))
    apply ((pay (eval (A i) X)).merge hp).map
    rintro K ⟨hz,hK⟩ j
    by_cases he : j = i
    · rwa [he]
    exact hK j he hz
  push Not at h
  exact Cost.free (fun K i => by rw [h]; exact Known.zero K)

theorem pay_dependent (A : Fin k → Vec n) (hx : X j = 1) (hy : Y ≠ 0)
    (hl : ∀ i, residual X Y j i = 0)
    (hb : ∀ i, cross I (eval (A i) X) (eval (A i) Y) = 0) :
    Cost ((n-1)*4 + (4+(k-1)*2) + k*((n-1)*4)) (fun K => ∀ i, All K (A i)) := by
  let q := Y j
  have he : Y = right X q := by funext i; exact sub_eq_zero.mp (hl i)
  have hq : q ≠ 0 := by
    intro he'
    apply hy
    rw [he,he']
    funext i
    exact mul_zero _
  have hv := pay_dependent_values A X hq (fun i => by
    rw [← eval_right,← he]
    exact hb i)
  have ha := Cost.allFin (P := fun i K => ∀ l, l ≠ j → Known K (A i l))
    (fun i => pay_omit (A i) j)
  apply (((pay_fixed hx).merge hv).merge ha).map
  rintro K ⟨⟨hX,hv'⟩,ha'⟩ i
  exact recover_single hx hX (hv' i) (ha' i)

end FR11.Hopf.Generic
