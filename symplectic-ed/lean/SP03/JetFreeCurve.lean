module
public import SP03.JetFreeEscape

/-! Arbitrary positive rational exponents and higher Hahn coefficients. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix
set_option maxHeartbeats 3500000

open DiagPhase DiagPhase.FlowPole DiagonalLoss Gauge.Plane.Pole
variable {m : ℕ} {p : ℚ} {d : Idx 4 → ℂ} {U : Mat m F}

theorem first_gap (j : low p U) : ∃ a : ℚ, 0 < a ∧ low (p+a) (U-mono p (part p U)) := by
  by_cases k : U-mono p (part p U)=0
  · rw [k]
    exact ⟨1,one_pos,low_zero _⟩
  obtain ⟨q,b,e⟩ := Series.leading k
  have n : p < q := by
    rcases lt_trichotomy q p with v|v|v
    · exact False.elim (e (low_iff.mp (j.sub (mono_low p _)) _ v))
    · subst q
      simp at e
    exact v
  exact ⟨q-p,sub_pos.mpr n,by rwa [add_sub_cancel]⟩

open Reindex in
theorem reindex_escape (hp : 0 < p) (d : Idx m → ℂ) (V : ComplexMat m) :
    Nat.card (Esc (BoundaryRoute.input d (mono p V))) =
    Nat.card (Esc (BoundaryRoute.input d (mono 1 V))) := by
  have left (x : F) : divide (inv_pos.mpr hp) (divide hp x)=x := by
    ext q
    have e := divide_coeff (inv_pos.mpr hp) (divide hp x) (q/p)
    rw [div_inv_eq_mul,div_mul_cancel₀ _ hp.ne',divide_coeff] at e
    exact e
  have right (x : F) : divide hp (divide (inv_pos.mpr hp) x)=x := by
    ext q
    have e := divide_coeff hp (divide (inv_pos.mpr hp) x) (q/p⁻¹)
    rw [divide_coeff (inv_pos.mpr hp) x q,div_inv_eq_mul,mul_div_cancel_right₀ _ hp.ne'] at e
    exact e
  let g : F ≃+* F := RingEquiv.ofBijective (divide hp)
    ⟨Function.LeftInverse.injective left,Function.RightInverse.surjective right⟩
  have mn (V : ComplexMat m) (q : ℚ) : g.mapMatrix (mono q V) = mono (q/p) V := by
    ext i j r
    change (divide hp (HahnSeries.single q (V i j))).coeff r =
      (HahnSeries.single (q/p) (V i j)).coeff r
    rw [← mul_div_cancel_right₀ r hp.ne',divide_coeff]
    by_cases e : r*p=q
    · rw [e,HahnSeries.coeff_single_same,HahnSeries.coeff_single_same]
    rw [HahnSeries.coeff_single_of_ne e,HahnSeries.coeff_single_of_ne (mt (div_left_inj₀ hp.ne').mp e)]
  have t : g.mapMatrix (BoundaryRoute.input d (mono p V)) =
      BoundaryRoute.input d (mono 1 V) := by
    change g.mapMatrix (mono 0 (diagonal d) + mono p V) = _
    rw [map_add,mn,mn,zero_div,div_self hp.ne']
    rfl
  suffices l : ∀ X : Mat m F, low 0 X ↔ low 0 (g.mapMatrix X) by
    obtain ⟨b⟩ := esc_equiv _ t l
    exact Nat.card_congr b
  intro X
  constructor
  · intro x i j q b
    change (divide hp (X i j)).coeff q=0
    rw [← mul_div_cancel_right₀ q hp.ne',divide_coeff]
    exact x _ _ _ (mul_neg_of_neg_of_pos b hp)
  intro x i j q b
  rw [← divide_coeff hp]
  exact x _ _ _ (div_neg_of_neg_of_pos b hp)

theorem first_escape {Y : Mat 4 F} {V : ComplexMat 4} (hp : 0 < p) (j : low p Y)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y))))
    (k : AlgebraicIndependent ℚ (Sum.elim d (flat V))) :
    Nat.card (Esc (BoundaryRoute.input d Y)) = Nat.card (Esc (ray d V)) := by
  obtain ⟨a,v,l⟩ := first_gap j
  have w := equal_escape (Y:=mono p (part p Y)) h v l (by rw [sub_self]; exact low_zero _)
  exact w.trans ((reindex_escape hp d (part p Y)).trans (ray_escape h k))

#print axioms first_escape

end SP03.Series.Jet
end
