module
public import MF31.CountDelete
public import MF31.AngleGap
public import MF31.ThroughSix

/-! Joint restrictions on the first order left by the parity and angular arguments. -/
@[expose] public section
namespace MF31
open Matrix Polynomial Real Cube
noncomputable section

theorem obstruction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsP2 A) (hu : ¬ Stable A) :
    ∃ k : ℕ, 0 < k ∧ 6*k < n ∧ badCount A = 4*k := by
  have hn : 6 < n := lt_of_not_ge fun hn => hu (stability_through_six _ hn A h)
  obtain ⟨k,hk⟩ := four_dvd_badCount A h
  obtain ⟨v,hv⟩ := Angular.matrix_split A
  have hp := Angular.matrix_count A (by omega) h v hv
  rw [Fintype.card_fin,← badCount_eq A v hv] at hp
  have hn' : badCount A ≠ 0 := fun e => hu (stable_of_badCount_zero A e)
  exact ⟨k,by omega,by omega,hk⟩

theorem seven_constraints (A : Matrix (Fin 7) (Fin 7) ℝ)
    (h : IsP2 A) (hu : ¬ Stable A) :
    badCount A = 4 ∧ (∀ i : Fin 7, let B := A.submatrix i.succAbove i.succAbove
      badCount B = 4 ∧ ¬ Stable B ∧ ¬ IsP (B*B)) ∧
    ∀ v : Fin 7 → ℂ, (∀ z : ℂ, aeval z (-A).charpoly = ∏ i, (z - v i)) →
      let s := ∑ i : Fin 7 with 0 ≤ (v i).re, |(-v i).arg|
      18*π/7 < s ∧ s < 20*π/7 ∧
        ∀ i, (v i).re < 0 → |(-v i).arg| < s/2 - 8*π/7 ∧ |(-v i).arg| < 2*π/7 := by
  obtain ⟨k,hk,hk',he⟩ := obstruction A h hu
  have hc : badCount A = 4 := by omega
  refine ⟨hc,fun i => ⟨(count_delete A h i).symm.trans hc,
    fun hb => hu ((stable_iff_delete A h i).mpr hb),
    fun hd => hu (stability_seven_of_delete A h i hd)⟩,?_⟩
  intro v hv
  exact Angular.seven A v ⟨Spectral.coeff_pos h.1,Spectral.coeff_pos h.2⟩ hv
    ((badCount_eq A v hv).symm.trans hc)

end
end MF31

#print axioms MF31.seven_constraints
