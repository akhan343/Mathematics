module
public import RA18.SpinWaveCells
public import RA18.SpinWaveMain
@[expose] public section
/-! A strict universal estimate using the six certified intervals. -/
noncomputable section
namespace RA18
open Fourth Finset

theorem Contact.strict_wave : ceilingSq 3 < 200/183 := by
  apply Contact.strict_wave_of
  exact ⟨Spin.Wave.band0_cover,Spin.Wave.band1_cover,Spin.Wave.band2_cover,
    Spin.Wave.band3_cover,Spin.Wave.band4_cover,Spin.Wave.band5_cover⟩

theorem wave_three : Higher.Both 3 (183/200) := by
  have hc : ceilingSq 3 * (183/200) ≤ 1 := by
    linarith only [Contact.strict_wave]
  have hh : Higher.Mass 3 (183/200) := mass_of_le (by decide : 0 < 3) (by norm_num) hc
  have hc2 : Higher.CoMass 2 1 := by
    intro ι _ r A hn w hw hs
    exact small A univ (by rw [card_univ,hn]) w (fun i _ => hw i) hs
  exact ⟨hh,Higher.dual_step hc2 (by norm_num) le_rfl hh⟩

theorem t_wave {n : ℕ} (hn : 3 < n) :
    t 3 n = t (n-3) n ∧ (t 3 n)^2 < (200/183) * n := by
  refine ⟨t_complement (by decide) hn,?_⟩
  have h := (normalized_le (by decide) hn).trans_lt Contact.strict_wave
  exact (div_lt_iff₀ (by exact_mod_cast (by omega : 0 < n) : 0 < (n:ℝ))).mp h

#print axioms Contact.strict_wave
#print axioms wave_three
#print axioms t_wave
end RA18

