module
public import RA18.FlagVarGap
@[expose] public section

/-! Every real Gram system of rank at least twenty misses at least
one of the target incidence profiles by a fixed absolute amount. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar

private theorem sq_box (a : ℝ) (h : |a-1| ≤ 1/20000) :
    1-3/20000 ≤ a^2 ∧ a^2 ≤ 1+3/20000 := by
  rw [abs_le] at h
  constructor
  · nlinarith only [h.1,sq_nonneg (a-1)]
  · nlinarith only [h.2,h.1]

theorem gap_box (a b c e : ℝ) (ha : |a-1| ≤ 1/20000) (hb : |b-1| ≤ 1/20000)
    (hc : |c-1| ≤ 1/20000) (he : |e-1| ≤ 1/20000) :
    1/25 ≤ scalarGap a b c e := by
  obtain ⟨ha2,ha2'⟩ := sq_box a ha
  obtain ⟨hb2,_⟩ := sq_box b hb
  rw [abs_le] at ha hb hc he
  have hp : 0 < a := by linarith
  have ha3 : 1-5/20000 ≤ a^3 := by
    nlinarith only [ha2,ha.1,hp]
  have ha4 : a^4 ≤ 1+6/20000 := by
    have hu : a^2 ≤ (1+1/20000)^2 := by nlinarith only [hp,ha.2]
    nlinarith only [hu,sq_nonneg a]
  have hx : 1-b/a^2 ≤ 5/20000 := by
    have : 1-5/20000 ≤ b/a^2 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [hb.1,ha2'])
    linarith
  have hu : (1-3/20000)/(8*(1+6/20000)) ≤ b^2/(8*a^4) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [ha4,hb2])
  have hv : c/(9*a^3) ≤ (1+1/20000)/(9*(1-5/20000)) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [ha3,hc.2])
  have hw : (1-1/20000)/(144*(1+6/20000)) ≤ e/(144*a^4) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [ha4,he.1])
  unfold scalarGap
  dsimp only
  linarith only [hu,hv,hw,hx,sq_nonneg (1-b/a^2)]

theorem scalar_separation (a b c e z u v : ℝ)
    (hgap : z * scalarGap a b c e ≤
      80*(u + |a-z|) + 152*v + 76*|a^2-z|)
    (ha : |a-1| ≤ 1/20000) (hb : |b-1| ≤ 1/20000)
    (hc : |c-1| ≤ 1/20000) (he : |e-1| ≤ 1/20000)
    (hz : |z-1| ≤ 1/20000) (hu : u ≤ 1/20000) (hv : v ≤ 1/20000) :
    False := by
  have hg := gap_box a b c e ha hb hc he
  obtain ⟨ha2,ha2'⟩ := sq_box a ha
  rw [abs_le] at ha hz
  have hp : 0 ≤ z := by linarith
  have h1 : |a-z| ≤ 2/20000 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h2 : |a^2-z| ≤ 4/20000 := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith only [mul_le_mul_of_nonneg_left hg hp,h1,h2,hgap,hu,hv,hz.1]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

def totalError (A : Frame ι r) :=
  defect A 0 1 + defect A 0 2 + defect A 0 3 + defect A 0 4 +
    defect A 0 20 + defect A 1 19 + defect A 2 18

theorem defect_nn (A : Frame ι r) (l k : ℕ) : 0 ≤ defect A l k :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem separation (A : Frame ι r)
    (hfull : ∃ S ∈ powersetCard r univ, 0 < (rowGram A S).det) (hk : 20 ≤ r) :
    1/20000 < totalError A := by
  by_contra! h
  have hu := defect_nn A 1 19
  have hv := defect_nn A 2 18
  simp only [totalError,defect_zero] at h
  have h1 := abs_nonneg (moment A 1-1)
  have h2 := abs_nonneg (moment A 2-1)
  have h3 := abs_nonneg (moment A 3-1)
  have h4 := abs_nonneg (moment A 4-1)
  have hz := abs_nonneg (moment A 20-1)
  have hh : 0 < ej A 1 := by
    have hm : 0 < moment A 1 := by linarith [neg_le_abs (moment A 1-1)]
    simpa [moment] using hm
  apply scalar_separation _ _ _ _ _ _ _ (finite_gap A hfull hk hh) <;> linarith

#print axioms separation
end RA18.Volume.FlagVar
