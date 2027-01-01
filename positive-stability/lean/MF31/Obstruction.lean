module

public import MF31.Merge
public import MF31.ArcBounds
public import MF31.Balance
public import MF31.Moments
public import MF31.Rank

/-! # From the scalar arc estimates to the sector theorem -/
@[expose] public section
namespace MF31.Arc
open Real

def Table : Prop := ∀ (a D : ℝ), 0 < a → a ≤ 1/2 → a^2 ≤ D →
    3*(a-D)^2 ≥ D-a^2 → D ≤ a →
    ∃ s B : ℝ, 0 < s ∧ s ≤ 1/2 ∧ D ≤ 2*a*s-B ∧ Envelope s B

/-- Apply a common rotation of the arc to the balanced negative coordinates.
All inequalities from the original finite system survive grouping. -/
theorem from_table (table : Table) : CutBound := by
  intro ι _ u w l a D ha ha' hd he hl hz ht hs hf
  obtain ⟨s,B,hs₀,hs₁,hD,hB⟩ := table a D ha ha' hd he hl
  obtain ⟨x,y,m,hz',hn,hm,hg,hf'⟩ := merge u w l D hz hf
  obtain ⟨v,d,eq,hb⟩ := balance x y hz'
  have hmoment := moments v d (fun i => (eq i i).trans_le (hz' i))
      (fun i j h => (hn i j h).trans_eq (eq i j).symm)
      (by simp only [eq,hg,ht]) hb hB
  simp only [eq] at hmoment
  have hh := arc_test m (gram x y) D hf' (fun i => (d i).arg)
    (fun i => abs_le.mpr ⟨(d i).neg_pi_lt_arg.le,(d i).arg_le_pi⟩) hs₀ hs₁
  rw [hm,hs] at hh
  linarith only [hh,hD,hmoment]

theorem cut_bound : CutBound := by
  apply from_table
  intro a D ha ha' hd he hl
  obtain ⟨s,B,L,K,M,N,P,Q,h₀,h₁,h₂,h⟩ := envelope a D ha ha' hd he hl
  exact ⟨s,B,h₀,h₁,h₂,L,K,M,N,P,Q,h⟩

end MF31.Arc

namespace MF31

theorem sector_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsP A) (r : ℝ) (hr : (A - r • 1).rank ≤ 2)
    (z : ℂ) (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) (hx : z.re ≤ 0) :
    3 * z.re ^ 2 < z.im ^ 2 := sector_rank_two Arc.cut_bound A h r hr z hz hx

theorem sector_double {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsP2 A) (r : ℝ) (hr : (A - r • 1).rank ≤ 2)
    (z : ℂ) (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) :
    0 < z.re ∧ z.im ^ 2 < 3 * z.re ^ 2 := sector_rank_two_sq Arc.cut_bound A h r hr z hz

theorem stability_rank_two {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP2 A)
    (r : ℝ) (hr : (A - r • 1).rank ≤ 2) : Stable A :=
  stable_rank_two Arc.cut_bound A h r hr

end MF31
