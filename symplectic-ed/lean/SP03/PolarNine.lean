module
public import SP03.PolarTransfer
public import SP03.CutScores
public import SP03.PackComparison

/-! Reduction of (14.6) to a quotient with two isolated coordinate pairs.
The projective test at 1009 is an explicit hypothesis. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Polar.Nine
open Matrix Gauge.Plane.Pole PrimeFiber PrimeLift Compress Thin.Coordinate Module
open SP03.Merge Series.Flags Window SP03.Certificate

def support : Finset (Entry 4) :=
  Finset.univ.filter fun e => e.1=e.2 ∨ e.1=Sum.inl 3 ∧ e.2=Sum.inl 0

def datum : Mat 4 ℤ := Cut.witness + Matrix.single (.inl 3) (.inl 0) 7

theorem kept (i : Idx 4) : (i,i)∈support := by simp [support]

theorem supported (i j : Idx 4) (h : (i,j)∉support) : datum i j=0 := by
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,not_or] at h
  simp only [datum,Cut.witness,Matrix.add_apply,diagonal_apply_ne _ h.1,zero_add,
    single_apply,ite_eq_right_iff]
  exact fun v => (h.2 ⟨v.1.symm,v.2.symm⟩).elim

theorem size : Fintype.card (Index support)=9 := by
  rw [Fintype.card_coe]
  decide +kernel

instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
def Check := Polar.Chart.Check 1009 support datum

theorem dimension (a : Check) : measure support=edDegree 4 :=
  Thin.Coordinate.dimension _ fun _ h => (Polar.Chart.length a supported h).2

theorem chart_exists : Nonempty (Compress.Chart (data support)) := charts _ kept

variable (c : Compress.Chart (data support))

theorem length (a : Check) : finrank (Ground support) c.RingOf=edDegree 4 :=
  c.dimension.trans (dimension a)

theorem finite (a : Check) : Module.Finite (Ground support) c.RingOf := by
  apply Module.finite_of_finrank_pos
  rw [length c a]
  exact (degree_bounds 4).1

def score (d h : ℕ) := increment c.rows d h

theorem stable (a : Check) {d h : ℕ} (e : score c (d+1) h=score c d (h+1)) :
    edDegree 4=score c d (h+1) :=
  (length c a).symm.trans (sound (fun i => c.preserve _ (Thin.two_steps _ d i)) e).2

theorem comparison (a : Check) {U : ComplexMat 4} (b : AlgebraicIndependent ℚ (flat U))
    (v : Choices U) :
    Integral v ↔ ∃ d h, score c (d+1) h=31392 ∧ score c d (h+1)=31392 := by
  rw [Pack.integral_iff_degree b v,generic_iff_degree]
  constructor
  · intro e
    let : Module.Finite (Ground support) (Alg c.rows) := finite c a
    obtain ⟨d,g⟩ := terminates c.rows
    obtain ⟨h,k⟩ := (g d le_rfl).2
    have r := k h le_rfl
    have t := (stable c a r).symm.trans e
    exact ⟨d,h,r.trans t,t⟩
  rintro ⟨d,h,r,t⟩
  exact (stable c a (d:=d) (h:=h) (r.trans t.symm)).trans t

end SP03.Series.Polar.Nine
end
