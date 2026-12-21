module
public import SP03.JetMarksFinal
public import SP03.JetSpotTraceLift

/-! Distinct directions in all four rates, allowing trace points in arbitrary chart coordinates. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet.Combined
open Matrix
set_option maxHeartbeats 3500000

open AlgBridge DiagPhase DiagPhase.FlowPole DiagonalLoss Triple.Census Triple.FourSplit
open SP03.Series.Jet.Mixed

variable {n : ℕ} {d : Idx 4 → ℂ} {V : ComplexMat 4} {u : Fin n → ℂ}
theorem transported (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (nv : ∀ o e t j, pairing (projective d o (phaseBit e) (signBit t) (u j)) V ≠ 0)
    (hit : ∀ j Y, AlgebraicIndependent ℚ (Sum.elim d (flat Y)) →
      pairing (chart d Complex.I 1 (u j)) Y ≠ 0 →
      Hit (ray d Y) (-3/4) (chart d Complex.I 1 (u j)))
    (i : Half.Index n) : Hit (ray d V) (-3/4) (Half.lineAt d u i) := by
  obtain ⟨o,e,t,j⟩ := i
  have b : signBit t ≠ 0 := by cases t <;> simp [signBit]
  have m : AlgBridge.turn o (reflect e (signs (normalMask t) (chart d Complex.I 1 (u j)))) =
      signBit t • projective d o (phaseBit e) (signBit t) (u j) := by
    rw [chart, normal_direction]
    rfl
  have w : pairing (chart d Complex.I 1 (u j)) (FlowPole.velocity (normalMask t) o e V) ≠ 0 := by
    rw [velocity_adj, m, pairing, transpose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    exact mul_ne_zero b (nv o e t j)
  have k := hit j _ ((h.acted (normalMask t) o e).joint a) w
  rw [← source_ray] at k
  have p := Hit.transport (U:=ray d V) (normalMask t) o e k
  rw [m] at p
  exact p.scale b


abbrev Jobs := SetOf Jet.Mixed.marks ⊕ Half.Index 4

def pace : Jobs → ℚ := Sum.elim rateAt (fun _ => -3/4)
def mult : Jobs → ℕ := Sum.elim widthAt (fun _ => 4)

def dir (d : Idx 4 → ℂ) (V : ComplexMat 4) (u : Fin 8 → ℂ) (v : Fin 4 → ℂ) :
    Jobs → ComplexMat 4 := Sum.elim (dirAt d V u) (Half.lineAt d v)

theorem size : (∑ i : Jobs, mult i) = 416 := by
  rw [Fintype.sum_sum_type]
  simp only [mult,Sum.elim_inl,Sum.elim_inr]
  rw [Jet.Mixed.total,show 144 + ∑ k ∈ Jet.Mixed.marks, reward k = 288 by decide +kernel]
  simp [Half.Index]

theorem rate_mult (i : Jobs) : pace i < 0 ∧ spaced (mult i) (pace i) := by
  rcases i with i|i
  · exact rate_ok i
  exact ⟨by norm_num [pace],quarters⟩

theorem apart (i : SetOf Jet.Mixed.marks) : rateAt i ≠ -3/4 := by
  rcases i with (i|i)|⟨⟨o,e,t,k|⟨i|i,z⟩⟩|j,h⟩
  · norm_num [rateAt,Half.rate]
  · norm_num [rateAt,Half.rate]
  · norm_num [rateAt,rate,rateL]
  · norm_num [rateAt,rate,rateL]
  · simp [task,index,Jet.Mixed.marks] at h
  norm_num [rateAt,rate]

variable {v : Fin 4 → ℂ} {r : Fin 8 → ℂ}

theorem unique (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (i : Function.Injective r) (j : Function.Injective v)
    (x y : Jobs) (p : pace x = pace y) (w : line (dir d V r v x) = line (dir d V r v y)) :
    x = y := by
  rcases x with x|x <;> rcases y with y|y
  · apply congrArg Sum.inl
    have t (z : Extra Jet.Mixed.marks) := Jet.Mixed.disjoint (⟨z.val, Finset.mem_insert_of_mem z.property⟩)
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Half.separated a h i x y p w)
    · rcases x with x|x
      · exact False.elim ((t y).1 p.symm)
      exact False.elim ((t y).2 p.symm)
    · rcases y with y|y
      · exact False.elim ((t x).1 p)
      exact False.elim ((t x).2 p)
    exact congrArg Sum.inr (Subtype.ext (directions a h x.val y.val p w))
  · exact False.elim (apart x p)
  · exact False.elim (apart y p.symm)
  exact congrArg Sum.inr (Half.distinct a j w)

theorem count (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (i : Function.Injective r) (j : Function.Injective v)
    (l : ∀ x, Hit (ray d V) (-1/2) (Half.lineAt d r x))
    (m : ∀ x, Hit (ray d V) (-3/4) (Half.lineAt d v x)) :
    416 ≤ Nat.card (Esc (ray d V)) := by
  have b : ∀ k ∈ Jet.Mixed.marks, Example d k := by
    intro k hk
    simp only [Jet.Mixed.marks,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl <;> exact JetMark.marked_pole a _
  have k (x : Jobs) : Hit (ray d V) (pace x) (dir d V r v x) := by
    rcases x with ((x|x)|x)|x
    · exact l x
    · exact all_sixteen a h x
    · exact hit_of_example a h x.val (b _ x.property)
    exact m x
  have z (x : Jobs) : dir d V r v x ≠ 0 := by
    rcases x with (x|x)|x
    · exact Half.nonzero a V r x
    · exact direction_ne a V x.val
    exact Half.nonzero a V v (.inl x)
  choose X c y n e using fun x => (k x).represent (z x)
  rw [← size]
  apply many (h.joint a) mult pace (fun x => (rate_mult x).1) (fun x => (rate_mult x).2) X c y n
  intro x y p t
  exact unique a h i j x y p ((e x).symm.trans (t.trans (e y)))

#print axioms count

end SP03.Series.Jet.Combined
end
