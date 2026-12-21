module
public import SP03.JetHalfHit
public import SP03.JetMoving

/-! Distinct leading lines of rate one half and the sixteen moving
lines of rate one. The two branches on each half-order line are
separated by the Hahn turn. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix AlgBridge DiagPhase DiagPhase.FlowPole DiagonalLoss Triple.Census Triple.FourSplit
set_option maxHeartbeats 2600000

namespace Half
variable {n : ℕ} {d : Idx 4 → ℂ} {V : ComplexMat 4} {u : Fin n → ℂ}

abbrev Index (n : ℕ) := Bool × Bool × Bool × Fin n

def lineAt (d : Idx 4 → ℂ) (u : Fin n → ℂ) (i : Index n) :=
  projective d i.1 (phaseBit i.2.1) (signBit i.2.2.1) (u i.2.2.2)

theorem distinct (a : AlgebraicIndependent ℚ d) (i : Function.Injective u) :
    Function.Injective (fun t => AlgBridge.line (lineAt d u t)) := by
  rintro ⟨o,e,t,j⟩ ⟨o',e',t',j'⟩ r
  obtain ⟨c,k⟩ := Submodule.span_singleton_eq_span_singleton.mp r.symm
  obtain ⟨g,h,y,w,_⟩ := projective_injective a (sq_phase e) (sq_sign t) (sq_phase e')
    (sq_sign t') (b:=o) (b':=o') (c:=(c : ℂ)) (u:=u j) (v:=u j') k.symm
  obtain rfl := g
  obtain rfl := phaseBit_inj h
  obtain rfl := signBit_inj y
  obtain rfl := i w
  rfl

theorem transported (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (nv : ∀ o e t j, pairing (projective d o (phaseBit e) (signBit t) (u j)) V ≠ 0)
    (hit : ∀ j Y, AlgebraicIndependent ℚ (Sum.elim d (flat Y)) →
      pairing (chart d Complex.I 1 (u j)) Y ≠ 0 →
      Hit (ray d Y) (-1/2) (chart d Complex.I 1 (u j)))
    (i : Index n) : Hit (ray d V) (-1/2) (lineAt d u i) := by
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

abbrev Slots (n : ℕ) := Index n ⊕ Choices

def rate : Slots n → ℚ := Sum.elim (fun _ => -1/2) (fun _ => -1)
def width : Slots n → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)
def dir (d : Idx 4 → ℂ) (V : ComplexMat 4) (u : Fin n → ℂ) : Slots n → ComplexMat 4 :=
  Sum.elim (lineAt d u) (BoundaryRoute.candidate d V)

theorem nonzero (a : AlgebraicIndependent ℚ d) (V : ComplexMat 4)
    (u : Fin n → ℂ) (i : Slots n) : dir d V u i ≠ 0 := by
  rcases i with ⟨o,e,t,j⟩|i
  · exact (projective_direction a (sq_phase e) (sq_sign t) o (u j)).1.nz
  exact candidate_nonzero a V i

theorem separated (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (i : Function.Injective u) (x y : Slots n) (r : rate x = rate y)
    (l : AlgBridge.line (dir d V u x) = AlgBridge.line (dir d V u y)) : x = y := by
  rcases x with x|x <;> rcases y with y|y
  · exact congrArg Sum.inl (distinct a i l)
  · norm_num [rate] at r
  · norm_num [rate] at r
  exact congrArg Sum.inr (candidate_distinct a (h.clear a) l)

theorem rates (i : Slots n) : rate i < 0 ∧ spaced (width i) (rate i) := by
  rcases i with i|i
  · exact ⟨by norm_num [rate], reciprocal (le_refl 2)⟩
  exact ⟨by norm_num [rate], by simpa [width,rate] using reciprocal (le_refl 1)⟩

theorem total (n : ℕ) : (∑ i : Slots n, width i) = 16*n + 16 := by
  simp [width,Index,Choices,Fintype.sum_sum_type]
  ring

theorem count (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (i : Function.Injective u)
    (k : ∀ j, Hit (ray d V) (-1/2) (lineAt d u j)) :
    16*n + 16 ≤ Nat.card (Esc (ray d V)) := by
  have b (j : Slots n) : Hit (ray d V) (rate j) (dir d V u j) := by
    rcases j with j|j
    · exact k j
    exact all_sixteen a h j
  choose X c l z e using fun j => (b j).represent (nonzero a V u j)
  rw [← total]
  apply many (h.joint a) width rate (fun j => (rates j).1) (fun j => (rates j).2) X c l z
  intro x y r p
  exact separated a h i x y r ((e x).symm.trans (p.trans (e y)))

end Half

variable {d : Idx 4 → ℂ} {V : ComplexMat 4}

theorem half_count_general {n : ℕ} {u : Fin n → ℂ}
    (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (i : Function.Injective u)
    (nv : ∀ o e t j, pairing (projective d o (phaseBit e) (signBit t) (u j)) V ≠ 0)
    (hit : ∀ j Y, AlgebraicIndependent ℚ (Sum.elim d (flat Y)) →
      pairing (chart d Complex.I 1 (u j)) Y ≠ 0 →
      Hit (ray d Y) (-1/2) (chart d Complex.I 1 (u j))) :
    30976 + (16*n + 16) ≤ edDegree 4 ∧ (Finite (Fiber d) → 16*n + 16 ≤ loss d) := by
  obtain ⟨g⟩ := complex_model
  have j := independent_input g (mono_low 1 V) (by rw [part_mono]; exact h.joint a)
  have w := input_reduction d (mono_low 1 V) one_pos
  have s := Half.count a h i (Half.transported a h nv hit)
  refine ⟨(Nat.add_le_add (PolynomialArc.regular_bound a) s).trans
    (regular_add_poles w j).2, fun f => ?_⟩
  rw [loss_eq_poles f w j]
  exact s

theorem half_count {u : Fin 8 → ℂ}
    (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (i : Function.Injective u)
    (nv : ∀ o e t j, pairing (projective d o (phaseBit e) (signBit t) (u j)) V ≠ 0)
    (hit : ∀ j Y, AlgebraicIndependent ℚ (Sum.elim d (flat Y)) →
      pairing (chart d Complex.I 1 (u j)) Y ≠ 0 →
      Hit (ray d Y) (-1/2) (chart d Complex.I 1 (u j))) :
    31120 ≤ edDegree 4 ∧ (Finite (Fiber d) → 144 ≤ loss d) :=
  half_count_general a h i nv hit

#print axioms half_count_general
#print axioms half_count
end SP03.Series.Jet
end
