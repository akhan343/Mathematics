module
public import SP03.FlowRaySeven

/-! Additive lower bounds from any subcollection of seven independent examples. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 2500000
variable {d : I → ℂ} {V : M}

abbrev Task := Option Kind

def task : Slot → Task
  | .inl i => some (index i.2.2.2)
  | .inr _ => none

def Example (d : I → ℂ) : Task → Prop
  | some k => FixedExample d k
  | none => MovingExample d

def reward : Task → ℕ
  | some (.inl _) => 48
  | some (.inr (.inl _)) => 64
  | some (.inr (.inr _)) => 128
  | none => 16

def numbering : Fin 16 ≃ AlgBridge.Choices :=
  (Finite.equivFinOfCardEq (α:=AlgBridge.Choices) (show Nat.card AlgBridge.Choices=16 by simp [AlgBridge.Choices])).symm

def direction (d : I → ℂ) (V : M) : Slot → M
  | .inl i => lead d i
  | .inr j => BoundaryRoute.candidate d V (numbering j)

theorem direction_ne (a : AlgebraicIndependent ℚ d) (V : M) (i : Slot) :
    direction d V i ≠ 0 := by
  cases i with
  | inl i => exact (AlgBridge.turn_direction i.1 (valid a i.2.1 i.2.2.1 i.2.2.2).1).nz
  | inr j => exact candidate_nonzero a V _

theorem directions (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (i j : Slot)
    (r : rate i=rate j)
    (k : AlgBridge.line (direction d V i)=AlgBridge.line (direction d V j)) : i=j := by
  have ne (i : Index) (j : Fin 16) : rate (.inl i) ≠ rate (.inr j) := by
    rcases i with ⟨_,_,_,x|⟨b|b,h⟩⟩ <;> norm_num [rate,rateL]
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (separate a k)
  · exact (ne i j r).elim
  · exact (ne j i r.symm).elim
  exact congrArg Sum.inr (numbering.injective (candidate_distinct a (h.clear a) k))

open AlgBridge in
theorem moving_all (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (b : MovingExample d)
    (w : AlgBridge.Choices) : Hit (ray d V) (-1) (BoundaryRoute.candidate d V w) := by
  obtain ⟨W,l,s⟩ := swappable_exists a
  have c := all_moving h l (s.both a l b)
  obtain ⟨o,e,t,i⟩ := w
  let u := solution d V o (phaseBit e) (signBit t) i
  have z := normalize_cut (h.clear a) o e t u (candidate_zero (h.clear a) (o,e,t,i))
  have y := Hit.transport (U:=ray d V) (normalMask t) o e (c o e t u z)
  rw [chart,normal_direction] at y
  have k : signBit t ≠ 0 := by cases t <;> simp [signBit]
  exact y.scale k

theorem hit_of_example (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (i : Slot) (b : Example d (task i)) : Hit (ray d V) (rate i) (direction d V i) := by
  rcases i with ⟨o,e,t,j⟩|j
  · change FixedExample d (index j) at b
    obtain ⟨W,w,k⟩ := b
    obtain ⟨f,p⟩ := w.matching (h.acted (select t j) o e)
    have m := k.map_ray f.toRingEquiv (fun i => on_constants f (.inl i))
    apply transfer d o e t j
    rwa [source_ray,← p,← fix_standard f (index j)]
  exact moving_all a h b (numbering j)

theorem reward_check (k : Task) : (∑ i : Slot, if task i=k then width i else 0) = reward k := by
  rcases k with _|⟨i|i|i⟩
  · decide +kernel
  · fin_cases i <;> decide +kernel
  · cases i <;> decide +kernel
  cases i; decide +kernel

theorem weights (B : Finset Task) :
    ∑ k ∈ B, reward k = ∑ i : {i : Slot // task i ∈ B}, width i.val := by
  simp_rw [← reward_check]
  rw [Finset.sum_comm]
  have h (i : Slot) : (∑ k ∈ B, if task i=k then width i else 0) =
      if task i ∈ B then width i else 0 := by simp
  simp_rw [h]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) width

theorem partial_poles (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (B : Finset Task) (b : ∀ k ∈ B, Example d k) :
    (∑ k ∈ B, reward k) ≤ Nat.card (Esc (ray d V)) := by
  let J := {i : Slot // task i ∈ B}
  choose X c l z e using fun i : J =>
    (hit_of_example a h i.val (b _ i.property)).represent (direction_ne a V i.val)
  rw [weights]
  apply many (h.joint a) (fun i : J => width i.val) (fun i => rate i.val)
    (fun i => (rates i.val).1) (fun i => (rates i.val).2) X c l z
  intro i j r w
  exact Subtype.ext (directions a h i.val j.val r ((e i).symm.trans (w.trans (e j))))

open Triple.Census Triple.FourSplit

theorem partial_degree (a : AlgebraicIndependent ℚ d) (B : Finset Task)
    (b : ∀ k ∈ B, Example d k) :
    30976 + (∑ k ∈ B, reward k) ≤ edDegree 4 ∧
    (Finite (Fiber d) → (∑ k ∈ B, reward k) ≤ loss d) := by
  obtain ⟨V,h⟩ := free_exists d
  obtain ⟨g⟩ := complex_model
  have j := independent_input g (mono_low 1 V) (by rw [part_mono]; exact h.joint a)
  have u := partial_poles a h B b
  have w := input_reduction d (mono_low 1 V) one_pos
  constructor
  · exact (Nat.add_le_add (PolynomialArc.regular_bound a) u).trans (regular_add_poles w j).2
  intro f
  rw [loss_eq_poles f w j]
  exact u

theorem one_example (a : AlgebraicIndependent ℚ d) (k : Task) (h : Example d k) :
    30976 + reward k ≤ edDegree 4 ∧ (Finite (Fiber d) → reward k ≤ loss d) := by
  simpa using partial_degree a {k} (by simp [h])

#print axioms weights
#print axioms partial_degree
#print axioms one_example

end SP03.Series.DiagPhase.FlowPole
end
