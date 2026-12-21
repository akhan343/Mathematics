module
public import SP03.JetStationary

/-! Accumulating the cubic and trace representatives on a common free
ray with the moving and stationary lines. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix DiagPhase DiagPhase.FlowPole DiagonalLoss Triple.Census Triple.FourSplit
set_option maxHeartbeats 3200000

namespace Mixed
variable {d : Idx 4 → ℂ} {V : ComplexMat 4} {u : Fin 8 → ℂ}

abbrev Extra (B : Finset Task) := {i : Slot // task i ∈ B}
abbrev SetOf (B : Finset Task) := Half.Slots 8 ⊕ Extra B

def rateAt {B : Finset Task} : SetOf B → ℚ :=
  Sum.elim Half.rate (fun i => DiagPhase.rate i.val)

def widthAt {B : Finset Task} : SetOf B → ℕ :=
  Sum.elim Half.width (fun i => DiagPhase.width i.val)

def dirAt {B : Finset Task} (d : Idx 4 → ℂ) (V : ComplexMat 4) (u : Fin 8 → ℂ) :
    SetOf B → ComplexMat 4 :=
  Sum.elim (Half.dir d V u) (fun i => FlowPole.direction d V i.val)

theorem total (B : Finset Task) :
    (∑ i : SetOf B, widthAt i) = 144 + ∑ k ∈ B, reward k := by
  rw [Fintype.sum_sum_type, weights]
  change (∑ i : Half.Slots 8, Half.width i) + _ = _
  rw [Half.total]
  rfl

theorem rate_ok {B : Finset Task} (i : SetOf B) :
    rateAt i < 0 ∧ spaced (widthAt i) (rateAt i) := by
  rcases i with i|i
  · exact Half.rates i
  exact rates i.val

theorem mixed_count (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (i : Function.Injective u)
    (s : ∀ j, Hit (ray d V) (-1/2) (Half.lineAt d u j))
    (B : Finset Task) (b : ∀ k ∈ B, Example d k)
    (p : ∀ j : Extra B, rate j.val ≠ -1/2 ∧ rate j.val ≠ -1) :
    144 + ∑ k ∈ B, reward k ≤ Nat.card (Esc (ray d V)) := by
  have k (j : SetOf B) : Hit (ray d V) (rateAt j) (dirAt d V u j) := by
    rcases j with (j|j)|j
    · exact s j
    · exact all_sixteen a h j
    exact hit_of_example a h j.val (b _ j.property)
  have n (j : SetOf B) : dirAt d V u j ≠ 0 := by
    rcases j with j|j
    · exact Half.nonzero a V u j
    exact direction_ne a V j.val
  choose X c l z e using fun j => (k j).represent (n j)
  rw [← total]
  apply many (h.joint a) widthAt rateAt (fun j => (rate_ok j).1) (fun j => (rate_ok j).2) X c l z
  intro x y r t
  have w := (e x).symm.trans (t.trans (e y))
  rcases x with x|x <;> rcases y with y|y
  · exact congrArg Sum.inl (Half.separated a h i x y r w)
  · rcases x with x|x
    · exact False.elim ((p y).1 r.symm)
    exact False.elim ((p y).2 r.symm)
  · rcases y with y|y
    · exact False.elim ((p x).1 r)
    exact False.elim ((p x).2 r)
  exact congrArg Sum.inr (Subtype.ext (directions a h x.val y.val r w))

theorem extra_count (a : AlgebraicIndependent ℚ d)
    (B : Finset Task) (b : ∀ k ∈ B, Example d k)
    (p : ∀ j : Extra B, rate j.val ≠ -1/2 ∧ rate j.val ≠ -1) :
    Nat.card (Reg d) + (144 + ∑ k ∈ B, reward k) ≤ edDegree 4 ∧
      (Finite (Fiber d) → 144 + ∑ k ∈ B, reward k ≤ loss d) := by
  obtain ⟨V,u,h,i,t⟩ := stationary a
  obtain ⟨g⟩ := complex_model
  have j := independent_input g (mono_low 1 V) (by rw [part_mono]; exact h.joint a)
  have w := input_reduction d (mono_low 1 V) one_pos
  have s := mixed_count a h i t B b p
  refine ⟨(Nat.add_le_add_left s _).trans (regular_add_poles w j).2, fun f => ?_⟩
  rw [loss_eq_poles f w j]
  exact s

def marks : Finset Task := {some (.inl 0),some (.inl 1),some (.inl 2)}
def all : Finset Task := insert (some (.inr (.inr ()))) marks

theorem disjoint (j : Extra all) : rate j.val ≠ -1/2 ∧ rate j.val ≠ -1 := by
  rcases j with ⟨⟨o,e,t,k|⟨i|i,z⟩⟩|j,h⟩
  · norm_num [rate,rateL]
  · simp [task,index,all,marks] at h
  · norm_num [rate,rateL]
  simp [task,all,marks] at h

theorem marks_count (a : AlgebraicIndependent ℚ d) (m : ∀ i, FixedExample d (.inl i)) :
    Nat.card (Reg d) + 288 ≤ edDegree 4 ∧ (Finite (Fiber d) → 288 ≤ loss d) := by
  have b : ∀ k ∈ marks, Example d k := by
    intro k hk
    simp only [marks, Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl <;> exact m _
  have s := extra_count a marks b (fun j => disjoint ⟨j.val, Finset.mem_insert_of_mem j.property⟩)
  rw [show 144 + ∑ k ∈ marks, reward k = 288 by decide +kernel] at s
  exact s

theorem all_count (a : AlgebraicIndependent ℚ d) (m : ∀ i, FixedExample d (.inl i))
    (q : FixedExample d (.inr (.inr ()))) :
    Nat.card (Reg d) + 416 ≤ edDegree 4 ∧ (Finite (Fiber d) → 416 ≤ loss d) := by
  have b : ∀ k ∈ all, Example d k := by
    intro k hk
    simp only [all,marks, Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl
    · exact q
    all_goals exact m _
  have s := extra_count a all b disjoint
  rw [show 144 + ∑ k ∈ all, reward k = 416 by decide +kernel] at s
  exact s

#print axioms marks_count
#print axioms all_count

end Mixed
end SP03.Series.Jet
end
