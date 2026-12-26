module
public import SP03.SymTracePlaceSteps

/-! Canonical product slots in the homogeneous Macaulay calculation.
An outside letter may be exchanged with the first letter of the word,
provided the outside weight strictly decreases. This verifies either
pass of Block::apply without assuming confluence or independence. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole.Macaulay.Steps.Canonical
open Matrix MvPolynomial Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 1000000
variable {K : Type} [Field K] {D : Mat 4 K} {c : Chart D} {polar : Bool}
    {a b d z y : ℕ} {u : ListOf a K} {v : ListOf b K} {w : ListOf z K}
    {T : Coeff a b K} {R : Coeff b z K} {s : Fin b → Slot a}
    {ord : Letter → ℕ} {slots : Fin z → Slot b}

/-- Each noncanonical product is computed from slots of smaller outside
weight. A change of variable order only changes the weight function. -/
def Swaps (ord : Letter → ℕ) (s : Fin b → Slot a) (T : Coeff a b K)
    (R : Coeff b z K) : Prop :=
  ∀ i j, ord (s j).1 < ord i →
    R i j = ∑ k, T i (s j).2 k • R (s j).1 k

/-- The first pass places the coordinate vector of a canonical product
in its slot. No condition on unused slots is necessary. -/
def Fixed (ord : Letter → ℕ) (s : Fin b → Slot a) (slots : Fin z → Slot b)
    (R : Coeff b z K) : Prop :=
  ∀ i j, ord i ≤ ord (s j).1 → ∃ l, slots l = (i,j) ∧ R i j = Pi.single l 1

/-- A single outside letter applied to a previously verified table.
Only the entries for that outside letter in the second table are used. -/
theorem expand (t : Table c polar d u v T) (i x : Letter) (r : Fin a)
    {A : Fin b → Fin z → K}
    (h : ∀ k, X x * v k - ∑ l, A k l • w l ∈ valid c polar (d+1+1)) :
    X x * (X i * u r) - ∑ l, (∑ k, T i r k • A k) l • w l ∈
      valid c polar (d+1+1) := by
  have p := times (t i r) x
  have q : (∑ k, T i r k • (X x * v k - ∑ l, A k l • w l)) ∈
      valid c polar (d+1+1) :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h k)
  simp only [mul_sub,Finset.mul_sum,mul_smul_comm] at p
  simp only [smul_sub,Finset.smul_sum,smul_smul,Finset.sum_sub_distrib] at q
  rw [Finset.sum_comm (f:=fun k l => (T i r k * A k l) • w l)] at q
  have e := (valid c polar (d+1+1)).add_mem p q
  rw [sub_add_sub_cancel] at e
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_smul] using e

/-- Any valid starting values for the canonical products suffice. This
also covers the second pass after elimination of canonical columns. -/
theorem extend (t : Table c polar d u (selected u s) T) (sw : Swaps ord s T R)
    (start : ∀ i j, ord i ≤ ord (s j).1 →
      X i * selected u s j - ∑ l, R i j l • w l ∈ valid c polar (d+1+1)) :
    Table c polar (d+1) (selected u s) w R := by
  intro i
  induction i using WellFounded.induction (measure ord).wf with
  | h i ih =>
    intro j
    rcases le_or_gt (ord i) (ord (s j).1) with le|lt
    · exact start i j le
    rw [sw i j lt]
    change X i * (X (s j).1 * u (s j).2) - _ ∈ _
    rw [mul_left_comm (X i) (X (s j).1)]
    exact expand t i (s j).1 (s j).2 (ih (s j).1 lt)

theorem table (t : Table c polar d u (selected u s) T)
    (sw : Swaps ord s T R) (fix : Fixed ord s slots R) :
    Table c polar (d+1) (selected u s) (selected (selected u s) slots) R := by
  apply extend t sw
  intro i j le
  obtain ⟨l,e,r⟩ := fix i j le
  rw [r]
  simp [Pi.single_apply,ite_smul,selected,e]

/-- Read a row on the canonical list. -/
def evaluate (w : ListOf z K) : (Fin z → K) →ₗ[K] Small K where
  toFun f := ∑ l, f l • w l
  map_add' f g := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a f := by simp [Finset.smul_sum,smul_smul]

theorem evaluate_one (w : ListOf z K) (l : Fin z) :
    evaluate w (Pi.single l 1) = w l := by
  simp [evaluate,Pi.single_apply,ite_smul]

/-- Transport an arbitrary row of product coefficients to the canonical
columns. This includes extra input rows, such as the trace quartic. -/
def project (R : Coeff b z K) : (Slot b → K) →ₗ[K] (Fin z → K) where
  toFun f := ∑ l, f l • R l.1 l.2
  map_add' f g := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a f := by simp [Finset.smul_sum,smul_smul]

theorem project_one (R : Coeff b z K) (i : Letter) (j : Fin b) :
    project R (Pi.single (i,j) 1) = R i j := by
  simp [project,Pi.single_apply,ite_smul]

theorem project_mem (r : Table c polar d v w R) {f : Slot b → K}
    (h : read v f ∈ valid c polar (d+1)) :
    evaluate w (project R f) ∈ valid c polar (d+1) := by
  have e := (valid c polar (d+1)).sub_mem h (combine r f)
  rw [sub_sub_cancel] at e
  simpa only [evaluate,project,LinearMap.coe_mk,AddHom.coe_mk,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e

/-- Commutation rows in the smaller canonical coordinates. The positive
term has outside letter i, the negative term has outside letter j. -/
def difference (T : Coeff a b K) (R : Coeff b z K) (i j : Letter) (l : Fin a) :
    Fin z → K :=
  (∑ k, T j l k • R i k) - (∑ k, T i l k • R j k)

theorem difference_mem (t : Table c polar d u v T) (r : Table c polar (d+1) v w R)
    (i j : Letter) (l : Fin a) :
    evaluate w (difference T R i j l) ∈ valid c polar (d+1+1) := by
  have h := project_mem r (commute_mem t i j l)
  simpa only [commute,map_sub,map_sum,map_smul,project_one,difference] using h

#print axioms extend
#print axioms table
#print axioms project_mem
#print axioms difference_mem
end SP03.SymmetricCut.Place.TracePole.Macaulay.Steps.Canonical
end
