module
public import SP03.SymCanonicalProfile
public import SP03.SymBoundaryEdge

/-! Connector to the concrete trace chart. The vacant outside variable
is recovered from the preceding table. On every other outside variable
the data and the commutation rows remain unchanged. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary.Tail
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Macaulay.Steps.Canonical Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 700000
variable {p : Bool} {a b d z y : ℕ} {u : ListOf a F} {s : Fin b → Slot a}
    {T : Coeff a b F} {R : Coeff b z F} {V : Coeff b y F}
    {slots : Fin z → Slot b} {keep : Fin y → Fin z}

/-- Computable restoration of the missing outside-letter row. The
previous table T includes the true reductions of that letter. -/
def restore (s : Fin b → Slot a) (T : Coeff a b F) (R : Coeff b z F) : Coeff b z F :=
  fun i j => if i = 0 then ∑ k, T 0 (s j).2 k • R (s j).1 k else R i j

theorem restore_ne {i : Letter} (ne : i ≠ 0) (s : Fin b → Slot a)
    (T : Coeff a b F) (R : Coeff b z F) : restore s T R i = R i := by
  funext j
  simp only [restore,ne,ite_false]

theorem order_ne (j : Letter) (ne : j ≠ 0) (i : Letter)
    (le : order i ≤ order j) : i ≠ 0 ∧ i ≤ j := by
  have n : i ≠ 0 := by
    intro z
    rw [z,order,order,ite_eq_left rfl,ite_eq_right ne] at le
    exact (Nat.not_le.mpr j.isLt) le
  exact ⟨n,by simpa only [order,n,ne,ite_false,Fin.le_def] using le⟩

theorem restore_swaps (nz : ∀ j, (s j).1 ≠ 0)
    (sw : ∀ i j, i ≠ 0 → (s j).1 < i →
      R i j = ∑ k, T i (s j).2 k • R (s j).1 k) :
    Swaps order s T (restore s T R) := by
  intro i j lt
  rw [restore_ne (nz j)]
  by_cases h : i = 0
  · simp only [restore,h,ite_true]
  rw [restore_ne h]
  exact sw i j h (by simpa only [order,nz j,h,ite_false,Fin.lt_def] using lt)

theorem restore_fixed (nz : ∀ j, (s j).1 ≠ 0)
    (fix : ∀ i j, i ≠ 0 → i ≤ (s j).1 →
      ∃ l, slots l = (i,j) ∧ R i j = Pi.single l 1) :
    Fixed order s slots (restore s T R) := by
  intro i j le
  obtain ⟨n,b⟩ := order_ne _ (nz j) i le
  rw [restore_ne n]
  exact fix i j n b

theorem restore_start {A : Matrix (Fin z) (Fin y) F} (nz : ∀ j, (s j).1 ≠ 0)
    (start : ∀ i j, i ≠ 0 → i ≤ (s j).1 →
      ∃ l, slots l = (i,j) ∧ V i j = A l) :
    Starts order s slots A (restore s T V) := by
  intro i j le
  obtain ⟨n,b⟩ := order_ne _ (nz j) i le
  rw [restore_ne n]
  exact start i j n b

theorem restore_differences {ι : Type} (jobs : ι → Letter × Letter × Fin a)
    (good : ∀ k, (jobs k).1 ≠ 0 ∧ (jobs k).2.1 ≠ 0)
    (s : Fin b → Slot a) (T : Coeff a b F) (R : Coeff b z F) :
    Canonical.differences T (restore s T R) jobs = Canonical.differences T R jobs := by
  ext k l
  simp only [Canonical.differences,Matrix.of_apply,Canonical.difference,restore_ne (good k).1,restore_ne (good k).2]

/-- An explicit table discharges the sparse edge goal used in
SymBoundaryMiddle for degrees three through nine. -/
theorem edge_of_table {links' : Fin y → Slot b}
    (t : Table Marked.chart p d (selected u s) (selected (selected u s) links') V) :
    Edge p d u s links' := by
  intro i j _ _
  exact Steps.step t (Submodule.mem_sup_left (Submodule.subset_span ⟨j,rfl⟩)) i

/-- A first pass and a row membership on the canonical slots suffice
for an edge. The actual second pass is optional. -/
theorem edge_of_span {ι : Type} {M : Matrix ι (Fin z) F}
    {A : Matrix (Fin z) (Fin y) F}
    (t : Table Marked.chart p d u (selected u s) T) (sw : Swaps order s T R)
    (fix : Fixed order s slots R)
    (rows : ∀ r, evaluate (selected (selected u s) slots) (M r) ∈ rel p (d+1+1))
    (span : Spanned M keep A) :
    Edge p (d+1) u s (slots ∘ keep) := by
  have r := Canonical.table t sw fix
  have f := Canonical.table_of_span r (M:=M) rows span
  apply edge_of_table (V:=Canonical.post R A)
  rw [show selected (selected u s) (slots ∘ keep) =
    selected (selected u s) slots ∘ keep from rfl]
  exact f

#print axioms restore_swaps
#print axioms restore_differences
#print axioms edge_of_table
#print axioms edge_of_span
end SP03.SymBoundary.Tail
end
