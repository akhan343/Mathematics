import KE01.Randomized
import KE01.ScheduleSetup

/-! # Two probe batches at an arbitrary stage

The row and column sign tapes may be arbitrary. In particular the second
batch can use a stack fixed after seeing the first batch. These field charges
require no spectral success event. The rate controls are separate. -/

noncomputable section
open Matrix KE01.Stack KE01.Recursive
namespace KE01.Schedule

variable {m n L N B : ℕ}

/-- The column operator charged by the scheduling kernels is exactly the
one used in the adaptive sampling procedure, including its evaluation code. -/
theorem columnCode_eq (S : Rect m n) (v : ℝ) (q : Code n) (L : ℕ) :
    columnCode S v q L = Recursive.columnOp S v L q := rfl

/-- Field operations of both batches, including all linear map evaluations,
squared responses, sums and divisions in the block averages. -/
def probePair (X : Mat n) (S : Rect m n) (q : Code n) (v a : ℝ)
    (r : Signs L n n) (z : Signs L n m) : ℕ :=
  (estimates X q a r).ops + (estimates Sᵀ (columnCode S v q L) a z).ops

theorem probe_pair_spec (X : Mat n) (S : Rect m n) (q : Code n) (v a : ℝ)
    (r : Signs L n n) (z : Signs L n m) (hv : 0 < v) (hq : q.Valid) :
    (estimates X q a r).val = (fun i => Stack.estimate X q.mat a i r) ∧
    (estimates Sᵀ (columnCode S v q L) a z).val =
      (fun i => Stack.estimate Sᵀ (Recursive.columnOp S v L q).mat a i z) :=
  ⟨(estimates_spec X hq a r).1,(estimates_spec Sᵀ (column_valid S hv hq) a z).1⟩

/-- This statement also identifies the actual rounded rates, coordinate by
coordinate. It applies to either batch via columnCode_eq and column_valid. -/
theorem estimates_rates (X : Rect m n) (q : Code n) (a g f : ℝ) (t : ℕ)
    (z : Signs L m n) (hq : q.Valid) (i : Fin m) :
    TracePower.rounded t (2 * (1000*L) * g * (estimates X q a z).val i + f) =
      (TracePower.probeRates X q.mat a g f L t z).p i := by
  rw [(estimates_spec X hq a z).1]
  rfl

theorem probe_pair_cost (X : Mat n) (S : Rect m n) (q : Code n) (v a : ℝ)
    (r : Signs L n n) (z : Signs L n m)
    (hn : 1 ≤ n) (hN : n ≤ N) (hx : nnz X ≤ N)
    (hm : m ≤ 2*n) (hs : nnz S ≤ 2*N)
    (hL : 1 ≤ L) (hb : (2000000*L)^2 ≤ B) (hv : 0 < v) (hq : q.Valid) :
    probePair X S q v a r z ≤ 10^8 * L * B * (q.cost + N) := by
  have hcol := column_cost S q v hn hN hm hs hL hb
  have hB : 1 ≤ B := le_trans (by positivity : 0 < (2000000*L)^2) hb
  have hsum : probeSlots X q + probeSlots Sᵀ (columnCode S v q L) ≤
      B*(224*(q.cost+N)) := by
    unfold probeSlots
    rw [nnz_trans]
    have h₁ : q.cost + 24*N ≤ B*(q.cost+24*N) := Nat.le_mul_of_pos_left _ hB
    refine le_trans (b := q.cost + 24*N + B*(q.cost+200*N)) (by omega) ?_
    refine le_trans (Nat.add_le_add_right h₁ _) ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold probePair
  refine (Nat.add_le_add (estimates_spec X hq a r).2
    (estimates_spec Sᵀ (column_valid S hv hq) a z).2).trans ?_
  rw [← Nat.mul_add]
  refine (Nat.mul_le_mul (by omega : 256*(100*L+1) ≤ 26000*L) hsum).trans ?_
  calc
    _ = (26000*224)*L*B*(q.cost+N) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

private theorem single_degree (hL : 1 ≤ L) (hb : (2000000*L)^2 ≤ B) :
    Recursive.degree 1 L + 1 ≤ B := by
  have he := degree_estimate hL le_rfl
  rw [Real.sqrt_one, mul_one] at he
  have hd : Recursive.degree 1 L + 1 ≤ 110000*L := by exact_mod_cast he
  exact (show Recursive.degree 1 L + 1 ≤ 2000000*L by omega).trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hb)

/-- A single refinement on a square sparse matrix at ratio one. -/
theorem improve_cost (X : Mat n) (qprev : Code n) (v : ℝ)
    (hn : 1 ≤ n) (hN : n ≤ N) (hx : nnz X ≤ N)
    (hL : 1 ≤ L) (hb : (2000000*L)^2 ≤ B) :
    (Recursive.improve (gram X v) qprev 1 L).cost ≤ 100 * B * (qprev.cost + N) := by
  dsimp only [Recursive.improve, gram]
  rw [mul_comm 100 B, mul_assoc B]
  exact Nat.mul_le_mul (single_degree hL hb) (by omega)

/-- The initial scalar-preconditioned inverse application. -/
theorem start_cost (A : Mat n) (v : ℝ)
    (hn : 1 ≤ n) (hN : n ≤ N) (hx : nnz A ≤ N)
    (hL : 1 ≤ L) (hb : (2000000*L)^2 ≤ B) :
    (Recursive.start A v L).cost ≤ 100 * B * N := by
  dsimp only [Recursive.start, Recursive.improve, gram, Recursive.scalar]
  rw [mul_comm 100 B, mul_assoc B]
  exact Nat.mul_le_mul (single_degree hL hb) (by omega)

end KE01.Schedule
