import KE01.ScheduleTotal

/-! Sparse implementations of the sign responses and the repeated power
tests. Signs, comparisons and order statistics are inputs or control work.
All counts below are field-operation slots. -/

noncomputable section
open Matrix Finset KE01.Stack KE01.Recursive KE01.Power
namespace KE01.Schedule

variable {n m L B R T i : ℕ} {q : Code n} {a s κ ε : ℝ}

theorem split_augmentation (X : Rect m n) (a : ℝ) (z : Vec (m+n)) :
    (augment X a)ᵀ *ᵥ z =
    Xᵀ *ᵥ (fun i => z (Fin.castAdd n i)) + a • (fun i => z (Fin.natAdd m i)) := by
  funext i
  simp only [mulVec, dotProduct, augment, Fin.sum_univ_add, transpose_apply, join_left,
    join_right, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp [Matrix.one_apply]

def response (X : Rect m n) (q : Code n) (a : ℝ) (z : Fin (m+n) → Bool) :
    Work (Vec m) :=
  let left := fun i => signs z (Fin.castAdd n i)
  let right := fun i => signs z (Fin.natAdd m i)
  let h := mv Xᵀ left
  let r := q.eval (h.val + a • right)
  let y := mv X r.val
  ⟨y.val, h.ops + 2*n + r.ops + y.ops⟩

theorem response_spec (X : Rect m n) (hq : q.Valid) (a : ℝ) (z : Fin (m+n) → Bool) :
    (response X q a z).val = approxProbe X q.mat a z ∧
    (response X q a z).ops + 3*m ≤ probeSlots X q := by
  dsimp only [response, approxProbe]
  constructor
  · rw [mv_val, hq.1, mv_val, split_augmentation]
  · rw [mv_ops, mv_ops, nnz_trans]
    unfold probeSlots
    have h := hq.2 ((mv Xᵀ fun i => signs z (Fin.castAdd n i)).val +
      a • (fun i => signs z (Fin.natAdd m i)))
    omega

abbrev Signs (L m n : ℕ) := Fin (100*L+1) → Fin 256 → Fin (m+n) → Bool

def estimates (X : Rect m n) (q : Code n) (a : ℝ) (z : Signs L m n) :
    Work (Vec m) :=
  let r := fun t j => response X q a (z t j)
  ⟨fun i => middle fun t => (∑ j, ((r t j).val i)^2)/256,
    ∑ t, ((∑ j, ((r t j).ops + 2*m)) + m)⟩

theorem estimates_spec (X : Rect m n) (hq : q.Valid) (a : ℝ) (z : Signs L m n) :
    (estimates X q a z).val = (fun i => estimate X q.mat a i z) ∧
    (estimates X q a z).ops ≤ 256*(100*L+1)*probeSlots X q := by
  constructor
  · simp only [estimates, estimate, fun t => (response_spec X hq a t).1]
  have ht (t : Fin (100*L+1)) :
      (∑ j, ((response X q a (z t j)).ops + 2*m)) + m ≤ 256*probeSlots X q := by
    have h₁ : (∑ j, ((response X q a (z t j)).ops + 2*m)) + 256*m =
        ∑ j, ((response X q a (z t j)).ops + 3*m) := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_fin, smul_eq_mul, smul_eq_mul]
      omega
    have h₂ := sum_le_sum (s:=univ) (fun j _ => (response_spec X hq a (z t j)).2)
    rw [sum_const, card_fin, smul_eq_mul] at h₂
    omega
  simpa only [estimates, sum_const, card_fin, smul_eq_mul, ← mul_assoc,
    mul_comm (100*L+1) 256] using (sum_le_sum (s:=univ) (fun t _ => ht t))

theorem sketch_kernels (X : Mat n) (p : Ladder n)
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hu : 0 < u)
    (a : ℝ) (rows : Signs L n n) (cols : Signs L n (p.rows i + p.rows (i+1))) :
    let D := join (p.P i) (p.P (i+1))
    let v := Recursive.shift B R u (i+1)
    let raw := p.raw X B R T L u (i+1)
    let dual := columnCode D v raw L
    (estimates X raw a rows).ops + (estimates Dᵀ dual a cols).ops ≤
      sketchSlots X p B R T L u i := by
  intro D v raw dual
  have hq : raw.Valid := p.raw_valid hB hR hu T L _
  have hd : dual.Valid := column_valid D (hu.trans_le (shift_min hB hR hu _)) hq
  unfold sketchSlots
  dsimp only
  rw [mul_add]
  exact Nat.add_le_add (estimates_spec X hq a rows).2 (estimates_spec Dᵀ hd a cols).2

def powerKernel (q : Code n) (s : ℝ) (x : Vec n) : ℕ → Work (Vec n)
  | 0 => ⟨x,0⟩
  | m+1 =>
    let p := powerKernel q s x m
    let y := q.eval p.val
    ⟨s • y.val, p.ops + y.ops + n⟩

theorem power_spec (hq : q.Valid) (s : ℝ) (x : Vec n) (m : ℕ) :
    (powerKernel q s x m).val = (s • q.mat)^m *ᵥ x ∧
      (powerKernel q s x m).ops ≤ m*(q.cost+n) := by
  induction m with
  | zero => simp [powerKernel]
  | succ m ih =>
    rw [powerKernel]
    dsimp only
    constructor
    · rw [hq.1, ih.1, pow_succ', ← mulVec_mulVec, smul_mulVec]
    · rw [Nat.succ_mul, add_assoc]
      exact Nat.add_le_add ih.2 (Nat.add_le_add_right (hq.2 _) _)

def oneTest (A : Mat n) (q : Code n) (s : ℝ) (L : ℕ) (z : Fin n → Bool) : Work Prop :=
  let y := powerKernel q s (signs z) (10*L)
  let v := mv A y.val
  ⟨y.val ≠ 0 ∧ len2 v.val ≤ 4*s*len2 y.val, y.ops + (v.ops + 4*n + 2)⟩

theorem oneTest_spec (A : Mat n) (hq : q.Valid) (s : ℝ) (L : ℕ) (z : Fin n → Bool) :
    (oneTest A q s L z).val = Pass A s (run (s • q.mat) (10*L) z) ∧
    (oneTest A q s L z).ops ≤ 10*L*(q.cost+n) + (2*nnz A+4*n+2) := by
  obtain ⟨he,ho⟩ := power_spec hq s (signs z) (10*L)
  dsimp only [oneTest, Pass, run]
  rw [mv_val, mv_ops, he]
  exact ⟨rfl, Nat.add_le_add_right ho _⟩

/-- The two predicate values specify comparisons. The continuation
predicate takes priority over the acceptance predicate in a trial. -/
def checkedOutput (A : Mat n) (q : Code n) (s κ ε : ℝ) (b : Vec n) (z : Trials L n) :
    Work (Prop × Vec n × Prop) :=
  let test := fun i => oneTest A (last A q s κ L) s L (z i)
  let x := answer A q κ L b
  let y := mv A x.val
  ⟨(∃ i, (test i).val, x.val, len2 (y.val-b) ≤ ε^2 * len2 b),
    (∑ i, (test i).ops) + x.ops + (y.ops + 5*n + 2)⟩

theorem output_spec (A : Mat n) (hq : q.Valid) (s κ ε : ℝ) (b : Vec n) (z : Trials L n) :
    let x := answer A q κ L b
    let y := checkedOutput A q s κ ε b z
    y.val = (continueTrial A q s κ L z, x.val, len2 (A *ᵥ x.val-b) ≤ ε^2*len2 b) ∧
    y.ops ≤ outputSlots A q s κ L b := by
  have ht (i) := oneTest_spec A (last_valid A hq s κ L) s L (z i)
  have hs := sum_le_sum (s:=univ) (fun i _ => (ht i).2)
  rw [sum_const, card_fin, smul_eq_mul] at hs
  simp only [checkedOutput, mv_val, mv_ops, fun i => (ht i).1, continueTrial,
    Advance, outputSlots]
  exact ⟨trivial, Nat.add_le_add_right (Nat.add_le_add_right hs _) _⟩

end KE01.Schedule
