import KE01.ScheduleKernels

/-!
Field kernels on completed ladders. All random tapes can be arbitrary,
including tapes correlated with the selected coordinates. The input bound
is unconditional on spectral success, subject to the explicit size tests.
-/

noncomputable section
open Matrix Finset KE01.Stack KE01.Recursive KE01.Power
namespace KE01.Schedule

variable {n k j J L B R T : ℕ} {A : Mat n} {ε κ η ω Y : ℝ}
variable {p : Ladder n}

/-- Probe tapes are indexed by the dimensions actually stored. -/
structure CallTape (p : Ladder n) (L : ℕ) where
  rows : ℕ → Signs L n n
  columns : ∀ i, Signs L n (p.rows i + p.rows (i+1))
  power : Trials L n

/-- Score evaluation for the rows of A and the columns of the shared stack. -/
def sketchOps (A : Mat n) (z : CallTape p L) (B R T : ℕ) (u : ℝ) (i : ℕ) :=
  let D := join (p.P i) (p.P (i+1))
  let v := Recursive.shift B R u (i+1)
  let raw := p.raw A B R T L u (i+1)
  let dual := columnCode D v raw L
  (estimates A raw (Real.sqrt v) (z.rows i)).ops +
    (estimates Dᵀ dual (Real.sqrt v) (z.columns i)).ops

/-- One trial's interior sketch, power and output field kernels. The
predicate returned by checkedOutput allows explicit residual rejection. -/
def measured (A : Mat n) (z : CallTape p (budget n j ε)) (k : ℕ)
    (κ : ℝ) (b : Vec n) :=
  let L := budget n j ε
  let B := base 2000000 L
  let R := rounded n (nnz A) k
  let T := depth B R
  let s := scale n j
  let u := baseShift s κ
  (∑ i ∈ range T, sketchOps A z B R T u i) +
    (checkedOutput A (p.raw A B R T L u 0) s κ ε b z.power).ops

theorem measured_le (z : CallTape p (budget n j ε)) (b : Vec n)
    (hn : 0 < n) (hκ : 1 ≤ κ) (k : ℕ) :
    measured A z k κ b ≤ trialCalls A p k j κ ε b := by
  let L := budget n j ε
  let B := base 2000000 L
  let R := rounded n (nnz A) k
  let T := depth B R
  let s := scale n j
  let u := baseShift s κ
  have hB : 1 ≤ B := Nat.one_le_pow _ 4 (by decide)
  have hR : 1 ≤ R := Nat.one_le_pow _ 4 (by decide)
  have hu : 0 < u := (scale_pos hn j).trans_le (le_baseShift (scale_pos hn j) hκ)
  unfold measured trialCalls calls
  dsimp only
  refine Nat.add_le_add (sum_le_sum ?_) ?_
  · intro i _
    exact sketch_kernels (T:=T) A p hB hR hu _ (z.rows i) (z.columns i)
  · exact (output_spec A (p.raw_valid hB hR hu T L 0) s κ ε b z.power).2

def measuredTotal (A : Mat n) (p : ℕ → Ladder n) (setup : ℕ → ℕ)
    (k J : ℕ) (κ ε : ℝ) (b : Vec n)
    (z : ∀ j, CallTape (p j) (budget n j ε)) :=
  ∑ j ∈ range (J+1), (setup j + measured A (z j) k κ b)

theorem measured_total_le (p : ℕ → Ladder n) (setup : ℕ → ℕ) (b : Vec n)
    (z : ∀ j, CallTape (p j) (budget n j ε)) (hn : 0 < n) (hκ : 1 ≤ κ) :
    measuredTotal A p setup k J κ ε b z ≤ totalCalls A p setup k J κ ε b :=
  sum_le_sum (fun j _ => Nat.add_le_add_left (measured_le (z j) b hn hκ k) _)

/-- Charged operations for all reached trials in a normalized run.
The same theorem also gives the uniform exponents, using the first branch of Fits. -/
theorem measured_bound (p : ℕ → Ladder n) (setup : ℕ → ℕ) (b : Vec n)
    (z : ∀ j, CallTape (p j) (budget n j ε))
    (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det) (h : Normalized A)
    (he : 0 < ε) (he' : ε < 1/2) (hκ : 1 ≤ κ) (hη : 0 < η)
    (htail : sv A k ≤ κ * sv A (n-1)) (hJ : Reached A J)
    (hy : Fits (nnz A) k κ η Y) (hp : ∀ j ≤ J, Ready A (p j) k j ε) :
    (measuredTotal A p setup k J κ ε b z:ℝ) ≤ (∑ j ∈ range (J+1), (setup j:ℝ)) +
      workCoefficient (ChainCost.delta η) *
        (13*logScale A ε)^(logPower (ChainCost.delta η)+8) * Y :=
  (Nat.cast_le.mpr (measured_total_le p setup b z (by omega) hκ)).trans
    (total_calls_bound p setup b hk hkn hA h he he' hκ hη htail hJ hy hp)

/-- Input-level accounting for arbitrary starting matrices in the stated regime.
The setup sum is explicit. This theorem does not assert that a random process
produces the supplied ladders or that a trial succeeds. -/
theorem input_measured (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det)
    (he : 0 < ε) (he' : ε < 1/2) (hκ : 1 ≤ κ) (hη : 0 < η)
    (htail : sv A k ≤ κ * sv A (n-1)) (hreg : κ ≤ (k:ℝ)^(ω-7/3-η)) :
    ∃ a b, let c := |A a b|⁻¹
           0 < c ∧ Normalized (c • A) ∧ nnz (c • A) = nnz A ∧
           ∀ (p : ℕ → Ladder n) (setup : ℕ → ℕ) (y : Vec n) (J : ℕ)
             (z : ∀ j, CallTape (p j) (budget n j ε)),
             Reached (c • A) J → (∀ j ≤ J, Ready (c • A) (p j) k j ε) →
             (measuredTotal (c • A) p setup k J κ ε (c • y) z:ℝ) ≤
               (∑ j ∈ range (J+1), (setup j:ℝ)) +
               workCoefficient (ChainCost.delta η) *
                 (13*logScale A ε)^(logPower (ChainCost.delta η)+8) *
                   ((nnz A:ℝ)*κ + (k:ℝ)^ω) := by
  obtain ⟨a,b,hc,hn,hsize,hcalls⟩ := input_calls hk hkn hA he he' hκ hη htail hreg
  refine ⟨a,b,hc,hn,hsize,?_⟩
  intro p setup y J z hj hready
  exact (Nat.cast_le.mpr (measured_total_le p setup (|A a b|⁻¹ • y) z
    (by omega) hκ)).trans (hcalls p setup y J hj hready)

end KE01.Schedule
