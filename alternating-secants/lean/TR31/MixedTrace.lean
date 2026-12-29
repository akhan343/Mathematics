module

public import TR31.Mixed
public import TR31.MixedTraceCounts
public import TR31.Reduction

/-!
# A square trace in every dimension at least eight

This is a reduction to exactly 33 mixed minor tests. The seed list is
explicit and computable. The first three difference levels begin at
dimensions 16, 17 and 24. In the fourth difference all counts and the
required order are constant, so padding a single seed suffices.
-/

@[expose] public section
namespace TR31.Mixed
open Quartic (cuts cuts_mono)

def traceCutCounts (f c a b : ℕ) : Counts :=
  fun t q => if t = 0 then traceCounts f c 0 q else traceCounts a b 0 q

structure TraceSeed where
  h : ℕ
  n : ℕ
  counts : Counts
  order : ℕ

def TraceSeed.valid (b : TraceSeed) := W cuts b.h b.n b.counts b.order

/-- An executable description using the grouping order of the replay tool. -/
def TraceSeed.summary (b : TraceSeed) : ℕ × ℕ × List ℕ × ℕ :=
  (b.n, b.h, (List.range (b.h+1)).flatMap fun t =>
    [b.counts t 0, b.counts t 1, b.counts t 2], b.order)

def traceZero (m : ℕ) : TraceSeed :=
  ⟨0, m, traceCounts (fullCount m) (partialCount m), m.choose 4⟩

def traceOne (m : ℕ) : TraceSeed :=
  ⟨1, m+8, traceCutCounts (fullInc m) (partialInc m) (fullCount m) (partialCount m),
    Quartic.delta m⟩

def traceTwo (m : ℕ) : TraceSeed :=
  ⟨2, m+16, traceCutCounts (fullSecond m) (partialSecond m) (fullInc m) (partialInc m),
    Quartic.second m⟩

def traceThree (m : ℕ) : TraceSeed :=
  ⟨3, m+24, traceCutCounts 32 0 (fullSecond m) (partialSecond m), 512*m+5376⟩

def traceFour : TraceSeed := ⟨4,32,traceCutCounts 0 0 32 0,4096⟩

def traceSeeds : List TraceSeed :=
  (List.range 8).map (fun r => traceZero (8+r)) ++
  (List.range 8).map (fun r => traceOne (8+r)) ++
  (List.range 8).map (fun r => traceTwo (1+r)) ++
  (List.range 8).map traceThree ++ [traceFour]

theorem traceSeeds_length : traceSeeds.length = 33 := by decide
theorem traceSeeds_distinct : (traceSeeds.map fun b => (b.h,b.n)).Nodup := by decide

/-- Only nonvanishing of the 33 given minors is assumed. -/
def TraceBases := ∀ b ∈ traceSeeds, TraceSeed.valid b

private lemma trace_cut_step {h m f c a b g d u v : ℕ}
    (A : W cuts h m (traceCutCounts f c a b) u)
    (B : W cuts (h+1) (m+8) (traceCutCounts g d f c) v) :
    W cuts h (m+8) (traceCutCounts (f+g) (c+d) (a+f) (b+c)) (u+v) := by
  have G := glue (h := h) (k := 8) cuts_mono rfl (by simp [cuts,Nat.mul_add])
    (Or.inr rfl) (by intro q; simp [traceCutCounts]) A B
  apply G.extend le_rfl
  intro t _ q
  by_cases ht : t = 0 <;> fin_cases q <;> simp [traceCutCounts,traceCounts,ht]

theorem traceThree_step (m : ℕ) (A : (traceThree m).valid) (B : traceFour.valid) :
    (traceThree (m+8)).valid := by
  have B' : W cuts 4 (m+24+8) (traceCutCounts 0 0 32 0) 4096 :=
    W.extend B (by simp [traceFour]) (by intros; exact le_rfl)
  change W cuts 3 (m+24) (traceCutCounts 32 0 (fullSecond m) (partialSecond m))
    (512*m+5376) at A
  have G := trace_cut_step A B'
  simp only [TraceSeed.valid,traceThree,fullSecond_step,partialSecond_step]
  rw [show m+8+24 = m+24+8 by omega, show 512*(m+8)+5376 = 512*m+5376+4096 by omega]
  exact G

theorem traceTwo_step (m : ℕ) (hm : 1 ≤ m) (A : (traceTwo m).valid)
    (B : (traceThree m).valid) : (traceTwo (m+8)).valid := by
  simp only [TraceSeed.valid,traceTwo,traceThree] at A B ⊢
  rw [Quartic.second_step,fullSecond_step,partialSecond_step,fullInc_step m hm,
    partialInc_step m hm]
  exact trace_cut_step A B

theorem traceOne_step (m : ℕ) (hm : 8 ≤ m) (A : (traceOne m).valid)
    (B : (traceTwo m).valid) : (traceOne (m+8)).valid := by
  simp only [TraceSeed.valid,traceOne,traceTwo] at A B ⊢
  rw [Quartic.delta_step,fullInc_step m (by omega),partialInc_step m (by omega),
    fullCount_step m hm,partialCount_step m hm]
  exact trace_cut_step A B

theorem traceZero_step (m : ℕ) (hm : 8 ≤ m) (A : (traceZero m).valid)
    (B : (traceOne m).valid) : (traceZero (m+8)).valid := by
  simp only [TraceSeed.valid,traceZero,traceOne] at A B ⊢
  have G := glue (h := 0) (k := 8) cuts_mono rfl rfl (Or.inr rfl) (fun _ => rfl) A B
  rw [Quartic.rows_step,fullCount_step m hm,partialCount_step m hm]
  apply G.extend le_rfl
  intro t ht q
  have : t = 0 := by omega
  fin_cases q <;> simp [traceCutCounts,traceCounts,this]

theorem traceThree_all (base : TraceBases) (m : ℕ) : (traceThree m).valid := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 8
    · apply base
      simp only [traceSeeds,List.mem_append]
      exact .inl (.inr (List.mem_map.mpr ⟨m,List.mem_range.mpr h,rfl⟩))
    obtain ⟨k,rfl⟩ : ∃ k, m = k+8 := ⟨m-8,by omega⟩
    exact traceThree_step k (ih k (by omega)) (base _ (by simp [traceSeeds]))

theorem traceTwo_all (base : TraceBases) (m : ℕ) (hm : 1 ≤ m) : (traceTwo m).valid := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 9
    · apply base
      simp only [traceSeeds,List.mem_append]
      exact .inl (.inl (.inr (List.mem_map.mpr
        ⟨m-1,List.mem_range.mpr (by omega),congrArg traceTwo (by omega)⟩)))
    obtain ⟨k,rfl⟩ : ∃ k, m = k+8 := ⟨m-8,by omega⟩
    exact traceTwo_step k (by omega) (ih k (by omega) (by omega)) (traceThree_all base k)

theorem traceOne_all (base : TraceBases) (m : ℕ) (hm : 8 ≤ m) : (traceOne m).valid := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 16
    · apply base
      simp only [traceSeeds,List.mem_append]
      exact .inl (.inl (.inl (.inr (List.mem_map.mpr
        ⟨m-8,List.mem_range.mpr (by omega),congrArg traceOne (by omega)⟩))))
    obtain ⟨k,rfl⟩ : ∃ k, m = k+8 := ⟨m-8,by omega⟩
    exact traceOne_step k (by omega) (ih k (by omega) (by omega)) (traceTwo_all base k (by omega))

/-- Square mixed interpolation at every trace dimension m ≥ 8, conditional
on the stated 33 finite tests. -/
theorem mixed_trace (base : TraceBases) (m : ℕ) (hm : 8 ≤ m) :
    W Quartic.cuts 0 m (traceCounts (fullCount m) (partialCount m)) (m.choose 4) := by
  change (traceZero m).valid
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 16
    · apply base
      simp only [traceSeeds,List.mem_append]
      exact .inl (.inl (.inl (.inl (List.mem_map.mpr
        ⟨m-8,List.mem_range.mpr (by omega),congrArg traceZero (by omega)⟩))))
    obtain ⟨k,rfl⟩ : ∃ k, m = k+8 := ⟨m-8,by omega⟩
    exact traceZero_step k (by omega) (ih k (by omega) (by omega)) (traceOne_all base k (by omega))

end TR31.Mixed
