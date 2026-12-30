import KE01.PairedStep

/-! # Fresh row step and surviving row counts -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower
open KE01.Stack
variable {Ω : Type} [Fintype Ω] {n d k L t : ℕ} {f θ u g a : ℝ}

abbrev RowOutcome (L n : ℕ) := Probes L (n+n) × Bits n

def rowRates (A : Mat n) (Q : Ω → Mat n) (a g f : ℝ) (L t : ℕ) (h : Ω) :=
  probeRates A (Q h) a g f L t

def rowSample (A : Mat n) (Q : Ω → Mat n) (a g f : ℝ) (L t : ℕ) :
    Saved (Ω × RowOutcome L n) n :=
  ⟨fun h => rowRates A Q a g f L t h.1 h.2.1,fun h => h.2.2⟩

theorem row_step (A : Mat n) (p : History Ω) (Q : Ω → Mat n)
    (hu : 0 < u) (hg : 1 ≤ g) (ha : a^2 = g*u) (ht : 0 < θ)
    (hQ : ∀ h, 0 < p.mass h → Accuracy A (Q h) (g*u) θ)
    (hs : θ^2 * (n+n : ℕ) ≤ 1/400) (hL : 10 ≤ L) (hn : n ≤ 2^L)
    (hf : (1/4)^t ≤ f) (hf' : f ≤ 1) :
    ∃ q : Ω → History (RowOutcome L n),
      (∀ h, Dominated (q h) (experiment (rowRates A Q a g f L t h))) ∧
      (∀ h, 0 < p.mass h → 1 - 2*allowance L ≤ totalMass (q h)) ∧
      (rowSample A Q a g f L t).Valid (branch p q) A u g f L := by
  obtain ⟨q,hdom,hb,happ,hbit,hw⟩ := conditional_live p (fun _ => A) Q hu hg ha ht hQ
    hs hL hn hn hf hf'
  refine ⟨q,hdom,hb,fun h hh => happ _ _ (branch_pos hh).2,?_,?_⟩
  · intro i
    rw [branch_avg]
    exact (p.mono (fun h => hw h i)).trans (p.const zero_le_one)
  · intro i
    rw [branch_avg]
    have hg' : 0 < g := by linarith
    have hf0 : 0 < f := lt_of_lt_of_le (by positivity) hf
    have hc := multiplier_nn L hg
    have hi := score_nn A (show 0 < g*u by positivity) i
    exact (p.mono (fun h => hbit h i)).trans (p.const (by positivity))

def rowBound (n k : ℕ) (b v c f : ℝ) : ℝ :=
  c * (2*k + n*(4*b)/v) + n*(4*f)

def colBound (n k : ℕ) (b u c f : ℝ) : ℝ :=
  3*c*k + n*(c*(8*b/u)+4*f)

def entryBound (N k : ℕ) (s u v b c f : ℝ) : ℝ :=
  9*b*c*(k:ℝ)^2 + ((b*(4*s/v)+4*f)*c + (c*(8*s/u)+4*f))*N

private theorem frob_trace {E : Mat n} {b : ℝ} (he : SqBound E b) :
    frob2 E ≤ n*b := by
  rw [← frob2_transpose]
  calc
    _ ≤ ∑ _i : Fin n, b := by
      apply sum_le_sum
      intro i _
      have h := he (Pi.single i 1)
      rw [mulVec_single_one, show len2 (Pi.single i 1) = 1 by
        simp [len2,dotProduct,Pi.single_apply], mul_one] at h
      exact h
    _ = _ := by simp

theorem Saved.Valid.row_count {p : History Ω} {B : Saved Ω n} {A Y : Mat n}
    (h : B.Valid p Y u g f L) (hd : 0 < d) (hN : n ≤ k*d ∨ nnz A ≤ k*d^2)
    (hY : Y = A ∨ Y = endpoint A d k) (hu : 0 < u) (hg : 1 ≤ g) :
    p.avg (fun w => (selected (B.z w) : ℝ)) ≤
      rowBound n k (sv A k^2) (g*u) (multiplier L g) f := by
  have hw : ∃ M E : Mat n, Y = M + E ∧ M.rank ≤ 2*k ∧ SqBound E (4 * sv A k ^ 2) := by
    rcases hY with rfl|rfl
    · obtain ⟨M,E,hA,hr,he⟩ := truncate_svd Y k
      refine ⟨M,E,hA, by omega, fun x => (he x).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (sv Y k)]) (len2_nonneg _)
    · obtain ⟨M,E,hA,hr,he,_⟩ := (endpoint_structure hd hN).2
      exact ⟨M,E,hA,hr,he⟩
  obtain ⟨M,E,hA,hr,he⟩ := hw
  have hv : 0 < g*u := mul_pos (by linarith) hu
  have hc := multiplier_nn L hg
  refine (Stack.row_count p B.z hA hv hc h.rate).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (by exact_mod_cast hr) (div_le_div_of_nonneg_right (frob_trace he) hv.le)) hc)
    le_rfl

end KE01.TracePower
