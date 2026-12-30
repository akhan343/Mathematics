import KE01.Resolution

/-! # Implementing the sparse normalization and the two real-valued stopping clocks
The input list traverses existing slots, using row indexing as bookkeeping.
No comparison with a spectral value or transcendental function is used. -/
noncomputable section
namespace KE01.Implementation
open Matrix Finset TracePower
open scoped Classical
variable {n : ℕ} {ε κ : ℝ}

def slots (c : Coordinates n n) :=
  (univ.sigma c.slot).toList

def scan (A : Mat n) : List (Σ _ : Fin n, Fin n) → Work ℝ
  | [] => ⟨0,0⟩
  | p :: ps =>
    let w := scan A ps
    let x := A p.1 p.2
    ⟨max (max x (-x)) w.val, w.ops + 3⟩

theorem scan_spec (A : Mat n) (l : List (Σ _ : Fin n, Fin n)) (x : ℝ) :
    ((scan A l).val ≤ x ↔ 0 ≤ x ∧ ∀ p ∈ l, |A p.1 p.2| ≤ x) ∧
    (scan A l).ops = 3*l.length := by
  induction l with
  | nil => simp [scan]
  | cons a l ih =>
    simp only [scan,abs_eq_max_neg,max_le_iff,ih.1,ih.2,List.forall_mem_cons,List.length_cons]
    exact ⟨by tauto, by omega⟩

def scaleInput (c : Coordinates n n) : Work ℝ :=
  let w := scan c.mat (slots c)
  ⟨w.val⁻¹,w.ops+1⟩

theorem scaleInput_spec (c : Coordinates n n) (hn : 0 < n) :
    (scaleInput c).val = normalizer c.mat hn ∧ (scaleInput c).ops = 3*c.entries+1 := by
  have h := scan_spec c.mat (slots c)
  constructor
  · unfold scaleInput normalizer
    dsimp only
    congr 1
    apply le_antisymm
    · apply (h _).1.mpr
      constructor
      · exact (abs_nonneg _).trans (le_sup' (f:=fun z : Fin n × Fin n => |c.mat z.1 z.2|)
          (mem_univ (⟨0,hn⟩,⟨0,hn⟩)))
      · exact fun p _ => le_sup' (f:=fun z : Fin n × Fin n => |c.mat z.1 z.2|)
          (mem_univ (p.1,p.2))
    · apply sup'_le
      intro z _
      have hw := (h _).1.mp le_rfl
      by_cases hz : z.2 ∈ c.slot z.1
      · exact hw.2 ⟨z.1,z.2⟩ (by simp [slots,hz])
      · simpa [Coordinates.mat,hz] using hw.1
  · simp only [scaleInput,(h 0).2]
    simp [slots,Coordinates.entries]

/-- Operational graph of a loop that compares the target with the
current scalar and multiplies by the fixed factor on a missed test. -/
inductive Reach (factor target : ℝ) : ℝ → ℕ → ℕ → Prop
  | done {x} (h : target ≤ x) : Reach factor target x 0 1
  | step {x i t} (h : x < target) (next : Reach factor target (factor*x) i t) :
      Reach factor target x (i+1) (t+3)

theorem clock {r y x : ℝ} (j : ℕ) (hj : y ≤ r^j*x)
    (hm : ∀ i : ℕ, y ≤ r^i*x → j ≤ i) : Reach r y x j (3*j+1) := by
  induction j generalizing x with
  | zero => simpa using Reach.done (factor:=r) (target:=y) (x:=x) (by simpa using hj)
  | succ j ih =>
    have hx : x < y := lt_of_not_ge (fun h => by
      have := hm 0 (by simpa using h)
      omega)
    rw [show 3*(j+1)+1=3*j+1+3 by omega]
    apply Reach.step hx
    apply ih
    · simpa only [pow_succ,mul_assoc] using hj
    · intro i hi
      exact Nat.le_of_succ_le_succ (hm (i+1) (by simpa only [pow_succ,mul_assoc] using hi))

theorem accuracy_clock (hn : 1 ≤ n) (he : 0 < ε) (he' : ε < 1/2) :
    Reach 2 n ε (Cubic.doublings n ε) (3*Cubic.doublings n ε+1) :=
  clock _ (Cubic.doubling_spec hn he he').1 (Cubic.doubling_spec hn he he').2.2

theorem ratio_clock (hk : 1 ≤ κ) :
    let a := Doubling.lo κ
    Reach 4 256 a (Refine.rounds a 256) (3*Refine.rounds a 256+1) := by
  have h := Doubling.ends hk
  exact clock _ ((Refine.rounds_le h.1 h.2.le _).mp le_rfl)
    (fun j => (Refine.rounds_le h.1 h.2.le j).mpr)

end KE01.Implementation

namespace KE01.Implementation
open TracePower
variable {n : ℕ}

/-- Cost for both real clocks, integer construction of the degree, and
the final search by powers of two. Extra scalar work covers the endpoints,
scale and accuracy parameters. These are computed once per trial. -/
theorem trial_clocks (p : Early.Params n) :
    let L := p.L
    let j := Cubic.doublings n p.d.ε
    let r := Refine.rounds (Doubling.lo p.κ) 256
    let d := Doubling.levels p.κ L
    Reach 2 n p.d.ε j (3*j+1) ∧
    Reach 4 256 (Doubling.lo p.κ) r (3*r+1) ∧
    (3*j+1)+(3*r+1)+r+(3*d+1)+p.l+100 ≤ 10000*L*nnz p.A := by
  intro L j r d
  refine ⟨accuracy_clock p.positive p.d.lo p.d.hi, ratio_clock p.d.bound, ?_⟩
  have h1 : j ≤ L := by unfold j L Early.Params.L Power.budget; omega
  have h2 : d ≤ 4*L := Doubling.levels_le p.d.bound p.hL (Packing.hk p)
  have h3 : r ≤ d := by
    have h4 : 2^r ≤ (2:ℕ)^d :=
      (Nat.le_mul_of_pos_left _ (by have : 1 ≤ L := p.hl; omega : 0 < 200*(2*L))).trans
        (Nat.le_pow_clog (by decide : 1 < 2) (Refine.degree (Doubling.lo p.κ) 256 (2*L)))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h4
  have h5 : p.l ≤ L := Packing.trial_index p
  have h6 : 10 ≤ L := p.hL
  exact le_trans (by omega : _ ≤ 10000*L)
    (Nat.le_mul_of_pos_right _ (p.positive.trans p.hN))

#print axioms scaleInput_spec
#print axioms trial_clocks
end KE01.Implementation
