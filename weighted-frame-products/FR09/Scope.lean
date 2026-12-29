module
public import FR09.Combined
public import FR09.Needed
public import FR09.Vectors
public import FR09.Threshold
import Mathlib.Tactic

/-! Precise boundary of the external finite argument and the unrestricted claim. -/
@[expose] public section
namespace FR09.Census

set_option maxHeartbeats 8000000
set_option maxRecDepth 24576

def mask (l : List ℕ) (a : ℕ) := l.foldl (fun z i => z ||| (2^i)) a

theorem mem_mask (l : List ℕ) (d a : ℕ) :
    (mask l a).testBit d = true ↔ a.testBit d = true ∨ d ∈ l := by
  induction l generalizing a with
  | nil => simp [mask]
  | cons i l ih =>
    change (mask l (a ||| 2^i)).testBit d = true ↔ _
    rw [ih,Nat.testBit_or,Nat.testBit_two_pow]
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.mem_cons]
    tauto

def testAll (w : ℕ) : Bool :=
  Bits.check 8193 (fun i => decide (i < 2) || i % 2 == 0 || w.testBit i)

theorem complete_mask : testAll (mask combined (mask needed 0)) := by decide +kernel

theorem split_range (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 8192) (ho : Odd d) :
    d ∈ combined ∨ d ∈ needed := by
  have h := Bits.checked complete_mask d (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq,beq_iff_eq,mem_mask] at h
  rw [Nat.odd_iff] at ho
  have h₀ : (0:ℕ).testBit d = false := by simp
  simp only [h₀,Bool.false_eq_true,false_or] at h
  rcases h with (h|h)|(h|h)
  · omega
  · omega
  · exact Or.inr h
  · exact Or.inl h

/-- The undischarged premise is the external certificate verification. -/
theorem up_to_8192_iff :
    (∀ d : ℕ, 2 ≤ d → d ≤ 8192 → ExistsETF d) ↔ ∀ d ∈ needed, ExistsETF d := by
  constructor
  · intro h d hd
    have h₁ : needed.all (fun i => decide (2 ≤ i ∧ i ≤ 8192)) := by decide +kernel
    have h₂ := List.all_eq_true.mp h₁ d hd
    simp at h₂
    exact h d h₂.1 h₂.2
  intro extraProof d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd hu
    by_cases hsmall : d ≤ 290
    · exact interval d hd hsmall
    by_cases he : d%2=0
    · have hh := (ih (d/2) (by omega) (by omega) (by omega)).double (by omega)
      rwa [show 2*(d/2) = d by omega] at hh
    rcases split_range d hd hu (Nat.odd_iff.mpr (by omega)) with h|h
    · exact (all_verified.2.2 _ h).2.2
    · exact extraProof d h

theorem vector_interval (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 290) :
    ∃ v : Fin (2*d) → Ambient d, VectorETF v :=
  vectors_iff.mpr (interval d hd hu)

theorem vector_list (d : ℕ) (hm : d ∈ combined) :
    ∃ v : Fin (2*d) → Ambient d, VectorETF v :=
  vectors_iff.mpr (all_verified.2.2 _ hm).2.2

end FR09.Census

namespace FR09

/-- Necessary restrictions on a least counterexample. -/
def Remaining (Q d : ℕ) : Prop :=
  290 < d ∧ Odd d ∧ d ∉ Census.combined ∧ ¬IsPrimePow d ∧ ¬IsPrimePow (2*d-1) ∧
    ∀ m q : ℕ, d = m*q → 2 ≤ m → IsPrimePow (2*m-1) → 2*m < q →
      ¬HasSkew q ∧ (IsPrimePow q → q%8 = 5 → q ≤ Q) ∧ q ≠ 2*m+1

theorem remaining_cases :
    ∃ Q : ℕ, Conjecture ↔ ∀ d : ℕ, Remaining Q d → ExistsETF d := by
  obtain ⟨Q,hQ⟩ := uniform_product
  refine ⟨Q,fun h d hd => h d (by have := hd.1; omega),?_⟩
  intro h d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    by_contra hn
    have hlo : 290 < d := lt_of_not_ge fun hle => hn (Census.interval d hd hle)
    have ho : Odd d := by
      rw [Nat.odd_iff]
      by_contra he
      have hh := (ih (d/2) (by omega) (by omega)).double (by omega)
      rw [show 2*(d/2)=d by omega] at hh
      exact hn hh
    refine hn (h d ⟨hlo,ho,fun hd' => hn (Census.all_verified.2.2 _ hd').2.2,
      fun hp => hn (odd_prime_power hp ho),fun hp => hn (paley_etf hd hp),?_⟩)
    intro m q hdq hm hp hmq
    subst d
    refine ⟨fun hs => hn (hs.product hm hp hmq),?_,?_⟩
    · intro hq hr
      exact le_of_not_gt fun hgt => hn (hQ q hgt hq hr m hm hp hmq)
    · intro he
      subst q
      exact hn (endpoint_etf hm hp (ih (m+1) (by nlinarith) (by omega)))

end FR09
