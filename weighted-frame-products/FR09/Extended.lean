module
public import FR09.Scope
public import FR09.Residual
public import FR09.CrossCases
public import FR09.Witness483
import Mathlib.Tactic

/-! Verified closure of the three certificate families under doubling. -/
@[expose] public section
namespace FR09.Census
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def known : List ℕ := 377 :: 483 :: (Cross.casesList ++ combined)

theorem known_frame (d : ℕ) (hd : d ∈ known) : ExistsETF d := by
  simp only [known,List.mem_cons,List.mem_append] at hd
  rcases hd with rfl|rfl|h|h
  · exact Orbit.etf377
  · exact Orbit.etf483
  · exact Cross.passed d h
  · exact (all_verified.2.2 d h).2.2

def keep (d : ℕ) := decide (2 ≤ d) && !holes.testBit d
def catalogue : List ℕ := (List.range 8193).filter keep

def valid (w : ℕ) :=
  Bits.check 8193 (fun i => !keep i || w.testBit i ||
    (decide (4 ≤ i) && decide (i % 2 = 0) && keep (i/2)))

theorem valid_mask : valid (mask known 0) := by decide +kernel

theorem included (d : ℕ) (hu : d ≤ 8192) (hk : keep d) : ExistsETF d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hx : (0:ℕ).testBit d = false := by simp
    have h := Bits.checked valid_mask d (by omega)
    simp only [hk,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,mem_mask,hx,false_or,Bool.false_eq_true] at h
    rcases h with h|⟨⟨hl,he⟩,ht⟩
    · exact known_frame d h
    have hs := (ih (d/2) (by omega) (by omega) ht).double (by omega)
    rwa [show 2*(d/2)=d by omega] at hs

theorem final_list : catalogue.length = 7624 ∧ catalogue.Nodup ∧
    ∀ d ∈ catalogue, 2 ≤ d ∧ d ≤ 8192 ∧ ExistsETF d := by
  refine ⟨by decide +kernel, (List.nodup_range).filter _, ?_⟩
  intro d hd
  obtain ⟨h,hk⟩ := List.mem_filter.mp hd
  have hu := List.mem_range.mp h
  have hh := hk
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hlo : 2 ≤ d := hh.1
  exact ⟨hlo,by omega,included d (by omega) hk⟩

theorem extended_interval (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 532) : ExistsETF d := by
  have h : Bits.check 533 (fun i => decide (i < 2) || keep i) := by decide +kernel
  have hh := Bits.checked h d (by omega)
  rw [Bool.or_eq_true,decide_eq_true_eq] at hh
  exact included d (by omega) (hh.resolve_left (by omega))

theorem extended_vectors (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 532) :
    ∃ v : Fin (2*d) → Ambient d, VectorETF v :=
  vectors_iff.mpr (extended_interval d hd hu)

theorem catalogue_vectors (d : ℕ) (hd : d ∈ catalogue) :
    ∃ v : Fin (2*d) → Ambient d, VectorETF v :=
  vectors_iff.mpr (final_list.2.2 d hd).2.2

theorem residual_count : residualCases.length = 437 ∧ residualCases.Nodup ∧
    residualCases.all (fun d => decide (533 ≤ d ∧ d ≤ 8192 ∧ d%2 = 1) && !keep d) := by
  decide +kernel

theorem extended_iff :
    (∀ d : ℕ, 2 ≤ d → d ≤ 8192 → ExistsETF d) ↔ ∀ d ∈ residualCases, ExistsETF d := by
  constructor
  · intro h d hd
    have ht := List.all_eq_true.mp residual_count.2.2 d hd
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
    exact h d (by omega) ht.1.2.1
  intro hex d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd hu
    by_cases he : d % 2 = 0
    · by_cases ht : d ≤ 532
      · exact extended_interval d hd ht
      have hh := (ih (d/2) (by omega) (by omega) (by omega)).double (by omega)
      rwa [show 2*(d/2)=d by omega] at hh
    have hc : testAll (mask known (mask residualCases 0)) := by decide +kernel
    have h := Bits.checked hc d (by omega)
    have hx : (0:ℕ).testBit d = false := by simp
    simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,mem_mask,hx,
      Bool.false_eq_true,false_or] at h
    rcases h with (h|h)|(h|h)
    · omega
    · contradiction
    · exact hex d h
    · exact known_frame d h

end FR09.Census

