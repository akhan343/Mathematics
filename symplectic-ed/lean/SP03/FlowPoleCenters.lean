module
public import SP03.FlowPoleRanks
public import SP03.FlowFreeRun

/-! A compact kernel test of all support and separation inequalities
for the 314 encoded centers. -/
@[expose] public section
namespace SP03.Series.DiagPhase.FlowPole
open Triple.FourSplit.FlowFreeOrbit Function
set_option maxHeartbeats 2200000

def centerOK (k x : ℕ) : Bool :=
  let re (i j : Idx 4) := FlowFree.raw x i j 0
  nonzeroOK (re (.inl 0) (.inl 1)) &&
    nonzeroOK (re (.inl 0) (.inl 2)) &&
    nonzeroOK (re (.inl 0) (.inl 3)) &&
    nonzeroOK (re (.inl 0) (.inr 3)) &&
    roundOK (re (.inl 0) (.inl 1)) (labelAt labels (2*k)) &&
    roundOK (re (.inl 1) (.inl 0)) (labelAt labels (2*k+1))

def centersOK (x : Fin 314 → ℕ) : Bool :=
  (List.range 314).all fun k =>
    if h : k < 314 then centerOK k (x ⟨k,h⟩) else false

theorem centers_iff (x : Fin 314 → ℕ) :
    centersOK x=true ↔ ∀ k, centerOK k.val (x k)=true := by
  rw [centersOK,List.all_eq_true]
  constructor
  · intro h k
    have v := h k.val (List.mem_range.mpr k.isLt)
    rwa [dite_eq_left k.isLt] at v
  intro h k t
  have u := List.mem_range.mp t
  rw [dite_eq_left u]
  exact h ⟨k,u⟩

theorem centers_ok (X c : Fin 314 → ComplexMat 4) (x : Fin 314 → ℕ)
    (real : ∀ k i j, (c k i j).re = (↑(FlowFree.raw (x k) i j 0)-2^154)/2^144)
    (h : ∀ k i j, ‖X k i j - c k i j‖ ≤ (1:ℝ) / 2^43) (v : centersOK x=true) :
    (∀ k (j : Fin 3), X k (.inl 0) (.inl j.succ) ≠ 0) ∧
    (∀ k, X k (.inl 0) (.inr 3) ≠ 0) ∧
    Injective (fun p : Fin 314 × Bool => (spot (X p.1) p.2)^2) := by
  have t := (centers_iff x).mp v
  simp only [centerOK,Bool.and_eq_true] at t
  refine separated_centers X c ranks h ranks_injective ?_ ?_ ?_
  · intro k j
    obtain ⟨⟨⟨⟨⟨a,b⟩,z⟩,_⟩,_⟩,_⟩ := t k
    rw [real]
    fin_cases j
    · exact nonzero_ok a
    · exact nonzero_ok b
    exact nonzero_ok z
  · intro k
    rw [real]
    exact nonzero_ok (t k).1.1.2
  rintro ⟨k,s⟩
  cases s
  · change |2^18 * |(c k (.inl 0) (.inl 1)).re| - (ranks (k,false):ℝ)| ≤ _
    rw [real]
    exact round_ok (t k).1.2
  change |2^18 * |(c k (.inl 1) (.inl 0)).re| - (ranks (k,true):ℝ)| ≤ _
  rw [real]
  exact round_ok (t k).2

end SP03.Series.DiagPhase.FlowPole
end
