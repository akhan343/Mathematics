module
public import FR09.CrossCheck
public import FR09.CrossAnalysis
public import FR09.CrossFrame
public import FR09.Census

/-! Exact arithmetic and finite-field bridge for the mixed certificates. -/
@[expose] public section
namespace FR09.Cross

theorem of_input (v : Input) (h : v.readyOK) {p e q f : ℕ}
    (hp : Census.pp p e v.m) (hq : Census.pp q f v.n)
    (hsize : 1 < v.m ∧ 1 < v.n ∧ v.m*v.n ≤ 1000000 ∧
      v.m%2 = 1 ∧ v.n%2 = 1 ∧ (v.m%4 = 3 ∨ v.n%4 ≠ 3)) :
    ExistsETF (v.m*v.n) := by
  obtain ⟨hm,hn,hd,he,hf,ho⟩ := hsize
  obtain ⟨a,b,hab,hz⟩ := solve hd hm hn ho (v.ready h)
  exact frame (Census.pp_sound hp) (Census.pp_sound hq)
    (Nat.odd_iff.mpr he) (Nat.odd_iff.mpr hf) hab hz

def Passed (ds : List ℕ) : Prop := ∀ d ∈ ds, ExistsETF d

theorem join {ds es : List ℕ} (hd : Passed ds) (he : Passed es) :
    Passed (ds ++ es) := by
  intro d h
  exact (List.mem_append.mp h).elim (hd d) (he d)

end FR09.Cross
