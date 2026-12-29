import TR05.Results
import TR05.Packing

/-! Full probability conclusions at rank k+2 for separated coordinate centres. -/
noncomputable section
set_option autoImplicit false
open NLA.Statements.TR06
namespace TR05
variable {d k : ℕ} {n : Fin d → ℕ}

/-- Sufficient condition involving just a code of ordinary centres.
Two words differ in at least three coordinates. Each differs from the
collision word in at least five coordinates. -/
theorem packing_lowerBounds (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hg : GenericComplexIdentifiable n (k+2))
    (q : Entry n) (c : Fin k → Entry n)
    (hp : ∀ i j, i ≠ j → 3 ≤ (Finset.univ.filter fun a => c i a ≠ c j a).card)
    (hc : ∀ i, 5 ≤ (Finset.univ.filter fun a => c i a ≠ q a).card) :
    LowerBounds n (k+2) := by
  let j₀ : Fin d := ⟨0,by omega⟩
  exact (Packing.poleChart q c j₀ hd hn (Ordinary.separated c hp) hc).lowerBounds
    (by omega) (fun i => by have := hn i; omega) (by omega) hg

theorem diagonal_lowerBounds (hd : 5 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hk : ∀ j, k+1 ≤ n j) (hg : GenericComplexIdentifiable n (k+2)) :
    LowerBounds n (k+2) := by
  let q : Entry n := fun i => ⟨0,by have := hn i; omega⟩
  let c : Fin k → Entry n := fun a i => ⟨a.val + 1,by have := hk i; omega⟩
  apply packing_lowerBounds (by omega) hn hg q c
  · intro i j hij
    have h (a : Fin d) : c i a ≠ c j a := by
      intro he
      exact hij (Fin.ext (Nat.add_right_cancel (congrArg Fin.val he)))
    simpa [h] using (show 3 ≤ d by omega)
  · intro i
    have h (a : Fin d) : c i a ≠ q a := by
      intro he
      have := congrArg Fin.val he
      simp [c,q] at this
    simpa [h] using hd

theorem rankThree_lowerBounds (hd : 5 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hg : GenericComplexIdentifiable n 3) : LowerBounds n 3 :=
  diagonal_lowerBounds (k := 1) hd hn hn hg

end TR05
