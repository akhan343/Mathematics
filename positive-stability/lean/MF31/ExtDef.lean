module

public import MF31.GenReduction

@[expose] public section
namespace MF31.Cube
open Matrix
noncomputable section

def Extends {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) : Prop :=
  ∃ W : ℝ → ℝ → ℝ → ℝ → Matrix ι ι ℝ,
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ => W p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    (∀ a b c, W a b c 0 = a • (1 : Matrix ι ι ℝ) + b • B + c • (B*B)) ∧
    ∀ a b c s, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ s → (0 < a+b+c ∨ 1 ≤ s) →
      a = 0 ∨ b = 0 ∨ c = 0 → IsUnit (W a b c s).det

end
end MF31.Cube
