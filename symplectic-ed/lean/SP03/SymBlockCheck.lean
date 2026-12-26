module
public import SP03.SymHiddenMinors

/-! Square blocks for cubic commutations. The right inverses and
the coverage of the supplied column codes are independent checks. -/
@[expose] public section
namespace SP03.SymBoundary.Tail.Cubic
open SymHidden

structure Block where
  n : ℕ
  columns : Array ℕ
  sources : Array ℕ
  coeff : Array ℕ
  inverse : Array ℕ

def Block.valid (b : Block) := check b.n b.coeff b.inverse

def Routed (blocks : ℕ → Block) (slots routes : Array ℕ) :=
  all 643 fun t =>
    let r := row routes t
    let b := blocks (r/128)
    decide (r < 1024) && decide (r%128 < b.n) &&
    (row b.columns (r%128) == row slots t)

theorem routed {blocks : ℕ → Block} {slots routes : Array ℕ}
    (h : Routed blocks slots routes = true) (t : Fin 643) :
    ∃ i : Fin 8, ∃ j : Fin (blocks i.val).n,
      row (blocks i.val).columns j.val = row slots t.val := by
  have e := each h t.val t.isLt
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  exact ⟨⟨row routes t.val/128,by omega⟩,⟨row routes t.val%128,e.1.2⟩,e.2⟩

end SP03.SymBoundary.Tail.Cubic
end
