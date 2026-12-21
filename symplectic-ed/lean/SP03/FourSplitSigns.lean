module
public import SP03.FourSplitTrace

/-! The effective sign action of order eight and its fixed loci. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

abbrev Masks := ZMod 2 × ZMod 2 × ZMod 2
def bits (g : Masks) : Label := ![0,g.1,g.2.1,g.2.2]
def sg (g : Masks) (i : I₄) := Census.sign (bits g (Pencil.halfIdx i))
def op (d : I₄ → ℂ) (g : Masks) : SP03.Odd.Signs (diagonal d) where
  s := sg g
  sq i := sign_square _
  data i j := by
    by_cases h : i=j
    · subst j
      rw [mul_right_comm,show sg g i * sg g i = 1 from sign_square _,one_mul]
    simp [diagonal_apply_ne _ h]
  form i j := by
    cases i <;> cases j <;> simp [std_blocks,sg,Pencil.halfIdx,Matrix.one_apply] <;>
      split <;> simp_all [sign_square]

theorem agrees (g : Masks) (X : M) :
    (op d g).act X = X ↔ locus (bits g) X := by
  have eq (a b : ZMod 2) (x : ℂ) : Census.sign a * x * Census.sign b=x ↔ (a ≠ b → x=0) := by
    have h : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide +kernel
    rcases h a with rfl|rfl <;> rcases h b with rfl|rfl <;> simp [Census.sign] <;>
      constructor <;> intro e <;> first | rw [e, neg_zero] | linear_combination -e/2
  constructor
  · intro t i j
    have h := congrArg (fun Y : M => Y i j) t
    simp only [SP03.Odd.Signs.entry] at h
    exact (eq _ _ _).mp h
  · intro t
    ext i j
    simp only [SP03.Odd.Signs.entry]
    exact (eq _ _ _).mpr (t i j)

theorem sg_add (g h : Masks) (i : I₄) : sg (g+h) i = sg g i * sg h i := by
  have t (j : Fin 4) : bits (g+h) j=bits g j+bits h j := by
    fin_cases j <;> simp [bits]
  rw [sg,t,sign_add]; rfl

end SP03.Triple.FourSplit
end
