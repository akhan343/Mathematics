module
public import SP03.FourSplitSixteen

/-! Finiteness and lower bounds without hypotheses on the rest of the affine fiber. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

abbrev Reg (d : I₄ → ℂ) := {X : M // Good d X}

theorem reg_list (y : Fin n → Reg d) (h : Function.Injective y) : n ≤ edDegree 4 :=
  regular_lower (diagonal d) (fun i => (y i).val) (Subtype.val_injective.comp h)
    (fun i => (y i).property.1)
    (fun i => regular_of_surj (LinearMap.surjective_of_injective (y i).property.2))

instance reg_finite (d : I₄ → ℂ) : Finite (Reg d) := by
  by_contra! h
  let y := Infinite.natEmbedding (Reg d)
  have k := reg_list (fun i : Fin (edDegree 4+1) => y i.val) (y.injective.comp Fin.val_injective)
  omega

theorem reg_bounds (v : AlgebraicIndependent ℚ d) :
    7872 ≤ Nat.card (Reg d) ∧ Nat.card (Reg d) ≤ edDegree 4 := by
  let e := Finite.equivFin (Reg d)
  obtain ⟨x,j,h⟩ := Quartet.lists 4 d v
  let f := fun i => e ⟨x i,h i⟩
  have r : Function.Injective f := fun _ _ k => j (congrArg Subtype.val (e.injective k))
  have z := Fintype.card_le_of_injective _ r
  rw [Fintype.card_fin,Fintype.card_fin] at z
  exact ⟨z,reg_list _ e.symm.injective⟩

def spin (g : Masks) (X : M) := diagonal (sg g) * X * diagonal (sg g)
theorem spin_entry (g : Masks) (X : M) (i j) : spin g X i j=sg g i*X i j*sg g j := by
  rw [spin,mul_diagonal,diagonal_mul]

theorem spin_zero (X : M) : spin 0 X=X := by
  have b (i) : sg 0 i=1 := by
    cases i with | inl j | inr j => fin_cases j <;> simp [sg,Census.sign,bits,Pencil.halfIdx]
  ext i j; rw [spin_entry,b,b,one_mul,mul_one]
theorem spin_add (g h : Masks) (X : M) : spin (g+h) X=spin g (spin h X) := by
  ext i j; simp only [spin_entry,sg_add]; ring
theorem spin_trans (g : Masks) (X : M) : (spin g X)ᵀ = spin g Xᵀ := by
  ext i j; simp only [transpose_apply,spin_entry]; ring

theorem spin_good {X : M} (g : Masks) (a : Good d X) : Good d (spin g X) := by
  have e : act (diagonal (sg g)) (diagonal (sg g)) (diagonal d) = diagonal d := by
    rw [act,diagonal_transpose]
    ext i j; rw [mul_diagonal,diagonal_mul]
    exact (op d g).data i j
  simpa only [spin,act,diagonal_transpose] using preserve (left_rigid g) (left_rigid g) e a

end SP03.Triple.FourSplit
end
