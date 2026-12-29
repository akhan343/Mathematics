module
public import FR09.Bits

/-! Bordering a conference core of either symmetry type. -/
@[expose] public section
noncomputable section
namespace FR09.Bits
open Matrix Finset
variable {n : ℕ}

def bordered (W : Matrix (Fin n) (Fin n) ℂ) : Matrix (Option (Fin n)) (Option (Fin n)) ℂ :=
  Matrix.of fun i j => match i,j with
  | none,none => 0
  | some x,some y => W x y
  | _,_ => 1

theorem full {W : Matrix (Fin n) (Fin n) ℂ} (hh : Wᴴ = W)
    (hd : ∀ i, W i i = 0) (hf : ∀ i j, i ≠ j → ‖W i j‖ = 1)
    (hr : W * allOne (Fin n) = 0)
    (hs : W * W = (n:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - allOne (Fin n)) :
    Conference (bordered W) where
  herm := by
    ext i j
    rw [conjTranspose_apply]
    cases i <;> cases j <;> simp [bordered]
    rename_i i j
    exact congrFun (congrFun hh i) j
  diag i := by cases i <;> simp [bordered,hd]
  flat i j hij := by
    cases i <;> cases j <;> simp_all only [bordered,of_apply,Option.some.injEq,ne_eq]
    all_goals first | exact norm_one | exact hf _ _ hij | contradiction
  square := by
    have hl : allOne (Fin n) * W = 0 := by
      have h : (allOne (Fin n))ᴴ = allOne (Fin n) := by ext; simp [allOne]
      simpa [hh,h] using congrArg Matrix.conjTranspose hr
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_option]
    cases i with
    | none =>
      cases j with
      | none => simp [bordered]
      | some j =>
        have he := congrFun (congrFun hl j) j
        simpa [bordered,allOne,Matrix.mul_apply] using he
    | some i =>
      cases j with
      | none =>
        have he := congrFun (congrFun hr i) i
        simpa [bordered,allOne,Matrix.mul_apply] using he
      | some j =>
        simp only [bordered,Matrix.of_apply,one_mul,← Matrix.mul_apply,hs,
          Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,Fintype.card_option,Fintype.card_fin,
          allOne,Matrix.one_apply,Option.some.injEq]
        push_cast
        ring

theorem half {w : ℕ → ℕ} {skew : Bool} {d : ℕ} (ht : test n skew w)
    (he : n+1 = 2*d) : ExistsETF d := by
  have hf (i j : Fin n) (hij : i ≠ j) : ‖core n w skew i j‖ = 1 := by
    rcases side ht i j hij with h|h <;> rw [h] <;>
      cases skew <;> simp [phase]
  apply (full (herm ht) (diag ht) hf (rows ht) (square ht)).existsETF (by omega)
  rw [Fintype.card_option,Fintype.card_fin,he]

end FR09.Bits
