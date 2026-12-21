module
public import SP03.PartialBlocks
public import SP03.Mixed0
public import SP03.Mixed1
public import SP03.Mixed2
public import SP03.Mixed3

/-! Eight coupled solutions for the same block datum and their application
to the generic lower bound. The square roots live in ℂ. -/
@[expose] public section
noncomputable section
namespace SP03
namespace Mixed
open Matrix

def u : ComplexMat 1 := fromBlocks !![1/4] 0 0 !![2]
def v : ComplexMat 1 := fromBlocks !![1/2] 0 0 !![1]

theorem data_block : block u v = U0 := by
  apply Matrix.ext
  intro i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;> rfl

def square : Fin 4 → ℂ := ![-221,-29,-2,-86/25]
def roots : Fin 4 → ℂ → ComplexMat 2 := ![X0,X1,X2,X3]

theorem square_ne (i) : square i ≠ 0 := by fin_cases i <;> norm_num [square]

theorem square_inj : Function.Injective square := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [square] at h

theorem signed_root (i : Fin 4) : ∃ z : Bool → ℂ, Function.Injective z ∧ ∀ t, z t ^ 2 = square i := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (square i) (n:=2) (by decide)
  have nz : w ≠ 0 := by intro h; exact square_ne i (by simp [← hw,h])
  have ne : w ≠ -w := fun e => nz (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp e))
  refine ⟨fun t => if t then w else -w,?_,?_⟩
  · intro t r h
    cases t <;> cases r <;> simp [ne,Ne.symm ne] at h ⊢
  · intro t
    cases t <;> simp [hw]

theorem coupled (i : Fin 4) (s : ℂ) (h : s^2 = square i) :
    critical (block u v) (roots i s) ∧ Function.Injective (linOp (block u v) (roots i s)) := by
  rw [data_block]
  fin_cases i
  · exact ⟨crit0 s h,reg0 s h⟩
  · exact ⟨crit1 s h,reg1 s h⟩
  · exact ⟨crit2 s h,reg2 s h⟩
  · exact ⟨crit3 s h,reg3 s h⟩

def traceEntry (X : ComplexMat 2) : ℂ :=
  X (mergeIdx 1 1 (.inl (.inl 0))) (mergeIdx 1 1 (.inr (.inl 0))) -
  X (mergeIdx 1 1 (.inl (.inl 0))) (mergeIdx 1 1 (.inr (.inr 0)))

theorem read_root (i : Fin 4) (s : ℂ) : traceEntry (roots i s) = s := by
  fin_cases i
  · exact sub_zero _
  · exact sub_zero _
  · exact zero_sub (-s) |>.trans (neg_neg _)
  · exact zero_sub (-s) |>.trans (neg_neg _)

theorem crosses (i : Fin 4) (s : ℂ) (h : s^2 = square i) : Crosses 1 1 (roots i s) := by
  by_contra off
  have no := not_exists.mp off (.inl 0)
  have z : s = 0 := by
    rw [← read_root i s,traceEntry,not_not.mp (not_exists.mp no (.inl 0)),
      not_not.mp (not_exists.mp no (.inr 0)),sub_zero]
  exact square_ne i (by simp [← h,z])

theorem eight :
    ∃ X : Fin 4 × Bool → ComplexMat 2, Function.Injective X ∧
      (∀ i, critical (block u v) (X i)) ∧
      (∀ i, Function.Injective (linOp (block u v) (X i))) ∧ ∀ i, Crosses 1 1 (X i) := by
  choose z iz hz using signed_root
  refine ⟨fun j => roots j.1 (z j.1 j.2),?_,fun j => (coupled _ _ (hz j.1 j.2)).1,
    fun j => (coupled _ _ (hz j.1 j.2)).2,fun j => crosses _ _ (hz j.1 j.2)⟩
  rintro ⟨i,t⟩ ⟨j,r⟩ e
  have h : z i t = z j r := by
    rw [← read_root i (z i t),← read_root j (z j r)]
    exact congrArg traceEntry e
  have q : i = j := square_inj (by rw [← hz i t,← hz j r,h])
  subst j
  exact Prod.ext rfl (iz i h)

end Mixed

theorem rank_two_lower : 24 ≤ edDegree 2 := by
  obtain ⟨X,inj,c,r,s⟩ := Mixed.eight
  have h := extra_blocks Mixed.u Mixed.v X inj c r s
  simpa [rank_one_degree] using h

theorem paired_lower (q r : ℕ) : 24^q * 4^r ≤ edDegree (2*q+r) := by
  have a : 24^q ≤ edDegree (2*q) := by
    induction q with
    | zero => simpa using (degree_bounds 0).1
    | succ q ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (Nat.mul_le_mul ih rank_two_lower).trans (supermultiplicative _ _)
  exact (Nat.mul_le_mul a (power_lower r)).trans (supermultiplicative _ _)

theorem rank_four_paired : 576 ≤ edDegree 4 := paired_lower 2 0

end SP03
end
