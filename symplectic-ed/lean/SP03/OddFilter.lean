module
public import SP03.OddDegree

/-! Odd words and equation multiples. The two spaces have separate degree cutoffs. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open MvPolynomial Window Submodule
namespace Signs
variable {m d h : ℕ} {U : ComplexMat m} (u : Signs U)

abbrev V (m : ℕ) := PrimeFiber.Pol m ℂ
abbrev Spc (m : ℕ) := Space (Entry m) ℂ
def minusSpace : Spc m := (u.subst.toLinearMap + LinearMap.id).ker
theorem negative (x : V m) : x ∈ u.minusSpace ↔ u.subst x= -x := by
  rw [minusSpace,LinearMap.mem_ker]
  exact eq_neg_iff_add_eq_zero.symm

def wordSpace (d : ℕ) : Spc m := words (Entry m) ℂ d ⊓ u.minusSpace
def rowSpace (h : ℕ) : Spc m := rows (equations U) h ⊓ u.minusSpace
def gainAt (d h : ℕ) := gain (u.wordSpace d) (u.rowSpace h)

theorem word_le : Monotone u.wordSpace := fun _ _ b => inf_le_inf (increasing _ b) le_rfl
theorem row_le : Monotone u.rowSpace := fun _ _ b => inf_le_inf (increasing _ b) le_rfl

instance wordFinite (n : ℕ) : Module.Finite ℂ (u.wordSpace n) :=
  Module.Finite.iff_fg.mpr ((fg_words n).of_le inf_le_left)
instance rowFinite (n : ℕ) : Module.Finite ℂ (u.rowSpace n) :=
  Module.Finite.iff_fg.mpr ((fg_rows n).of_le inf_le_left)

theorem subX (i : Entry m) : u.subst (X i)=X i ∨ u.subst (X i)= -X i := by
  have e : u.subst (X i) = algebraMap ℂ (V m) (u.s i.1*u.s i.2) * X i := by
    rw [subst,aeval_X,PrimeFiber.entries,entry,generic,of_apply,map_mul]
    ring
  have t : (u.s i.1*u.s i.2)^2=1 := by
    rw [mul_pow,pow_two,pow_two,u.sq,u.sq,one_mul]
  rcases sq_eq_one_iff.mp t with v|v
  · left; rw [e,v,map_one,one_mul]
  · right; rw [e,v,map_neg,map_one,neg_one_mul]

abbrev Neg := {i : Entry m // u.subst (X i) = -X i}
def delta : V m →ₗ[ℂ] V m := LinearMap.id - u.subst.toLinearMap
theorem diff (x : V m) : u.delta x=x-u.subst x := rfl

theorem changing (n : ℕ) :
    words (Entry m) ℂ n ≤ (words (Entry m) ℂ n).comap u.subst.toLinearMap := by
  induction n with
  | zero =>
    apply Submodule.span_le.mpr
    rintro x (rfl : x = 1)
    change u.subst 1 ∈ words (Entry m) ℂ 0
    rw [map_one]; exact one_word _
  | succ n ih =>
    apply grow_le
    · exact ih.trans (comap_mono (increasing _ (Nat.le_succ _)))
    intro i x a
    have h : u.subst x ∈ words (Entry m) ℂ n := ih a
    change u.subst (X i*x) ∈ words (Entry m) ℂ (n+1)
    rcases u.subX i with t|t
    · rw [map_mul,t]; exact times h i
    rw [map_mul,t,neg_mul]
    exact Submodule.neg_mem _ (times h i)

theorem delta_in {x : V m} (k : x ∈ words (Entry m) ℂ d) : u.delta x ∈ u.wordSpace d := by
  refine ⟨Submodule.sub_mem _ k (u.changing _ k),(u.negative _).mpr ?_⟩
  rw [diff,map_sub,subst2,neg_sub]

theorem row_dis {B : Spc m} (t : B ≤ u.minusSpace) (g : Disjoint B (u.rowSpace h)) :
    Disjoint B (rows (equations U) h) :=
  Submodule.disjoint_def.mpr fun x b z => Submodule.disjoint_def.mp g x b ⟨z,t b⟩


end Signs

end SP03.Odd
