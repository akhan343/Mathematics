module
public import SP03.OddFilter

/-! A space carrying multiplication by a sign-changing variable via its pair products. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open MvPolynomial Window Submodule
namespace Signs
variable {m d h : ℕ} {U : ComplexMat m} (u : Signs U)

end Signs

namespace Guard
variable {ι B : Type} [AddCommGroup B] [Module ℂ B]

/-- The first coordinate stands for the odd part of a polynomial. The second records
the odd parts after each of the odd linear generators has been applied once. -/
def states (M : ι → ι → Module.End ℂ B) : Submodule ℂ (B × (ι → B)) where
  carrier := {x | ∀ i j k, M i k (x.2 j)=M j k (x.2 i)}
  zero_mem' := by intro i j k; exact (map_zero _).trans (map_zero _).symm
  add_mem' := by
    intro x y hx hy i j k
    exact (map_add (M i k) (x.2 j) (y.2 j)).trans
      ((congrArg₂ (· + ·) (hx i j k) (hy i j k)).trans (map_add _ _ _).symm)
  smul_mem' := by
    intro c x hx i j k
    exact (map_smul (M i k) c (x.2 j)).trans
      ((congrArg (c • ·) (hx i j k)).trans (map_smul _ _ _).symm)

variable {M : ι → ι → Module.End ℂ B}

def swapOp (q : ∀ i j k l x, M i k (M j l x) = M j k (M i l x)) (i : ι) :
    Module.End ℂ (states M) where
  toFun x := ⟨(x.val.2 i, fun j => M j i x.val.1),fun a b c => q a b c i _⟩
  map_add' x y := by
    apply Subtype.ext; refine Prod.ext rfl (funext fun j => map_add (M j i) _ _)
  map_smul' a x := by
    apply Subtype.ext; refine Prod.ext rfl (funext fun j => map_smul (M j i) a _)

def keepOp (N : Module.End ℂ B) (q : ∀ i j x, M i j (N x)=N (M i j x)) :
    Module.End ℂ (states M) where
  toFun x := ⟨(N x.val.1, fun j => N (x.val.2 j)),fun i j k =>
    (q i k _).trans ((congrArg N (x.property i j k)).trans (q j k _).symm)⟩
  map_add' x y := by
    apply Subtype.ext; exact Prod.ext (map_add N _ _) (funext fun _ => map_add N _ _)
  map_smul' a x := by
    apply Subtype.ext; exact Prod.ext (map_smul N _ _) (funext fun _ => map_smul N _ _)

theorem swap_swap (q : ∀ i j k l x, M i k (M j l x) = M j k (M i l x))
    (s : ∀ i j, M i j=M j i) (i j : ι) : Commute (swapOp q i) (swapOp q j) := by
  change swapOp q i * swapOp q j=swapOp q j * swapOp q i
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  refine Prod.ext (LinearMap.congr_fun (s i j) x.val.1) (funext fun k => ?_)
  change M k i (x.val.2 j)=M k j (x.val.2 i)
  rw [s k i,s k j]
  exact x.property i j k

theorem swap_keep (q : ∀ i j k l x, M i k (M j l x) = M j k (M i l x)) (i : ι)
    (N : Module.End ℂ B) (g : ∀ i j x, M i j (N x)=N (M i j x)) :
    Commute (swapOp q i) (keepOp N g) := by
  change swapOp q i * keepOp N g=keepOp N g * swapOp q i
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact Prod.ext rfl (funext fun j => g j i _)

theorem keep_keep (N P : Module.End ℂ B)
    (a : ∀ i j x, M i j (N x)=N (M i j x)) (b : ∀ i j x, M i j (P x)=P (M i j x))
    (h : ∀ x, N (P x)=P (N x)) : Commute (keepOp N a) (keepOp P b) := by
  change keepOp N a * keepOp P b=keepOp P b * keepOp N a
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact Prod.ext (h _) (funext fun _ => h _)

end Guard

namespace Signs

end Signs

end SP03.Odd
