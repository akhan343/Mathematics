module
public import SP03.OddMachine

/-! Representation of an odd class and of its first products in a single vector. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open MvPolynomial Window Submodule
namespace Signs
variable {m d h : ℕ} {U : ComplexMat m} (u : Signs U)

variable {u}
namespace Test
variable {B : Spc m} (t : u.Test B d h)

def raw : V m →ₗ[ℂ] B × (u.Neg → B) :=
  (t.proj.comp u.delta).prod (LinearMap.pi fun j =>
    (t.proj.comp u.delta).comp (LinearMap.mulLeft ℂ (X j.val)))

theorem raw_eq (x : V m) :
    t.raw x = (t.proj (u.delta x), fun j : u.Neg => t.proj (u.delta (X j.val*x))) := rfl

theorem act (w : u.Token) {x : V m} (k : x ∈ words (Entry m) ℂ (d+2)) :
    t.op w (t.proj (u.delta x)) = t.proj (u.delta (w.value*x)) := by
  rw [t.step w (u.delta_in k),u.diff,u.diff,map_mul u.subst,w.eq,mul_sub]

theorem ready {x : V m} (k : x ∈ words (Entry m) ℂ (d+1)) :
    t.raw x ∈ Guard.states t.M := by
  intro i j l
  rw [raw_eq,M,M]
  dsimp only
  rw [t.act _ (times k j.val),t.act _ (times k i.val)]
  simp only [duo,mul_assoc]
  rw [mul_left_comm (X l.val) (X j.val),mul_left_comm (X l.val) (X i.val),
      mul_left_comm (X i.val) (X j.val)]

def start : Guard.states t.M := ⟨_,t.ready (one_word _)⟩

theorem next_state (i : Entry m) {x : V m} (k : x ∈ words (Entry m) ℂ (d+1))
    (z : Guard.states t.M) (b : z.val=t.raw x) :
    (t.move i z).val=t.raw (X i*x) := by
  have k' : x ∈ words (Entry m) ℂ (d+2) := increasing _ (Nat.le_succ _) k
  unfold move
  split
  · rename_i g
    change (t.op (u.single i g) z.val.1,fun j => t.op (u.single i g) (z.val.2 j))=_
    rw [b,raw_eq,raw_eq]
    refine Prod.ext (t.act _ k') (funext fun j => ?_)
    dsimp only
    rw [t.act _ (times k j.val)]
    simp only [single,mul_left_comm (X i) (X j.val)]
  · rename_i g
    let l : u.Neg := ⟨i,(u.subX i).resolve_left g⟩
    change (z.val.2 l,fun j => t.M j l z.val.1)=_
    rw [b,raw_eq,raw_eq]
    refine Prod.ext rfl (funext fun j => ?_)
    dsimp only
    rw [M,t.act _ k']
    simp only [duo,l,mul_assoc]

end Test

end Signs

end SP03.Odd
