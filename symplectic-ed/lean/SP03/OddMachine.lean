module
public import SP03.OddGuard

/-! Two-step reduction and multiplication by invariant linear and quadratic monomials. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open MvPolynomial Window Submodule
namespace Signs
variable {m d h : ℕ} {U : ComplexMat m} (u : Signs U)

structure Token where
  value : V m
  eq : u.subst value=value
  step : ∀ (W : Spc m) (n : ℕ) (x : V m), x ∈ steps W n → value*x ∈ steps W (n+2)

def duo (i j : u.Neg) : u.Token where
  value := X i.val * X j.val
  eq := by rw [map_mul,i.property,j.property,neg_mul_neg]
  step _ _ x g := by rw [mul_assoc]; exact times (times g _) _

def single (i : Entry m) (e : u.subst (X i)=X i) : u.Token where
  value := X i
  eq := e
  step W _ _ g := increasing W (Nat.le_succ _) (times g i)

theorem act_word (w : u.Token) {x : V m} (k : x ∈ u.wordSpace d) :
    w.value*x ∈ u.wordSpace (d+2) := by
  refine ⟨w.step _ _ x k.1,(u.negative _).mpr ?_⟩
  rw [map_mul,w.eq,(u.negative _).mp k.2,mul_neg]

structure Test (B : Spc m) (d h : ℕ) where
  small : B ≤ u.wordSpace d
  reduce : u.wordSpace (d+2) ≤ B ⊔ u.rowSpace h
  proj : V m →ₗ[ℂ] B
  ident : ∀ b : B, proj b.val=b
  zero : ∀ x ∈ rows (equations U) (h+2), proj x=0

variable {u}
namespace Test
variable {B : Spc m} (t : u.Test B d h)

def op (w : u.Token) : Module.End ℂ B :=
  t.proj.comp ((LinearMap.mulLeft ℂ w.value).comp B.subtype)
theorem step (w : u.Token) {x : V m} (hx : x ∈ u.wordSpace (d+2)) :
    t.op w (t.proj x)=t.proj (w.value*x) := by
  obtain ⟨y,b,z,g,rfl⟩ := Submodule.mem_sup.mp (t.reduce hx)
  have e : t.proj y=⟨y,b⟩ := t.ident ⟨y,b⟩
  rw [map_add,e,t.zero z (increasing _ (Nat.le_add_right h 2) g.1),add_zero,mul_add,
    map_add,t.zero _ (w.step _ h _ g.1),add_zero]
  rfl

theorem twice (w v : u.Token) (x : B) :
    t.op w (t.op v x)=t.proj (w.value*v.value*x.val) := by
  change t.op w (t.proj (v.value*x.val))=_
  rw [t.step w (u.act_word v (t.small x.property)),mul_assoc]

theorem commute (w v : u.Token) (x : B) : t.op w (t.op v x)=t.op v (t.op w x) := by
  rw [t.twice,t.twice,mul_comm w.value]

def M (i j : u.Neg) : Module.End ℂ B := t.op (u.duo i j)
theorem sym (i j : u.Neg) : t.M i j=t.M j i := by
  apply LinearMap.ext
  intro x
  change t.proj (X i.val * X j.val * x.val) = t.proj (X j.val * X i.val * x.val)
  rw [mul_comm (X i.val)]

theorem four (i j k l : u.Neg) (x : B) : t.M i k (t.M j l x) = t.M j k (t.M i l x) := by
  rw [M,M,M,M,t.twice,t.twice]
  congr 1
  simp only [duo]
  ring

theorem mix (w : u.Token) (i j : u.Neg) (x : B) : t.M i j (t.op w x)=t.op w (t.M i j x) :=
  t.commute _ _ x

def move (i : Entry m) : Module.End ℂ (Guard.states t.M) := by
  classical
  exact if g : u.subst (X i)=X i then Guard.keepOp (t.op (u.single i g)) (t.mix _)
    else Guard.swapOp t.four ⟨i,(u.subX i).resolve_left g⟩

theorem compatible (i j : Entry m) : Commute (t.move i) (t.move j) := by
  unfold move
  split <;> split
  · exact Guard.keep_keep _ _ _ _ (t.commute _ _)
  · exact (Guard.swap_keep _ _ _ _).symm
  · exact Guard.swap_keep _ _ _ _
  · exact Guard.swap_swap _ t.sym _ _

end Test

end Signs

end SP03.Odd
