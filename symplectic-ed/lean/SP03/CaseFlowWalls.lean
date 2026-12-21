module
public import SP03.MergeFractions
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Products of jumps for the affine walls in the capacity calculation. -/
@[expose] public section
namespace SP03.CaseFlow
noncomputable section
variable {K α : Type*} [Field K]
set_option maxHeartbeats 1200000

/-- The two factors are the weights on the two sides of the wall. -/
def front (p : List (K × K)) := (p.map Prod.fst).prod
def back (p : List (K × K)) := (p.map Prod.snd).prod

/-- Take each tied wall in turn, keeping the already crossed walls on the far side. -/
def jumps : List (K × K) → K
  | [] => 0
  | (a,b)::p => (a-b)*front p + b*jumps p

theorem jumps_eq (p : List (K × K)) : jumps p = front p - back p := by
  induction p with
  | nil => simp [jumps,front,back]
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    rw [jumps,ih]
    simp only [front,back,List.map_cons,List.prod_cons]
    ring

theorem jumps_perm {p q : List (K × K)} (h : p.Perm q) : jumps p = jumps q := by
  rw [jumps_eq,jumps_eq]
  exact congrArg₂ (· - ·) (h.map Prod.fst).prod_eq (h.map Prod.snd).prod_eq

/-- Sum of the atom at capacity zero and the continuous part in the two chambers. -/
def arc (mass density rate : K) : K × K :=
  (mass-density, mass+density/rate)

theorem free (m b r : K) (h : r ≠ 0) (g : r+1 ≠ 0) :
    ((arc m b r).1 - (arc m b r).2)/(r+1) = -b/r := by
  simp only [arc]
  field_simp
  ring

/-- A square has capacity half the corresponding coordinate. -/
theorem square (p : K) (hp : p ≠ 0) (h : (2:K) ≠ 0) :
    arc 1 2 (2*p) = (-1,1+1/p) := by
  apply Prod.ext
  · simp only [arc]; ring
  · simp only [arc]; field_simp

/-- A two-cycle uses the smaller of its two private coordinates. -/
theorem paired (p q : K) (hp : p ≠ 0) (hq : q ≠ 0) (h : p+q ≠ 0) :
    arc (1+1/p+1/q) (1/p+1/q) (p+q) = ((-1)*(-1),(1+1/p)*(1+1/q)) := by
  apply Prod.ext
  · simp only [arc]; ring
  · simp only [arc]; field_simp; ring

theorem radical (w : K) (h : 1+w ≠ 0) : 1 + 1/(-1-w) = w/(1+w) := by
  rw [show -1-w = -(1+w) by ring]
  field_simp
  ring

/-- The walls include the order constraints on each chain. -/
structure Walls (α K : Type*) [Field K] where
  pair : α → α → List (K × K)
  symm : ∀ i j, back (pair i j) = front (pair j i)

def Walls.wt (f : Walls α K) (i j : α) := front (f.pair i j)

theorem Walls.jump (f : Walls α K) (i j : α) :
    jumps (f.pair i j) = f.wt i j - f.wt j i := by
  rw [jumps_eq,f.symm]; rfl

variable [DecidableEq α]
def join (x y : α) (w : α → α → K) (a b : α) :=
  w a b * (if a=y then w x b else 1) * (if b=y then w a x else 1)

def Walls.fuse (f : Walls α K) (x y : α) : Walls α K where
  pair a b := f.pair a b ++ (if a=y then f.pair x b else []) ++ (if b=y then f.pair a x else [])
  symm a b := by
    have aux (a b : α) : ((f.pair a b).map Prod.snd).prod =
        ((f.pair b a).map Prod.fst).prod := f.symm a b
    by_cases h : a=y <;> by_cases k : b=y <;>
      simp [back,front,h,k,aux,mul_comm,mul_assoc]

theorem Walls.fuse_wt (f : Walls α K) (x y : α) :
    (f.fuse x y).wt = join x y f.wt := by
  funext a b
  by_cases h : a=y <;> by_cases k : b=y <;>
    simp [join,wt,fuse,front,h,k,mul_assoc]

end
end SP03.CaseFlow
