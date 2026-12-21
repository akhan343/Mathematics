module
public import SP03.BallScale

/-! A kernel checker for the six scalar bounds and all pairwise separations. -/
@[expose] public section
noncomputable section
namespace SP03.Ball
open Matrix Metric PrimeLift

namespace Tape

def radix : ℕ := 2^80
def center (x : ℕ) := x % 2^98
def width (x : ℕ) := 2^(80-x/2^114%256)
def upper (x : ℕ) := center x+width x

def unpack (x : ℕ) : Scale where
  data := 2^(x/2^98%256)
  inverse := 2^(x/2^106%256)
  radius := 2^(x/2^114%256)
  residual := x/2^122%2^224
  defect := x/2^346%2^160
  rows := x/2^506

def safe (x : ℕ) : Prop :=
  width x*(unpack x).radius=radix ∧ (unpack x).pass 4

def before (u x : ℕ) : Prop := u+width x<center x

instance (s : Scale) (m : ℕ) : Decidable (s.pass m) := by unfold Scale.pass; infer_instance

def check : ℕ → ℕ → List ℕ → Bool
  | l,r,[] => decide (l≤r)
  | l,r,x::xs =>
    decide (l+width x<center x) &&
    decide (width x*(unpack x).radius=radix) &&
    decide ((unpack x).pass 4) &&
    check (upper x) r xs

structure Range (l r n : ℕ) (xs : List ℕ) : Prop where
  size : xs.length=n
  good : ∀ x∈xs, safe x
  lower : ∀ x∈xs, before l x
  higher : ∀ x∈xs, upper x≤r
  order : xs.Pairwise fun x y => before (upper x) y
  ends : l≤r

variable {l k r m n : ℕ} {xs ys : List ℕ}

theorem sound (h : check l r xs=true) : Range l r xs.length xs := by
  induction xs generalizing l with
  | nil =>
    simp only [check,decide_eq_true_eq] at h
    exact ⟨rfl,by simp,by simp,by simp,by simp,h⟩
  | cons x xs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
    have f := ih d
    have p : l≤upper x := by unfold upper;omega
    refine ⟨rfl,?_,?_,?_,List.pairwise_cons.mpr ⟨f.lower,f.order⟩,p.trans f.ends⟩
    · exact List.forall_mem_cons.mpr ⟨⟨b,c⟩,f.good⟩
    · refine List.forall_mem_cons.mpr ⟨a,fun y hy => ?_⟩
      exact lt_of_le_of_lt (Nat.add_le_add_right p _) (f.lower y hy)
    · exact List.forall_mem_cons.mpr ⟨f.ends,f.higher⟩

theorem join (h : Range l k n xs) (g : Range k r m ys) :
    Range l r (n+m) (xs++ys) := by
  refine ⟨by rw [List.length_append,h.size,g.size],?_,?_,?_,?_,h.ends.trans g.ends⟩
  · intro x e
    exact (List.mem_append.mp e).elim (h.good x) (g.good x)
  · intro x e
    rcases List.mem_append.mp e with a|a
    · exact h.lower x a
    exact lt_of_le_of_lt (Nat.add_le_add_right h.ends _) (g.lower x a)
  · intro x e
    exact (List.mem_append.mp e).elim (fun a => (h.higher x a).trans g.ends) (g.higher x)
  · exact List.pairwise_append.mpr ⟨h.order,g.order,fun x e y f =>
      lt_of_le_of_lt (Nat.add_le_add_right (h.higher x e) _) (g.lower y f)⟩

end Tape

end SP03.Ball
end
