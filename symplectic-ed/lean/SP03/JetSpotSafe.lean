module
public import SP03.JetSpotValuation
public import SP03.JetSpotSample

/-! Rational expressions whose denominators are units on two residue discs. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

def UnitAt (s : Place) (x : ℂ) := ∃ z, At s x z ∧ z ≠ 0

def Disc (s : Place) (t : K) (x : ℂ) := At s x t ∨ At s x 2

def Safe (s : Place) (t : K) (f : ℂ → ℂ) :=
  ∃ P Q : Polynomial ℂ, ∀ x, Disc s t x →
    f x * Q.eval x = P.eval x ∧ UnitAt s (Q.eval x)

variable {s : Place} {t : K} {f g : ℂ → ℂ} {x y : ℂ}

theorem UnitAt.mul (h : UnitAt s x) (j : UnitAt s y) : UnitAt s (x*y) := by
  obtain ⟨a,r,u⟩ := h
  obtain ⟨b,v,k⟩ := j
  exact ⟨a*b,r.mul v,mul_ne_zero u k⟩

theorem UnitAt.ne (h : UnitAt s x) : x≠0 := by
  obtain ⟨a,r,u⟩ := h
  exact r.ne u

namespace Safe
open Polynomial

theorem const (x : ℂ) : Safe s t (fun _ => x) :=
  ⟨C x,1,fun _ _ => by simp only [eval_one,eval_C,mul_one]; exact ⟨trivial,1,At.one s,one_ne_zero⟩⟩

theorem id : Safe s t (fun x => x) :=
  ⟨X,1,fun _ _ => by simp only [eval_one,eval_X,mul_one]; exact ⟨trivial,1,At.one s,one_ne_zero⟩⟩

theorem add (h : Safe s t f) (k : Safe s t g) : Safe s t (fun x => f x+g x) := by
  obtain ⟨P,Q,a⟩ := h
  obtain ⟨R,S,b⟩ := k
  refine ⟨P*S+R*Q,Q*S,fun x l => ?_⟩
  rw [eval_add,eval_mul,eval_mul,eval_mul,← (a x l).1,← (b x l).1]
  exact ⟨by ring,(a x l).2.mul (b x l).2⟩

theorem mul (h : Safe s t f) (k : Safe s t g) : Safe s t (fun x => f x*g x) := by
  obtain ⟨P,Q,a⟩ := h
  obtain ⟨R,S,b⟩ := k
  refine ⟨P*R,Q*S,fun x l => ?_⟩
  rw [eval_mul,eval_mul,← (a x l).1,← (b x l).1]
  exact ⟨by ring,(a x l).2.mul (b x l).2⟩

theorem neg (h : Safe s t f) : Safe s t (fun x => -f x) := by
  simpa using (const (-1)).mul h

theorem sub (h : Safe s t f) (k : Safe s t g) : Safe s t (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem inv (h : Safe s t f) (u : ∀ x, Disc s t x → UnitAt s (f x)) :
    Safe s t (fun x => (f x)⁻¹) := by
  obtain ⟨P,Q,a⟩ := h
  refine ⟨Q,P,fun x l => ?_⟩
  rw [← (a x l).1,inv_mul_cancel_left₀ (u x l).ne]
  exact ⟨rfl,(u x l).mul (a x l).2⟩

theorem div (h : Safe s t f) (k : Safe s t g) (u : ∀ x, Disc s t x → UnitAt s (g x)) :
    Safe s t (fun x => f x/g x) := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv u)

theorem sum {α : Type} [Fintype α] {f : ℂ → α → ℂ}
    (h : ∀ i, Safe s t (fun x => f x i)) : Safe s t (fun x => ∑ i, f x i) := by
  classical
  suffices ∀ w : Finset α, Safe s t (fun x => ∑ i ∈ w, f x i) from this _
  intro w
  induction w using Finset.induction_on with
  | empty => simpa using (const (s:=s) (t:=t) 0)
  | insert i w l ih =>
    simp only [Finset.sum_insert l]
    exact (h i).add ih

theorem lift (h : Safe s t f) (w : Full s) (v : At s (f t.val) 0)
    (u : UnitAt s (f (2:K).val)) : ∃ x, At s x t ∧ f x=0 := by
  obtain ⟨P,Q,H⟩ := h
  have l := At.coeff s t
  have j := At.coeff s 2
  obtain ⟨e,y,b,g⟩ := H t.val (.inl l)
  have a : At s (P.eval t.val) 0 := by
    rw [← e]
    simpa using v.mul b
  have m : UnitAt s (P.eval (2:K).val) := by
    rw [← (H _ (.inr j)).1]
    exact u.mul (H _ (.inr j)).2
  obtain ⟨c,r,n⟩ := m
  obtain ⟨x,k,z⟩ := residue_root w l j P a r n
  have t := H _ (.inl k)
  exact ⟨x,k,(mul_eq_zero.mp (t.1.trans z)).resolve_right t.2.ne⟩
end Safe

#print axioms Safe.lift

end SP03.Series.JetSpot
end
