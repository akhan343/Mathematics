module
public import SP03.TriangleConic

/-! A quartic eliminant with a certified nonvanishing denominator. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


variable {R : Type} [Field R]

structure Elim (R : Type) where
  δ : R
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  g : R
  h : R

def reduce (P Q : Form R) : Elim R :=
  ⟨P.b*Q.c-Q.b*P.c,
   P.c*Q.a-Q.c*P.a,P.c*Q.d-Q.c*P.d,P.c*Q.e-Q.c*P.e,P.c*Q.f-Q.c*P.f,
   Q.b*P.a-P.b*Q.a,Q.b*P.d-P.b*Q.d,Q.b*P.e-P.b*Q.e,Q.b*P.f-P.b*Q.f⟩

def Elim.guard (w : Elim R) := w.a*w.c^2+w.b*w.c*w.δ+w.d*w.δ^2

def Elim.ok (w : Elim R) := w.δ ≠ 0 ∧ w.guard ≠ 0
instance [DecidableEq R] (w : Elim R) : Decidable w.ok := by unfold Elim.ok; infer_instance

def Elim.rel (w : Elim R) (u v : R) :=
  (w.δ*u-w.c)*v=w.a*u^2+w.b*u+w.d ∧
  w.δ*v^2=w.e*u^2+w.f*u+w.g*v+w.h

theorem reduced {P Q : Form R} {u v : R}
    (p : P.eval u v 1 = 0) (q : Q.eval u v 1 = 0) :
    (reduce P Q).rel u v := by
  unfold Form.eval at p q
  simp only [Elim.rel,reduce]
  constructor
  · linear_combination Q.c*p-P.c*q
  · linear_combination P.b*q-Q.b*p

namespace Elim
variable {w : Elim R} {u v : R}

theorem no_base (k : w.ok) (j : w.δ*u-w.c=0) : w.a*u^2+w.b*u+w.d≠0 := by
  intro e
  apply k.2
  unfold guard
  rw [← sub_eq_zero.mp j]
  linear_combination w.δ^2*e

theorem same (k : w.ok) {t : R} (a : w.rel u v) (b : w.rel u t) : v=t :=
  mul_left_cancel₀ (show w.δ*u-w.c≠0 from fun e =>
    no_base k e (a.1.symm.trans (by rw [e,zero_mul]))) (a.1.trans b.1.symm)

def pol (w : Elim R) : Polynomial R :=
  let N := Polynomial.C w.a*Polynomial.X^2+Polynomial.C w.b*Polynomial.X+Polynomial.C w.d
  let D := Polynomial.C w.δ*Polynomial.X-Polynomial.C w.c
  Polynomial.C w.δ*N^2 -
    (Polynomial.C w.e*Polynomial.X^2+Polynomial.C w.f*Polynomial.X+Polynomial.C w.h)*D^2 -
    Polynomial.C w.g*N*D

theorem deg (w : Elim R) : w.pol.natDegree ≤ 4 := by unfold pol; dsimp only; compute_degree!

theorem nonzero (k : w.ok) : w.pol ≠ 0 := by
  intro e
  have c : w.δ*(w.c/w.δ)-w.c=0 := by rw [mul_div_cancel₀ _ k.1,sub_self]
  have h : w.pol.eval (w.c/w.δ) = 0 := by rw [e,Polynomial.eval_zero]
  simp only [pol,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,c,zero_pow (by decide : (2:ℕ)≠0),
    mul_zero,sub_zero] at h
  exact mul_ne_zero k.1 (pow_ne_zero _ (no_base k c)) h

theorem root (a : w.rel u v) : w.pol.IsRoot u := by
  simp only [Polynomial.IsRoot,pol,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,← a.1]
  linear_combination (w.δ*u-w.c)^2*a.2

end Elim

structure Same (s : Place) (P : Form ℂ) (p : Form K) : Prop where
  a : At s P.a p.a
  b : At s P.b p.b
  c : At s P.c p.c
  d : At s P.d p.d
  e : At s P.e p.e
  f : At s P.f p.f

theorem transfer_test {s : Place} {P Q : Form ℂ} {p q : Form K}
    (h : Same s P p) (g : Same s Q q) (e : (reduce p q).ok) : (reduce P Q).ok := by
  have D := (h.b.mul g.c).sub (g.b.mul h.c)
  have A := (h.c.mul g.a).sub (g.c.mul h.a)
  have B' := (h.c.mul g.d).sub (g.c.mul h.d)
  have C' := (h.c.mul g.e).sub (g.c.mul h.e)
  have F := (h.c.mul g.f).sub (g.c.mul h.f)
  exact ⟨D.ne e.1,(((A.mul (C'.pow 2)).add ((B'.mul C').mul D)).add (F.mul (D.pow 2))).ne e.2⟩

end SP03.Triple.Triangle
