module
public import SP03.TriangleTransfer

/-! The remaining conics on a linear slice. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


variable {R T : Type} [Field R]

structure Form (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R

def Form.eval (F : Form R) (u v z : R) :=
  F.a*u^2 + F.b*(u*v) + F.c*v^2 + F.d*(u*z) + F.e*(v*z) + F.f*z^2

def extract (F : R → R → R → R) : Form R :=
  ⟨F 1 0 0,F 1 1 0 - F 1 0 0 - F 0 1 0,F 0 1 0,F 1 0 1 - F 1 0 0 - F 0 0 1,
    F 0 1 1 - F 0 1 0 - F 0 0 1,F 0 0 1⟩

def Lin (P : R → R → R → R) := ∀ u v z, P u v z = P 1 0 0*u + P 0 1 0*v + P 0 0 1*z
def Quad (P : R → R → R → R) := ∀ u v z, P u v z = (extract P).eval u v z

variable {P Q : R → R → R → R}
theorem Quad.add (h : Quad P) (k : Quad Q) : Quad (fun u v z => P u v z+Q u v z) := by
  intro u v z
  dsimp only
  rw [h u v z,k u v z]
  simp only [Form.eval,extract]; ring
theorem Quad.sub (h : Quad P) (k : Quad Q) : Quad (fun u v z => P u v z-Q u v z) := by
  intro u v z
  dsimp only
  rw [h u v z,k u v z]
  simp only [Form.eval,extract]; ring
theorem Quad.smul (h : Quad P) (c : R) : Quad (fun u v z => c*P u v z) := by
  intro u v z
  dsimp only
  rw [h u v z]
  simp only [Form.eval,extract]; ring
theorem Quad.sum {α : Type} [Fintype α] {P : α → R → R → R → R}
    (h : ∀ i, Quad (P i)) : Quad (fun u v z => ∑ i,P i u v z) := by
  intro u v z
  dsimp only
  rw [Finset.sum_congr rfl (fun i _ => h i u v z)]
  simp only [Form.eval,extract,Finset.sum_add_distrib,Finset.sum_sub_distrib,sub_mul,Finset.sum_mul]
theorem Lin.sub (h : Lin P) (k : Lin Q) : Lin (fun u v z => P u v z-Q u v z) := by
  intro u v z; dsimp only; rw [h u v z,k u v z]; ring
theorem Lin.prod (h : Lin P) (k : Lin Q) : Quad (fun u v z => P u v z*Q u v z) := by
  intro u v z; dsimp only; rw [h u v z,k u v z]
  simp only [Form.eval,extract]
  rw [h 1 1 0,h 1 0 1,h 0 1 1,k 1 1 0,k 1 0 1,k 0 1 1]; ring

abbrev Sq (T R : Type) := Matrix (Z T) (Z T) R
variable [Fintype T]
def solution (H : Chart T) (f : Data R) (L : Sq T R) (u v z : R) :=
  L *ᵥ rhs H f u v z

def conic (H : Chart T) (f : Data R) (L : Sq T R) (q : B) (u v z : R) :=
  quad H f q (solution H f L u v z) z

omit [Fintype T] in
theorem rhs_lin (H : Chart T) (f : Data R) (i : Z T) : Lin (fun u v z => rhs H f u v z i) := by
  intro u v z
  unfold rhs
  cases H.row i
  · simp only [Sum.elim_inl]; split <;> ring
  · simp only [Sum.elim_inr,line,Pi.zero_apply,mul_zero,ite_self,Finset.sum_const_zero]
    unfold lin front; split_ifs <;> ring

theorem sol_lin (H : Chart T) (f : Data R) (L : Sq T R) (i : Z T) :
    Lin (fun u v z => solution H f L u v z i) := by
  intro u v z
  simp only [solution,Matrix.mulVec,dotProduct,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have t := rhs_lin H f j u v z
  dsimp only at t
  rw [t]; ring

theorem conic_quad (H : Chart T) (f : Data R) (L : Sq T R) (q : B) :
    Quad (conic H f L q) := by
  have g := sol_lin H f L
  have c (a : R) : Lin (fun _ _ z => a*z) := by intro u v z; ring
  have z : Lin (fun _ _ z : R => z) := by intro u v z; ring
  unfold conic quad neutral
  apply Quad.add
  · unfold diagTerm
    by_cases n : q=0
    · simp only [n,ite_true]
      exact ((g _).prod (g _)).sub (z.prod z)
    · simp only [n,ite_false]
      exact (((c _).sub (g _)).prod (g _)).sub (((c _).sub (g _)).prod (g _))
  · apply Quad.sum
    intro a
    apply Quad.add <;> apply Quad.smul <;> apply Quad.smul <;> exact (g _).prod (g _)

variable {s : Place} {f : Data ℂ} {g : Data K} {L : Sq T ℂ} {M : Sq T K}
theorem transport (h : Fits s f g) (m : Match s L M) (H : Chart T) (q : B)
    {u v z : ℂ} {a b c : K} (i : At s u a) (j : At s v b) (k : At s z c) :
    At s (conic H f L q u v z) (conic H g M q a b c) :=
  h.quad H q (m.apply (h.rhs H i j k)) k

variable [DecidableEq T]
theorem recover_sol {H : Chart T} {f : Data R} {L : Sq T R} {y : Z T → R} {z : R}
    (w : L * mat H f=1) (h : linSys H f y z) :
    solution H f L (y (.inl (key 0))) (y (.inl (key 1))) z=y := by
  rw [solution,← system h,mulVec_mulVec,w,one_mulVec]

end SP03.Triple.Triangle
