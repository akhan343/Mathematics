module
public import SP03.TrianglePatterns

/-! A common linear system for the three types of support. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


variable {T : Type} {R : Type} [Field R]

abbrev Z (T : Type) := I ⊕ T
abbrev Line := E × C × E
abbrev Row := B ⊕ Line
structure Chart (T : Type) where
  allow : E → C → Bool
  col : E → C → C → T
  sq : E → C → T × T
  row : Z T → Row

structure Data (R : Type) where
  d : I → R
  c : Xs R
  w : Xs R

structure Fits (s : Place) (f : Data ℂ) (g : Data K) : Prop where
  left : f.d=s.d
  right : g.d=sample
  factor : ∀ i a, At s (f.c i a) (g.c i a)
  weight : ∀ i a, At s (f.w i a) (g.w i a)

def line (H : Chart T) (f : Data R) (m : Line) (y : Z T → R) (z : R) :=
  let e := m.1
  let a := m.2.1
  let q := m.2.2
  f.c e a * lin f.d (fun i => y (.inl i)) z e a q +
    ∑ b, if H.allow (l e) b then
      coupling f.d e a q b * y (.inr (H.col e a b)) else 0

abbrev key (b : B) : I := .inl (if b=0 then 0 else 1)

def run (H : Chart T) (f : Data R) (r : Row) (y : Z T → R) (z : R) :=
  Sum.elim (fun i => y (.inl (key i))) (fun m => line H f m y z) r

def linSys (H : Chart T) (f : Data R) (y : Z T → R) (z : R) :=
  ∀ i, match H.row i with
    | .inl _ => True
    | .inr m => line H f m y z=0

def squares (H : Chart T) (f : Data R) (y : Z T → R) (e : E) (a : C) :=
  f.w e a * (y (.inr (H.sq e a).1) * y (.inr (H.sq e a).2))

def quad (H : Chart T) (f : Data R) (q : B) (y : Z T → R) (z : R) :=
  neutral f.d (fun i => y (.inl i)) z (squares H f y) 0 q

structure Valid (H : Chart T) (f : Data R) (y : Z T → R) : Prop where
  lin : linSys H f y 1
  conic : ∀ q, quad H f q y 1 = 0

variable [DecidableEq T]

def unitV (j : Z T) (i : Z T) : R := if j=i then 1 else 0
def mat (H : Chart T) (f : Data R) : Matrix (Z T) (Z T) R :=
  of fun i j => run H f (H.row i) (unitV j) 0

def rhs (H : Chart T) (f : Data R) (s t z : R) (i : Z T) :=
  Sum.elim (fun b => if b=0 then s else t) (fun m => -line H f m 0 z) (H.row i)

variable [Fintype T]

theorem expand (H : Chart T) (f : Data R) (y : Z T → R) (i : Row) :
    (∑ j, run H f i (unitV j) 0*y j) = run H f i y 0 := by
  have proj (a : Z T) : (∑ j, (unitV j a : R)*y j)=y a := by simp [unitV]
  rcases i with b|⟨e,a,q⟩
  · exact proj _
  simp only [run,Sum.elim_inr,line,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  · unfold lin front
    split_ifs <;> simp only [mul_assoc,mul_left_comm (unitV _ _) (coeff _ _ _ _),sub_mul,add_mul,zero_mul,mul_zero,Finset.sum_const_zero,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,proj] <;>
      ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    split
    · rw [← proj (.inr _)]
      simp only [mul_assoc,Finset.mul_sum]
    · simp

omit [DecidableEq T] [Fintype T] in
theorem shift (H : Chart T) (f : Data R) (y : Z T → R) (z : R) (m : Line) :
    line H f m y z=line H f m y 0 + line H f m 0 z := by
  simp only [line,Pi.zero_apply,mul_zero,ite_self,Finset.sum_const_zero]
  unfold lin front
  split_ifs <;> ring

theorem system {H : Chart T} {f : Data R} {y : Z T → R} {z : R} (v : linSys H f y z) :
    mat H f *ᵥ y = rhs H f (y (.inl (key 0))) (y (.inl (key 1))) z := by
  funext i
  simp only [mat,Matrix.mulVec,dotProduct,of_apply,expand,rhs]
  specialize v i
  cases p : H.row i with
  | inl b => rcases bits b with rfl|rfl <;> rfl
  | inr m =>
    rw [p] at v
    exact eq_neg_of_add_eq_zero_left ((shift H f y z m).symm.trans v)

end SP03.Triple.Triangle
