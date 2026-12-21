module
public import SP03.TriangleSoloCount

/-! Normalized triangle products on supports with two or four colours per edge. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


variable {A R : Type} [AddCommGroup A] [Field R]
structure Config (A : Type) [AddCommGroup A] where
  g : A
  lab : E → A → C
  idx : C → A
  row : Z (A × A) → Row
  left : ∀ e i, idx (lab e i)=i
  law : ∀ e i j, lab (l e) i + lab (r e) j = lab e (i+j)
  two : ∀ i : A, i+i=0

namespace Config
variable (H : Config A)

include H in
theorem simp3 (i j : A) : i+(i+j)=j := by rw [← add_assoc,H.two,zero_add]
include H in
theorem simp4 (i j : A) : (i+j)+j=i := by rw [add_assoc,H.two,add_zero]

def which (e : E) (i j : A) : A × A :=
  if e=0 then (i,j) else if e=1 then (i+j+H.g,i) else (j,i+j+H.g)

def chart : Chart (A×A) where
  allow e a := decide (H.lab e (H.idx a)=a)
  col e a b := H.which e (H.idx a+H.g) (H.idx b)
  sq e a := (H.which e (H.idx a) 0,H.which e (H.idx a) H.g)
  row := H.row

abbrev Factors (A R : Type) := E → A → R
def data (d : I → R) (c : Factors A R) : Data R where
  d := d
  c e a := c e (H.idx a)
  w e a := if H.lab e (H.idx a)=a then (c (l e) 0 * c (r e) (H.idx a+H.g))⁻¹ else 0

theorem fits {s : Place} {c : Factors A ℂ} {w : Factors A K}
    (h : ∀ e i, At s (c e i) (w e i)) (v : ∀ e i, w e i≠0) :
    Fits s (H.data s.d c) (H.data sample w) := by
  refine ⟨rfl,rfl,fun i j => h _ _,?_⟩
  intro i a
  simp only [data]
  split
  · exact ((h _ _).mul (h _ _)).inv (mul_ne_zero (v _ _) (v _ _))
  exact At.zero _

def on (x : Xs ℂ) := ∀ e a, x e a ≠ 0 ↔ H.lab e (H.idx a)=a
def amp (x : Xs ℂ) (e : E) (i : A) := x e (H.lab e i)
def norm (x : Xs ℂ) := H.amp x 0 0 * H.amp x 0 H.g
def tri (x : Xs ℂ) (t : A × A) :=
  H.amp x 0 t.1 * H.amp x 1 t.2 * H.amp x 2 (t.1+t.2+H.g) / H.norm x
def rule (x : Xs ℂ) (c : Factors A ℂ) := ∀ e i,
  H.amp x e i * H.amp x e (i+H.g) = c e i*H.norm x

variable {H} {c : Factors A ℂ} {x : Xs ℂ}
theorem on.nz (t : H.on x) (e i) : H.amp x e i ≠ 0 := (t _ _).mpr (by rw [H.left])
theorem on.norm (t : H.on x) : H.norm x ≠ 0 := mul_ne_zero (t.nz _ _) (t.nz _ _)
theorem rule.nz (b : H.rule x c) (t : H.on x) (e i) : c e i ≠ 0 :=
  (mul_ne_zero_iff.mp ((b e i) ▸ mul_ne_zero (t.nz e i) (t.nz e (i+H.g)) :
    c e i*H.norm x ≠ 0)).1

theorem cyclic (H : Config A) (x : Xs ℂ) (e : E) (i j : A) :
    H.tri x (H.which e i j) = H.amp x e i*H.amp x (l e) j*H.amp x (r e) (i+j+H.g)/H.norm x := by
  have s : i+j+H.g+i+H.g=j := by
    rw [add_right_comm _ H.g i,H.simp4,add_comm i j,H.simp4]
  have u : j+(i+j+H.g)+H.g=i := by rw [← add_assoc,H.simp4,add_comm i j,H.simp3]
  fin_cases e
  · rfl
  · change H.amp x 0 (i+j+H.g)*H.amp x 1 i*H.amp x 2 (i+j+H.g+i+H.g)/_ =
      H.amp x 1 i*H.amp x 2 j*H.amp x 0 (i+j+H.g)/_
    rw [s]; ring
  · change H.amp x 0 j*H.amp x 1 (i+j+H.g)*H.amp x 2 (j+(i+j+H.g)+H.g)/_ =
      H.amp x 2 i*H.amp x 0 j*H.amp x 1 (i+j+H.g)/_
    rw [u]; ring

theorem sq (t : H.on x) (b : H.rule x c) (d y : D) (e : E) (a : C) :
    squares H.chart (H.data d c) (Sum.elim y (H.tri x)) e a = x e a ^ 2 := by
  simp only [squares,chart,data,Sum.elim_inr]
  split
  next p =>
    let i := H.idx a
    have z : H.amp x e i=x e a := congrArg (x e) p
    rw [← z,cyclic,cyclic,add_zero,H.simp4]
    have n := t.norm
    have m := b.nz t (l e) 0
    have v := b.nz t (r e) (H.idx a+H.g)
    have g := b (l e) 0
    have h := b (r e) (H.idx a+H.g)
    rw [zero_add] at g
    rw [H.simp4] at h
    dsimp only [i]
    field_simp
    linear_combination
      (H.amp x e (H.idx a))^2 * H.amp x (r e) (H.idx a+H.g) * H.amp x (r e) (H.idx a) * g +
      (H.amp x e (H.idx a))^2 * c (l e) 0 * H.norm x * h
  next p =>
    have n := not_ne_iff.mp (fun g => p ((t e a).mp g))
    rw [n,zero_mul,zero_pow (by decide)]

end Config

end SP03.Triple.Triangle
