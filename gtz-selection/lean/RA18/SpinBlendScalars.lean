module
public import RA18.SpinScalars
public import RA18.SpinBox
@[expose] public section
/-! Two bounds with complementary dependence on the mixed cubic. -/
noncomputable section
namespace RA18.Fourth.Spin.Blend
open Bern Box Cell

def endV (y : ℝ) := 13/4 - 4*y

def delta (x y : ℝ) := y*(3*x^2-6*x*y-5*y^2)

def tilt (s x y : ℝ) := 4*s^3*y*(x-3*y)

def loss (s x y m : ℝ) := tilt s x y + 2*s^2*m*(6*y)

def mainA (s x y m L N : ℝ) :=
  loA s (7/2) 0 x y m L N + s^3*(delta x y - gain x y)

def lowerSlope (s v x y L : ℝ) :=
  slope s (7/2) x y - (v + (endV y + remQ s (7/2) 0 x y L)/(30*v))/3

def heightB (s h x y m L N : ℝ) :=
  upH s h 0 x y m L N + 4/3*h*(endV y-13/4)

def mixH (s w b v t x y m L N : ℝ) :=
  heightB s 0 x y m L N + s^3*delta x y +
    w*(mainA s x y m L N + b*(L-6/5)^2 + t*(lowerSlope s v x y L - b))

def mixQ (s w x y m L N : ℝ) :=
  let a := Relax.Y1 s y m
  let z := Relax.Z1 s x y m - tilt s x y - w*loss s x y m
  x*y*(a^2*N + 2*a*z*L + z^2)

def High (s h x y m L N : ℝ) :=
  0 < heightB s h x y m L N ∧ upQ s h x y m L N < (heightB s h x y m L N)^2

def Mixed (s w b v t x y m L N : ℝ) :=
  0 < mixH s w b v t x y m L N ∧ mixQ s w x y m L N < (mixH s w b v t x y m L N)^2

def Tests (x y m L N : ℝ) :=
  let s : ℝ := 10/11
  (High s 0 x y m L N ∨ High s (11/50) x y m L N) ∧
  (High s 0 x y m L N ∨ ∃ w b v : ℝ, 0 ≤ w ∧ 0 ≤ b ∧ 0 < v ∧
      Mixed s w b v 0 x y m L N ∧ Mixed s w b v (endV y) x y m L N)

abbrev Five := Fin 5 → Grid

def Passed (A : Five) (x p l : ℝ) := ∀ i, 0 < eval (A i) x p l

def Covers (f : ℝ → ℝ → ℝ → Prop) (x p l : Window) := ∀ a b c : ℝ,
  Hit x a → Hit p b → Hit l c → f a b c

lemma close {f : ℝ → ℝ → ℝ → Prop} (h : Covers f whole whole whole) :
    ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 → f a b c := by
  intro a b c ha ha' hb hb' hc hc'
  apply h a b c <;> simp [Hit,whole,Window.val, *]

lemma stepX {f : ℝ → ℝ → ℝ → Prop} {x p l : Window}
    (hl : Covers f (low x) p l) (hr : Covers f (high x) p l) :
    Covers f x p l := by
  intro a b c ha hb hc
  exact (cut ha).elim (fun h => hl _ _ _ h hb hc) (fun h => hr _ _ _ h hb hc)

lemma stepY {f : ℝ → ℝ → ℝ → Prop} {x p l : Window}
    (hl : Covers f x (low p) l) (hr : Covers f x (high p) l) :
    Covers f x p l := by
  intro a b c ha hb hc
  exact (cut hb).elim (fun h => hl _ _ _ ha h hc) (fun h => hr _ _ _ ha h hc)

lemma stepZ {f : ℝ → ℝ → ℝ → Prop} {x p l : Window}
    (hl : Covers f x p (low l)) (hr : Covers f x p (high l)) :
    Covers f x p l := by
  intro a b c ha hb hc
  exact (cut hc).elim (fun h => hl _ _ _ ha hb h) (fun h => hr _ _ _ ha hb h)

lemma terminal {t v w : Map7} {x p l : Window} {A : Five}
    (ht : Maps t x) (hv : Maps v p) (hw : Maps w l)
    (h : ∀ i j k r, 0 < scale t v w (A i) j k r) :
    Covers (Passed A) x p l := by
  intro a b c ha hb hc i
  let R : Pack := fun _ => A i
  have hc' : Box.Cover R R x p l := Box.boxL ht hv hw (fun _ => h i)
  exact ((hc' a b c ha hb hc).elim id id) 0

lemma one {f : ℝ → ℝ → ℝ → Prop} {x p l : Window} {A : Five}
    (valid : ∀ a b c, Passed A a b c → f a b c) (h : Covers (Passed A) x p l) :
    Covers f x p l :=
  fun a b c ha hb hc => valid a b c (h a b c ha hb hc)

lemma two {f : ℝ → ℝ → ℝ → Prop} {x p l : Window} {A D : Five}
    (valid : ∀ a b c, Passed A a b c → Passed D a b c → f a b c)
    (h : Covers (Passed A) x p l) (h' : Covers (Passed D) x p l) :
    Covers f x p l :=
  fun a b c ha hb hc => valid a b c (h a b c ha hb hc) (h' a b c ha hb hc)

def Cube (f : ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (x p l : ℝ) :=
  let L := 3*l
  let m := L*p
  let y := m*(1-x)/6
  ∀ n : ℝ, 0 ≤ n → n ≤ 1 → f x y m L (L^2+(6-L)*(L-m)*n)

def hiTest (x y m L N : ℝ) :=
  High (10/11) 0 x y m L N ∨ High (10/11) (11/50) x y m L N

def loTest (x y m L N : ℝ) :=
  High (10/11) 0 x y m L N ∨ ∃ w b v : ℝ, 0 ≤ w ∧ 0 ≤ b ∧ 0 < v ∧
    Mixed (10/11) w b v 0 x y m L N ∧ Mixed (10/11) w b v (endV y) x y m L N

end RA18.Fourth.Spin.Blend

