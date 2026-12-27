module
public import RA18.SpinCell
@[expose] public section
/-! Change of variables from a dyadic box. -/
noncomputable section
namespace RA18.Fourth.Spin.Box
open Bern Cell

structure Window where
  l : ℕ
  d : ℕ

def whole : Window := ⟨0,1⟩
def low (w : Window) : Window := ⟨2*w.l,2*w.d⟩
def high (w : Window) : Window := ⟨2*w.l+1,2*w.d⟩

def Window.val (w : Window) (x : ℝ) : ℝ := w.d*x - w.l
def Hit (w : Window) (x : ℝ) := 0 ≤ w.val x ∧ w.val x ≤ 1

lemma cut {w : Window} {x : ℝ} (h : Hit w x) : Hit (low w) x ∨ Hit (high w) x := by
  simp [Hit,low,high,Window.val] at h ⊢
  rcases le_total (2*(w.d:ℝ)*x) (2*w.l+1) with e|e
  · left; constructor <;> linarith
  · right; constructor <;> linarith

abbrev Map7 := (Fin 7 → ℤ) → (Fin 7 → ℤ)
def Maps (t : Map7) (w : Window) : Prop := 0 < w.d ∧ ∀ f x,
    B (w.val x) (fun i => (t f i : ℝ)) = (w.d:ℝ)^6 * B x (fun i => f i)

def scale (t v w : Map7) (A : Grid) : Grid := fun i j k =>
  w (fun r => v (fun q => t (fun p => A p q r) i) j) k

def Cover (A D : Pack) (x p l : Window) := ∀ a b c : ℝ,
  Hit x a → Hit p b → Hit l c → Pass A a b c ∨ Pass D a b c

lemma close (A D : Pack) (h : Cover A D whole whole whole) : Choose A D := by
  intro x p l hx hx' hp hp' hl hl'
  apply h x p l <;> simp [Hit,whole,Window.val, *]

lemma forkX {A D : Pack} {x p l : Window}
    (hl : Cover A D (low x) p l) (hr : Cover A D (high x) p l) :
    Cover A D x p l := by
  intro a b c ha hb hc
  exact (cut ha).elim (fun h => hl _ _ _ h hb hc) (fun h => hr _ _ _ h hb hc)

lemma forkY {A D : Pack} {x p l : Window}
    (hl : Cover A D x (low p) l) (hr : Cover A D x (high p) l) :
    Cover A D x p l := by
  intro a b c ha hb hc
  exact (cut hb).elim (fun h => hl _ _ _ ha h hc) (fun h => hr _ _ _ ha h hc)

lemma forkZ {A D : Pack} {x p l : Window}
    (hl : Cover A D x p (low l)) (hr : Cover A D x p (high l)) :
    Cover A D x p l := by
  intro a b c ha hb hc
  exact (cut hc).elim (fun h => hl _ _ _ ha hb h) (fun h => hr _ _ _ ha hb h)

def zMap (t : Map7) (A : Grid) : Grid := fun i j => t (A i j)

private lemma pullZ {t : Map7} {x : Window} (ht : Maps t x)
    (A : Grid) (a b c : ℝ) :
    eval (zMap t A) a b (x.val c) = (x.d:ℝ)^6 * eval A a b c := by
  simp only [eval,zMap,ht.2,B_const]

private lemma swap (A : Grid) (a b c : ℝ) :
    eval (swapY A) a c b = eval A a b c := by
  unfold eval
  congr 1
  funext i
  exact B_swap (fun j k => A i k j) c b

private lemma swap2 (A : Grid) (a b c : ℝ) :
    eval (swapXY A) b a c = eval A a b c :=
  B_swap (fun j k => B c fun r => A k j r) b a

private lemma swap3 (A : Grid) (a b c : ℝ) : eval (swapX A) c b a = eval A a b c :=
  (swap2 (swapY (swapXY A)) b c a).trans ((swap (swapXY A) b a c).trans (swap2 A a b c))

def yMap (t : Map7) (A : Grid) : Grid := swapY (zMap t (swapY A))
def xMap (t : Map7) (A : Grid) : Grid := swapX (zMap t (swapX A))

private lemma pullY {v : Map7} {p : Window} (hv : Maps v p)
    (A : Grid) (a b c : ℝ) :
    eval (yMap v A) a (p.val b) c = (p.d:ℝ)^6 * eval A a b c := by
  rw [yMap,swap,pullZ hv,swap]

private lemma pullX {t : Map7} {x : Window} (ht : Maps t x)
    (A : Grid) (a b c : ℝ) :
    eval (xMap t A) (x.val a) b c = (x.d:ℝ)^6 * eval A a b c := by
  rw [xMap,swap3,pullZ ht,swap3]

private lemma pos {t v w : Map7} {x p l : Window}
    (ht : Maps t x) (hv : Maps v p) (hw : Maps w l)
    {A : Pack} (h : ∀ i j k r, 0 < scale t v w (A i) j k r)
    (a b c : ℝ) (ha : Hit x a) (hb : Hit p b) (hc : Hit l c) :
    Pass A a b c := by
  intro i
  have e := good_pos (zMap w (yMap v (xMap t (A i)))) (h i)
    _ _ _ ha.1 ha.2 hb.1 hb.2 hc.1 hc.2
  rw [pullZ hw,pullY hv,pullX ht] at e
  have hx := ht.1
  have hp := hv.1
  have hl := hw.1
  exact pos_of_mul_pos_right (pos_of_mul_pos_right
    (pos_of_mul_pos_right e (by positivity)) (by positivity)) (by positivity)


lemma boxL {A D : Pack} {t v w : Map7} {x p l : Window}
    (ht : Maps t x) (hv : Maps v p) (hw : Maps w l)
    (h : ∀ i j k r, 0 < scale t v w (A i) j k r) :
    Cover A D x p l := by
  intro a b c ha hb hc
  exact Or.inl (pos ht hv hw h a b c ha hb hc)

lemma boxR {A D : Pack} {t v w : Map7} {x p l : Window}
    (ht : Maps t x) (hv : Maps v p) (hw : Maps w l)
    (h : ∀ i j k r, 0 < scale t v w (D i) j k r) :
    Cover A D x p l := by
  intro a b c ha hb hc
  exact Or.inr (pos ht hv hw h a b c ha hb hc)

end RA18.Fourth.Spin.Box

