module
public import Mathlib
@[expose] public section
/-! Three-variable Bernstein certificates of degree at most six per variable.
Coefficients include the binomial factors. All child grids use integers. -/
noncomputable section
namespace RA18.Fourth.Bern

abbrev Grid := Fin 7 → Fin 7 → Fin 7 → ℤ

def B (x : ℝ) (f : Fin 7 → ℝ) :=
  (1-x)^6*f 0 + x*(1-x)^5*f 1 + x^2*(1-x)^4*f 2 +
  x^3*(1-x)^3*f 3 + x^4*(1-x)^2*f 4 + x^5*(1-x)*f 5 + x^6*f 6

def eval (A : Grid) (x y z : ℝ) :=
  B x fun i => B y fun j => B z fun k => A i j k

def Good (A : Grid) := ∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
    0 < eval A x y z

lemma posB (f : Fin 7 → ℝ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hf : ∀ i, 0 < f i) : 0 < B x f := by
  unfold B
  rcases hx.eq_or_lt with h|h
  · simp [← h, hf]
  have hy : 0 ≤ 1-x := sub_nonneg.mpr hx'
  have h1 := hf 1
  have h2 := hf 2
  have h3 := hf 3
  have h4 := hf 4
  have h5 := hf 5
  have h6 := hf 6
  have h0 := hf 0
  positivity

theorem good_pos (A : Grid) (h : ∀ i j k, 0 < A i j k) : Good A := by
  intro x y z hx hx' hy hy' hz hz'
  exact posB _ _ hx hx' fun i => posB _ _ hy hy' fun j => posB _ _ hz hz'
    fun k => Int.cast_pos.mpr (h i j k)

def left (f : Fin 7 → ℤ) : Fin 7 → ℤ :=
  ![64*f 0, 32*(6*f 0+f 1), 16*(15*f 0+5*f 1+f 2), 8*(20*f 0+10*f 1+4*f 2+f 3),
    4*(15*f 0+10*f 1+6*f 2+3*f 3+f 4), 2*(6*f 0+5*f 1+4*f 2+3*f 3+2*f 4+f 5),
    f 0+f 1+f 2+f 3+f 4+f 5+f 6]

def right (f : Fin 7 → ℤ) : Fin 7 → ℤ :=
  ![f 0+f 1+f 2+f 3+f 4+f 5+f 6, 2*(6*f 6+5*f 5+4*f 4+3*f 3+2*f 2+f 1),
    4*(15*f 6+10*f 5+6*f 4+3*f 3+f 2), 8*(20*f 6+10*f 5+4*f 4+f 3),
    16*(15*f 6+5*f 5+f 4), 32*(6*f 6+f 5), 64*f 6]

def lZ (A : Grid) : Grid := fun i j => left (A i j)
def rZ (A : Grid) : Grid := fun i j => right (A i j)

lemma B_const (a x : ℝ) (f : Fin 7 → ℝ) : B x (fun i => a * f i) = a * B x f := by
  unfold B
  ring

lemma left_eval (f : Fin 7 → ℤ) (x : ℝ) :
    B (2*x) (fun i => (left f i : ℝ)) = 64 * B x (fun i => f i) := by
  simp [B,left]
  ring

lemma right_eval (f : Fin 7 → ℤ) (x : ℝ) :
    B (2*x-1) (fun i => (right f i : ℝ)) = 64 * B x (fun i => f i) := by
  simp [B,right]
  ring

theorem goodZ (A : Grid) (hl : Good (lZ A)) (hr : Good (rZ A)) : Good A := by
  intro x y z hx hx' hy hy' hz hz'
  by_cases h : 2*z ≤ 1
  · have hh := hl x y (2*z) hx hx' hy hy' (by linarith) h
    simp only [eval,lZ,left_eval,B_const] at hh
    exact pos_of_mul_pos_right hh (by norm_num)
  · have hh := hr x y (2*z-1) hx hx' hy hy' (by linarith) (by linarith)
    simp only [eval,rZ,right_eval,B_const] at hh
    exact pos_of_mul_pos_right hh (by norm_num)

def swapX (A : Grid) : Grid := fun i j k => A k j i
def swapY (A : Grid) : Grid := fun i j k => A i k j

lemma B_eq_sum (f : Fin 7 → ℝ) (x : ℝ) :
    B x f = ∑ i : Fin 7, x^i.val*(1-x)^(6-i.val)*f i := by
  simp [Fin.sum_univ_succ, B]
  ring

lemma B_swap (f : Fin 7 → Fin 7 → ℝ) (x y : ℝ) :
    B x (fun i => B y (f i)) = B y (fun j => B x (fun i => f i j)) := by
  -- Scalar factors commute, so no expansion of powers is needed.
  simp only [B_eq_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem goodYswap (A : Grid) (ha : Good (swapY A)) : Good A := by
  intro x y z hx hx' hy hy' hz hz'
  have h := ha x z y hx hx' hz hz' hy hy'
  unfold eval
  apply h.trans_eq
  unfold eval swapY
  congr 1
  funext i
  exact B_swap (fun k j => A i j k) z y

def swapXY (A : Grid) : Grid := fun i j k => A j i k

theorem goodXYswap (A : Grid) (ha : Good (swapXY A)) : Good A := by
  intro x y z hx hx' hy hy' hz hz'
  have h := ha y x z hy hy' hx hx' hz hz'
  apply h.trans_eq
  exact B_swap (fun j i => B z fun k => A i j k) y x

theorem goodXswap (A : Grid) (ha : Good (swapX A)) : Good A :=
  goodXYswap _ (goodYswap _ (goodXYswap _ ha))

def lX (A : Grid) : Grid := swapX (lZ (swapX A))
def rX (A : Grid) : Grid := swapX (rZ (swapX A))
def lY (A : Grid) : Grid := swapY (lZ (swapY A))
def rY (A : Grid) : Grid := swapY (rZ (swapY A))

theorem goodX (A : Grid) (hl : Good (lX A)) (hr : Good (rX A)) : Good A :=
  goodXswap _ (goodZ _ (goodXswap _ hl) (goodXswap _ hr))

theorem goodY (A : Grid) (hl : Good (lY A)) (hr : Good (rY A)) : Good A :=
  goodYswap _ (goodZ _ (goodYswap _ hl) (goodYswap _ hr))

end RA18.Fourth.Bern
