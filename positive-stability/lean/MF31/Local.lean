module

public import MF31.Edges
public import Mathlib.Tactic.FinCases

/-! # Local obstructions on four labels -/
@[expose] public section

namespace MF31
noncomputable section
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
abbrev Ix := Fin 4

def edge (A : Mat) (i j : Ix) := A i j * A j i
def cyc (A : Mat) (i j k : Ix) := A i j * A j k * A k i
def Win (A : Mat) (i j k : Ix) := cyc A i k j ≤ cyc A i j k
def Four (i j k l : Ix) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

/-- The matrix data that would be forced by failure of stability. -/
structure Bad (A : Mat) : Prop where
  diag : ∀ i, 0 < A i i
  pair : ∀ i j, i ≠ j → edge A i j < A i i * A j j
  sqdiag : ∀ i, 0 < (A*A) i i
  sqpair : ∀ i j, i ≠ j → edge (A*A) i j < (A*A) i i * (A*A) j j
  tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Win A i j k →
    Triangle (A i i) (A j j) (A k k) (edge A i j) (edge A i k) (edge A j k)
      (cyc A i j k) (cyc A i k j)

variable {A : Mat} {i j k l : Ix}

theorem cyc_rot (A : Mat) (i j k : Ix) : cyc A j k i = cyc A i j k := by
  unfold cyc; ring

theorem Win.rot (h : Win A i j k) : Win A j k i := by
  unfold Win at *
  rwa [cyc_rot A i j k, ← cyc_rot A j i k]

theorem Win.cases (A : Mat) (i j k : Ix) : Win A i j k ∨ Win A i k j :=
  le_total _ _

theorem edge_comm (A : Mat) (i j : Ix) : edge A i j = edge A j i := mul_comm _ _

theorem Four.square (h : Four i j k l) (A : Mat) (x y : Ix) :
    (A*A) x y = A x i*A i y + A x j*A j y + A x k*A k y + A x l*A l y := by
  have hu : ({i,j,k,l} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  rw [Matrix.mul_apply, ← hu]
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, add_assoc]

def cross (A : Mat) (i j k l : Ix) :=
  (A i k*A j l - A i l*A j k)*(A k i*A l j - A k j*A l i)

set_option maxHeartbeats 2000000

theorem Bad.opposite (h : Bad A) (f : Four i j k l) (u : Win A i j k) (v : Win A j i l) :
    edge A i j < 0 := by
  have t := h.tri i j k f.1 f.2.1 f.2.2.2.1 u
  have g := (h.tri j i l (Ne.symm f.1) f.2.2.2.2.1 f.2.2.1 v).flip
  rw [edge_comm A j i] at g
  have hn : edge A i j ≠ 0 := by
    have hh := mul_pos t.pos g.pos
    unfold cyc at hh
    unfold edge
    exact mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul hh.ne'))) (left_ne_zero_of_mul (left_ne_zero_of_mul
        (right_ne_zero_of_mul hh.ne')))
  by_contra! hn'
  have hp := lt_of_le_of_ne hn' (Ne.symm hn)
  have hcross : 0 < cross A i j k l := by
    have ht := t.loss hp
    have hg := g.loss hp
    have hs := h.sqpair i j f.1
    unfold edge at hs
    simp only [f.square A] at hs
    unfold edge cyc at ht hg
    unfold cross
    linarith only [ht,hg,hs,sq_nonneg (A i i*A j j-A i j*A j i)]
  have h1 := t.match_bound g hp
  have h2 := t.flip.match_bound g.flip hp
  have h3 := mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
  have h4 := mul_pos (mul_pos hp (mul_pos t.pos g.pos)) hcross
  unfold edge cyc cross at *
  linarith only [h3,h4]

theorem Bad.same (h : Bad A) (f : Four i j k l)
    (u : Win A i j k) (v : Win A i j l)
    (hr : edge A i k < 0) (hw : edge A j l < 0)
    (hac : A k k ≤ A i i) (hbd : A l l ≤ A j j) : False := by
  have t := h.tri i j k f.1 f.2.1 f.2.2.2.1 u
  have g := h.tri i j l f.1 f.2.2.1 f.2.2.2.2.1 v
  have hD : (A*A) i i ≤ A i i*(A i i+A j j+A l l)+edge A i k := by
    rw [f.square A]
    have h1 := h.pair i j f.1
    have h2 := h.pair i l f.2.2.1
    unfold edge at *
    linarith only [h1,h2]
  have hE : (A*A) j j ≤ A j j*(A j j+A i i+A k k)+edge A j l := by
    rw [f.square A]
    have h1 := h.pair j i f.1.symm
    have h2 := h.pair j k f.2.2.2.1
    unfold edge at *
    linarith only [h1,h2]
  have hu := t.pos
  have hv := g.pos
  unfold cyc at hu hv
  have hij := left_ne_zero_of_mul (left_ne_zero_of_mul hu.ne')
  have hx : (A*A) i j / A i j =
      (A j j + edge A i k * edge A j k / cyc A i j k) +
      (A i i + edge A j l * edge A i l / cyc A i j l) := by
    rw [f.square A]
    unfold edge cyc
    have hk := left_ne_zero_of_mul hu.ne'
    have hl := left_ne_zero_of_mul hv.ne'
    have hk1 := right_ne_zero_of_mul hk
    have hl1 := right_ne_zero_of_mul hl
    have hk2 := right_ne_zero_of_mul hu.ne'
    have hl2 := right_ne_zero_of_mul hv.ne'
    field_simp
    ring
  have hy : (A*A) j i * A i j =
      (A i i + A j j)*edge A i j + cyc A i j k + cyc A i j l := by
    rw [f.square A]; unfold edge cyc; ring
  have z := t.shared g hr hw hac hbd (h.sqdiag i) (h.sqdiag j) hD hE hx hy
  apply (h.sqpair i j f.1).not_ge
  unfold edge
  exact le_of_lt (z.trans_eq (by field_simp))

end
end MF31
