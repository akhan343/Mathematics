module
public import RA18.FourthBernCore
@[expose] public section
/-! Disjunctive Bernstein tests on a shared subdivision. -/
noncomputable section
namespace RA18.Fourth.Spin.Cell
open Bern

abbrev Pack := Fin 7 → Grid

def Pass (A : Pack) (x p l : ℝ) := ∀ i, 0 < eval (A i) x p l

def Choose (A D : Pack) := ∀ x p l : ℝ,
  0 ≤ x → x ≤ 1 → 0 ≤ p → p ≤ 1 → 0 ≤ l → l ≤ 1 → Pass A x p l ∨ Pass D x p l

lemma goodL (A D : Pack) (h : ∀ i j k r, 0 < A i j k r) : Choose A D := by
  intro x p l hx hx' hp hp' hl hl'
  exact Or.inl fun i => good_pos (A i) (h i) x p l hx hx' hp hp' hl hl'

lemma goodR (A D : Pack) (h : ∀ i j k r, 0 < D i j k r) : Choose A D := by
  intro x p l hx hx' hp hp' hl hl'
  exact Or.inr fun i => good_pos (D i) (h i) x p l hx hx' hp hp' hl hl'

lemma forkZ (A D : Pack) (hl : Choose (lZ ∘ A) (lZ ∘ D))
    (hr : Choose (rZ ∘ A) (rZ ∘ D)) : Choose A D := by
  intro x p l hx hx' hp hp' hl₀ hl₁
  by_cases h : 2*l ≤ 1
  · have w := hl x p (2*l) hx hx' hp hp' (by linarith) h
    have t (B : Pack) (hB : Pass (lZ ∘ B) x p (2*l)) : Pass B x p l := by
      intro i
      have v := hB i
      simp only [Function.comp_apply,eval,lZ,left_eval,B_const] at v
      exact pos_of_mul_pos_right v (by norm_num)
    exact w.imp (t A) (t D)
  · have w := hr x p (2*l-1) hx hx' hp hp' (by linarith) (by linarith)
    have t (B : Pack) (hB : Pass (rZ ∘ B) x p (2*l-1)) : Pass B x p l := by
      intro i
      have v := hB i
      simp only [Function.comp_apply,eval,rZ,right_eval,B_const] at v
      exact pos_of_mul_pos_right v (by norm_num)
    exact w.imp (t A) (t D)

lemma swapYZ (A D : Pack) (h : Choose (swapY ∘ A) (swapY ∘ D)) : Choose A D := by
  intro x p l hx hx' hp hp' hl hl'
  have t (G : Pack) (hg : Pass (swapY ∘ G) x l p) : Pass G x p l := by
    intro i
    apply (hg i).trans_eq
    unfold eval
    simp only [Function.comp_apply,swapY]
    congr 1
    funext j
    exact B_swap (fun k r => G i j r k) l p
  exact (h x l p hx hx' hl hl' hp hp').imp (t A) (t D)

lemma swap12 (A D : Pack) (h : Choose (swapXY ∘ A) (swapXY ∘ D)) : Choose A D := by
  intro x p l hx hx' hp hp' hl hl'
  have t (G : Pack) (hg : Pass (swapXY ∘ G) p x l) : Pass G x p l := by
    intro i
    apply (hg i).trans_eq
    exact B_swap (fun j k => B l fun r => G i k j r) p x
  exact (h p x l hp hp' hx hx' hl hl').imp (t A) (t D)

lemma swap13 (A D : Pack) (h : Choose (swapX ∘ A) (swapX ∘ D)) : Choose A D :=
  swap12 _ _ (swapYZ _ _ (swap12 _ _ h))

lemma forkX (A D : Pack) (hl : Choose (lX ∘ A) (lX ∘ D))
    (hr : Choose (rX ∘ A) (rX ∘ D)) : Choose A D :=
  swap13 _ _ (forkZ _ _ (swap13 _ _ hl) (swap13 _ _ hr))

lemma forkY (A D : Pack) (hl : Choose (lY ∘ A) (lY ∘ D))
    (hr : Choose (rY ∘ A) (rY ∘ D)) : Choose A D :=
  swapYZ _ _ (forkZ _ _ (swapYZ _ _ hl) (swapYZ _ _ hr))

lemma affine (u v n : ℝ) (hu : 0 < u) (hv : 0 < v) (hn : 0 ≤ n) (hn' : n ≤ 1) :
    0 < (1-n)*u + n*v := by
  rcases hn.eq_or_lt with rfl | hn
  · simpa using hu
  have ht := sub_nonneg.mpr hn'
  positivity

lemma quadratic (u v w n : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hn : 0 ≤ n) (hn' : n ≤ 1) :
    0 < (1-n)^2*u + n*(1-n)*v + n^2*w := by
  rcases hn.eq_or_lt with rfl | hn
  · simpa using hu
  have ht := sub_nonneg.mpr hn'
  positivity

end RA18.Fourth.Spin.Cell

