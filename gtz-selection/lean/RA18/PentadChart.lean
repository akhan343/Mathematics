module
public import RA18.ProjectionSlack
public import RA18.Projector
@[expose] public section

/-! Polynomial identities for the normalized six-label projection test.
The cycle formulas on a proposed point may be replaced by checking these
identities. Reconstruction does not need a nonzero chart Jacobian. -/
namespace RA18.Seven
open Matrix Finset
noncomputable section
abbrev Ix := Fin 6
abbrev Sym := Matrix Ix Ix ℝ

def coupled (G : Sym) (x : Ix → ℝ) (i j : Ix) :=
  ∑ k, x k * G i k * G k j

structure Chart (G : Sym) (x u : Ix → ℝ) (t : ℝ) : Prop where
  symmetric : ∀ i j, G i j = G j i
  unit : ∀ i, G i i = 1
  pos : ∀ i, 0 < x i
  scale : 0 < t
  centered : ∑ i, u i = 0
  upper : ∀ i, x i + u i < t
  lower : 4*t < ∑ i, x i
  pair : ∀ i j, i ≠ j → coupled G x i j = (x i + u i + x j + u j)*G i j
  norm : ∀ i, x i * coupled G x i i = t^2 + x i ^ 2 - u i ^ 2

namespace Chart
variable {G : Sym} {x u : Ix → ℝ} {t : ℝ}

def weights (x u : Ix → ℝ) (t : ℝ) (i : Ix) := (t - x i - u i) / (2*t)
def scales (x : Ix → ℝ) (t : ℝ) (i : Ix) := √(x i / (2*t))
def proj (G : Sym) (x u : Ix → ℝ) (t : ℝ) :=
  diagonal (weights x u t) + diagonal (scales x t) * G * diagonal (scales x t)

lemma wpos (h : Chart G x u t) (i) : 0 < weights x u t i :=
  div_pos (by linarith [h.upper i]) (by linarith [h.scale])

lemma small (h : Chart G x u t) : ∑ i, weights x u t i < 1 := by
  unfold weights
  rw [← sum_div, sum_sub_distrib,sum_sub_distrib,h.centered,sum_const,card_univ,nsmul_eq_mul]
  rw [div_lt_iff₀ (by linarith [h.scale] : 0 < 2*t)]
  norm_num
  linarith [h.lower]

lemma sq_scale (h : Chart G x u t) (i) : scales x t i ^ 2 = x i / (2*t) :=
  Real.sq_sqrt (div_nonneg (h.pos i).le (by linarith [h.scale]))

lemma entry (G : Sym) (x u : Ix → ℝ) (t : ℝ) (i j : Ix) :
    proj G x u t i j = (if i = j then weights x u t i else 0) +
      scales x t i * G i j * scales x t j := by
  simp [proj,diagonal_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]

lemma hermitian (h : Chart G x u t) : (proj G x u t).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply,star_trivial,entry]
  by_cases ij : i = j
  · subst j; rfl
  rw [ite_eq_right ij,ite_eq_right (Ne.symm ij),h.symmetric i j]
  ring

lemma trace_three (h : Chart G x u t) : (proj G x u t).trace = 3 := by
  have eq (i : Ix) : proj G x u t i i = (t-u i)/(2*t) := by
    rw [entry, ite_eq_left rfl, h.unit, mul_one, ← sq, h.sq_scale]
    unfold weights
    ring
  unfold Matrix.trace
  simp only [diag_apply,eq]
  rw [← sum_div,sum_sub_distrib,h.centered,sum_const,card_univ,nsmul_eq_mul]
  norm_num [Ix]
  field_simp [h.scale.ne']
  ring

lemma sq_entry (h : Chart G x u t) (i j : Ix) :
    (proj G x u t * proj G x u t) i j =
      (if i = j then (weights x u t i)^2 else 0) +
      (weights x u t i + weights x u t j) * (scales x t i * G i j * scales x t j) +
      scales x t i * scales x t j * (coupled G x i j / (2*t)) := by
  let d := scales x t
  let D := diagonal d
  let B := D * G * D
  have be (k l) : B k l = d k * G k l * d l := by
    unfold B D; rw [mul_diagonal,diagonal_mul]
  have sqb : (B * B) i j = d i * d j * (coupled G x i j / (2*t)) := by
    rw [Matrix.mul_apply,coupled,sum_div,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [be,be]
    have hk : d k ^ 2 = x k / (2*t) := h.sq_scale k
    rw [show x k * G i k * G k j / (2*t) = d k ^ 2 * G i k * G k j from by rw [hk]; ring]
    ring
  let W := diagonal (weights x u t)
  change ((W+B)*(W+B)) i j = _
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,sqb]
  unfold W
  rw [diagonal_mul,diagonal_mul,mul_diagonal,be,diagonal_apply]
  unfold d
  split <;> ring

theorem idempotent (h : Chart G x u t) : proj G x u t * proj G x u t = proj G x u t := by
  ext i j
  rw [h.sq_entry,entry]
  by_cases ij : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl,h.unit, mul_one, ← sq (scales x t i), h.sq_scale]
    unfold weights
    field_simp [h.scale.ne']
    linarith only [h.norm i]
  rw [ite_eq_right ij,ite_eq_right ij,h.pair i j ij]
  unfold weights
  field_simp [h.scale.ne']
  ring

lemma det_nonpos (G : Sym) (x u : Ix → ℝ) (t : ℝ)
    (hd : ∀ e : Fin 3 ↪ Ix, (G.submatrix e e).det ≤ 0) (e : Fin 3 ↪ Ix) :
    ((proj G x u t - diagonal (weights x u t)).submatrix e e).det ≤ 0 := by
  let D := diagonal (scales x t ∘ e)
  have eq : (proj G x u t - diagonal (weights x u t)).submatrix e e =
      D * G.submatrix e e * D := by
    unfold proj
    rw [add_sub_cancel_left]
    ext i j
    simp [D,mul_diagonal,diagonal_mul]
  rw [eq,det_mul,det_mul, mul_right_comm, ← sq]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hd e)

theorem refutes (h : Chart G x u t) (hd : ∀ e : Fin 3 ↪ Ix, (G.submatrix e e).det ≤ 0) :
    ¬Band 3 ∧ ¬Conjecture := by
  obtain ⟨U,ho,hp⟩ := Projector.factor (r:=3) _ h.hermitian h.idempotent
    (by norm_num; exact h.trace_three)
  have hn : ¬Band 3 := bad_principal U ho (by decide) (by decide) _ h.wpos h.small (by
    rw [hp]; exact det_nonpos G x u t hd)
  exact ⟨hn,fun hall => hn (fun n r hr hnr _ => hall n r hr hnr)⟩

end Chart
end
end RA18.Seven
