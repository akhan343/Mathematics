module
public import FR09.TwoSystem
import all FR09.Contraction
import all FR09.OrbitAnalysis
import Mathlib.Tactic

/-! Contraction on the eight real equations of a product of two skew cores. -/
@[expose] public section
noncomputable section
namespace FR09.Two
open Orbit (part)

variable {m n : ℕ} {a b : Idx → ℂ} {A B : Dir}

def act (A : Dir) (x : X) (i : Idx) := ∑ l, A i l * x l
def step (a : Idx → ℂ) (A : Dir) (x : X) (i : Idx) := a i * Cert.q (act A x i)

private theorem diff (A : Dir) (x y : X) (i : Idx) :
    act A x i - act A y i = act A (x-y) i := by
  simp [act,mul_sub,Finset.sum_sub_distrib]

private theorem norm_act (h : ∀ i l, |A i l| ≤ 100) (x : X) (i : Idx) :
    |act A x i| ≤ 6400 * ‖x‖ := by
  rw [show (6400:ℝ) = 64*100 by norm_num]
  exact Orbit.row_bound (by norm_num) (by decide : 8 ≤ 64) (A i) (h i) x

private def summand (a : Idx → ℂ) (A : Dir) (x : X) (i j : Idx) : ℂ :=
  step a A x i * star (step a A x j)
private def first (a : Idx → ℂ) (A : Dir) (x : X) (i j : Idx) : ℂ :=
  a i * star (a j) * (2 * Complex.I * (↑(act A x i - act A x j) : ℂ))

private theorem term (ha : ∀ i, ‖a i‖ ≤ 1) (hA : ∀ i l, |A i l| ≤ 100)
    (x y : X) (hx : ‖x‖ ≤ 1 / 10^18) (hy : ‖y‖ ≤ 1 / 10^18) (i j : Idx) :
    ‖summand a A x i j - summand a A y i j - first a A (x-y) i j‖ ≤
      1 / 10^9 * ‖x-y‖ := by
  have hz : ‖a i * star (a j)‖ ≤ 1 := by
    rw [norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans (ha j)
  have ht := Cert.product_secant (act A x i) (act A y i) (act A x j) (act A y j) hz
  have he (z : X) : summand a A z i j =
      a i * star (a j) * (Cert.q (act A z i) * Cert.q (-act A z j)) := by
    rw [summand,step,step,Cert.q_neg,star_mul]
    ring
  rw [he,he,first]
  simp only [diff] at ht
  apply ht.trans
  have bx (l : Idx) : |act A x l| ≤ 6400 * (1/10^18) := (norm_act hA x l).trans (by gcongr)
  have by' (l : Idx) : |act A y l| ≤ 6400 * (1/10^18) := (norm_act hA y l).trans (by gcongr)
  have hd := norm_act hA (x-y)
  have h₁ := mul_le_mul (hd i) (bx i) (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (hd i) (by' i) (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul (hd i) (bx j) (abs_nonneg _) (by positivity)
  have h₄ := mul_le_mul (hd j) (bx j) (abs_nonneg _) (by positivity)
  have h₅ := mul_le_mul (hd j) (by' j) (abs_nonneg _) (by positivity)
  have h₆ := mul_le_mul (hd j) (by' i) (abs_nonneg _) (by positivity)
  linarith [norm_nonneg (x-y)]

private theorem first_eq (m n : ℕ) (a : Idx → ℂ) (A : Dir) (t : Idx) (x : X) :
    (∑ i, ∑ j, (weight m n t i j : ℂ) * first a A x i j) =
    ∑ l, deriv m n a A t l * x l := by
  simp only [first,act,deriv,Finset.sum_mul,← Finset.sum_sub_distrib,Complex.ofReal_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (l : Fin 8) (i : Idx) => ∑ j, (weight m n t i j : ℂ) *
      (a i * star (a j) * (2 * Complex.I * (↑(A i l - A j l) : ℂ))) * x l)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

private theorem wt_bound (hd : (4*m+3)*(4*n+3) ≤ 1000000) (t i j : Idx) :
    (weight m n t i j : ℝ) ≤ 1000000 := by
  have h (p : ℕ) (u v w : Fin 3) : count p u v w ≤ 4*p+3 := by
    unfold count
    split_ifs <;> omega
  exact_mod_cast (Nat.mul_le_mul (h m t.1 i.1 j.1) (h n t.2 i.2 j.2)).trans hd

private def lin (m n : ℕ) (a b : Idx → ℂ) (A B : Dir) (t : Idx) (x : X) :=
  ∑ l, (deriv m n a A t l + deriv m n b B t l) * (x l : ℂ)

private theorem nonlinear (hd : (4*m+3)*(4*n+3) ≤ 1000000) (h : Ready m n a b A B)
    (x y : X) (hx : ‖x‖ ≤ 1 / 10^18) (hy : ‖y‖ ≤ 1 / 10^18) (t : Idx) :
    ‖total m n (step a A x) (step b B x) t - total m n (step a A y) (step b B y) t -
      lin m n a b A B t (x-y)‖ ≤ 1/4 * ‖x-y‖ := by
  have ha (i : Idx) : ‖a i‖ ≤ 1 := by
    by_cases e : i = 0
    · simp [e,h.good.zero]
    exact (h.good.unitA i e).le
  have hb (i : Idx) : ‖b i‖ ≤ 1 := (h.good.unitB i).le
  have hh (i j : Idx) : ‖(weight m n t i j : ℂ) *
        (summand a A x i j + summand b B x i j) -
        (weight m n t i j : ℂ) * (summand a A y i j + summand b B y i j) -
        ((weight m n t i j : ℂ) * first a A (x-y) i j +
        (weight m n t i j : ℂ) * first b B (x-y) i j)‖ ≤ 1/500 * ‖x-y‖ := by
    rw [← mul_add, ← mul_sub, ← mul_sub, add_sub_add_comm, add_sub_add_comm,
        norm_mul, Complex.norm_natCast]
    apply (mul_le_mul (wt_bound hd t i j) (norm_add_le _ _) (norm_nonneg _) (by norm_num)).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add (term ha h.boundA x y hx hy i j)
      (term hb h.boundB x y hx hy i j)) (by norm_num : (0:ℝ) ≤ 1000000)).trans
    exact le_of_eq (by ring)
  unfold total lin
  simp only [add_mul,Finset.sum_add_distrib,← first_eq,← Finset.sum_sub_distrib]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Idx, ∑ _j : Idx, (1:ℝ)/500 * ‖x-y‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum fun j _ => hh i j
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      linarith [norm_nonneg (x-y)]

private theorem approx_id (h : Ready m n a b A B) (i : Fin 8) (x : X) :
    |part (imag i.val) (lin m n a b A B (shift i.val) x) - x i| ≤ 1/4 * ‖x‖ := by
  let v := fun l => deriv m n a A (shift i.val) l + deriv m n b B (shift i.val) l
  let u := fun l => part (imag i.val) (v l) - (if i = l then 1 else 0)
  have hv : part (imag i.val) (∑ l, v l * (x l : ℂ)) =
      ∑ l, part (imag i.val) (v l) * x l := by
    cases h' : imag i.val <;> simp [part, Complex.re_sum, Complex.im_sum]
  change |part (imag i.val) (∑ l, v l * (x l : ℂ)) - x i| ≤ _
  rw [hv]
  have hx : (∑ l, part (imag i.val) (v l) * x l) - x i = ∑ l, u l * x l := by
    simp [u,sub_mul,Finset.sum_sub_distrib,ite_mul]
  rw [hx]
  apply (Orbit.row_bound (by norm_num) (by decide : 8 ≤ 64) u (h.jac i) x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  norm_num

private def eqs (m n : ℕ) (a b : Idx → ℂ) (A B : Dir) (x : X) : X :=
  fun i => part (imag i.val) (total m n (step a A x) (step b B x) (shift i.val))

private theorem secant (hd : (4*m+3)*(4*n+3) ≤ 1000000) (h : Ready m n a b A B)
    (x y : X) (hx : ‖x‖ ≤ 1 / 10^18) (hy : ‖y‖ ≤ 1 / 10^18) :
    ‖eqs m n a b A B x - eqs m n a b A B y - (x-y)‖ ≤ (1/2 : ℝ)*‖x-y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply,Pi.sub_apply,Real.norm_eq_abs]
  have h₁ := (Orbit.part_bound (imag i.val) _).trans (nonlinear hd h x y hx hy (shift i.val))
  rw [Orbit.part_sub,Orbit.part_sub] at h₁
  have h₂ := approx_id h i (x-y)
  rw [← sub_add_sub_cancel _ (part (imag i.val) (lin m n a b A B (shift i.val) (x-y))) _]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

theorem reflected (m n : ℕ) (a b : Idx → ℂ) (t : Idx) :
    total m n a b (opp t) = star (total m n a b t) := by
  have he (r : ℕ) (x y z : Fin 3) : count r (rev x) y z = count r x z y := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
  unfold total
  rw [Finset.sum_comm]
  simp only [star_sum,star_mul,star_add,star_star,star_natCast,weight,opp,he]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem solve (hd : (4*m+3)*(4*n+3) ≤ 1000000) (h : Ready m n a b A B) :
    ∃ u v : Idx → ℂ, Good u v ∧ ∀ t : Idx, t ≠ 0 → total m n u v t = 0 := by
  have hr : ‖eqs m n a b A B 0‖ ≤ (1 / 10^18 : ℝ) / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have ha : step a A 0 = a := by ext; simp [step,act]
    have hb : step b B 0 = b := by ext; simp [step,act]
    unfold eqs
    rw [ha,hb,Real.norm_eq_abs]
    exact (h.res i).trans (by norm_num)
  obtain ⟨x,_,hx⟩ := Cert.zero_of_secant _ (1/10^18) (by positivity) hr (secant hd h)
  let u := step a A x
  let v := step b B x
  refine ⟨u,v,?_,?_⟩
  · constructor
    · simp [u,step,h.good.zero]
    · intro i
      have ha : act A x (opp i) = -act A x i := by simp [act,h.paired,neg_mul,Finset.sum_neg_distrib]
      simp [u,step,ha,h.good.reflection]
    · intro i hi
      simp [u,step,h.good.unitA i hi]
    · intro i
      simp [v,step,h.good.unitB i]
  intro t ht
  have hc : ∀ s : Idx, s ≠ 0 → ∃ i j : Fin 8,
      (s = shift i.val ∨ s = opp (shift i.val)) ∧
      imag i.val = false ∧ imag j.val = true ∧ shift j.val = shift i.val := by decide +kernel
  obtain ⟨i,j,hs,hi,hj,hij⟩ := hc t ht
  have hi' : part (imag i.val) (total m n u v (shift i.val)) = 0 := congrFun hx i
  have hj' : part (imag j.val) (total m n u v (shift j.val)) = 0 := congrFun hx j
  rw [hi] at hi'
  rw [hj,hij] at hj'
  have hz : total m n u v (shift i.val) = 0 := Complex.ext hi' hj'
  rcases hs with rfl|rfl
  · exact hz
  · rw [reflected,hz,star_zero]

end FR09.Two
