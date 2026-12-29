module
public import FR09.CrossSystem
import all FR09.TwoAnalysis
import all FR09.OrbitAnalysis
import Mathlib.Tactic

/-! Contraction on the eight real equations of a product of two odd Paley schemes. -/
@[expose] public section
noncomputable section
namespace FR09.Cross
open Orbit (part)

variable {m n : ℕ} {a b : Idx → ℂ} {A B : Dir}

open Two (act step summand first term)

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

private theorem wt_bound (hd : m*n ≤ 1000000) (hm : 1 < m) (hn : 1 < n) (t i j : Idx) :
    (weight m n t i j : ℝ) ≤ 1000000 := by
  have h (p : ℕ) (hp : 1 < p) (u v w : Fin 3) : count p u v w ≤ p := by
    unfold count
    split_ifs <;> omega
  exact_mod_cast (Nat.mul_le_mul (h m hm t.1 i.1 j.1) (h n hn t.2 i.2 j.2)).trans hd

private def lin (m n : ℕ) (a b : Idx → ℂ) (A B : Dir) (t : Idx) (x : X) :=
  ∑ l, (deriv m n a A t l + deriv m n b B t l) * (x l : ℂ)

private theorem nonlinear (hd : m*n ≤ 1000000) (hm : 1 < m) (hn : 1 < n) (h : Ready m n a b A B)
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
    apply (mul_le_mul (wt_bound hd hm hn t i j) (norm_add_le _ _) (norm_nonneg _) (by norm_num)).trans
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
    |part (imag m n i.val) (lin m n a b A B (shift m n i.val) x) - x i| ≤ 1/4 * ‖x‖ := by
  let v := fun l => deriv m n a A (shift m n i.val) l + deriv m n b B (shift m n i.val) l
  let u := fun l => part (imag m n i.val) (v l) - (if i = l then 1 else 0)
  have hv : part (imag m n i.val) (∑ l, v l * (x l : ℂ)) =
      ∑ l, part (imag m n i.val) (v l) * x l := by
    cases h' : imag m n i.val <;> simp [part, Complex.re_sum, Complex.im_sum]
  change |part (imag m n i.val) (∑ l, v l * (x l : ℂ)) - x i| ≤ _
  rw [hv]
  have hx : (∑ l, part (imag m n i.val) (v l) * x l) - x i = ∑ l, u l * x l := by
    simp [u,sub_mul,Finset.sum_sub_distrib,ite_mul]
  rw [hx]
  apply (Orbit.row_bound (by norm_num) (by decide : 8 ≤ 64) u (h.jac i) x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  norm_num

private def eqs (m n : ℕ) (a b : Idx → ℂ) (A B : Dir) (x : X) : X :=
  fun i => part (imag m n i.val) (total m n (step a A x) (step b B x) (shift m n i.val))

private theorem secant (hd : m*n ≤ 1000000) (hm : 1 < m) (hn : 1 < n) (h : Ready m n a b A B)
    (x y : X) (hx : ‖x‖ ≤ 1 / 10^18) (hy : ‖y‖ ≤ 1 / 10^18) :
    ‖eqs m n a b A B x - eqs m n a b A B y - (x-y)‖ ≤ (1/2 : ℝ)*‖x-y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply,Pi.sub_apply,Real.norm_eq_abs]
  have h₁ := (Orbit.part_bound (imag m n i.val) _).trans (nonlinear hd hm hn h x y hx hy (shift m n i.val))
  rw [Orbit.part_sub,Orbit.part_sub] at h₁
  have h₂ := approx_id h i (x-y)
  rw [← sub_add_sub_cancel _ (part (imag m n i.val) (lin m n a b A B (shift m n i.val) (x-y))) _]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

theorem count_symm (r : ℕ) (x y z : Fin 3) :
    count r (rev r x) y z = count r x z y := by
  by_cases hr : r % 4 = 3 <;> simp only [count, rev, hr, ↓reduceIte] <;>
    fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl

theorem weight_symm (m n : ℕ) (t i j : Idx) :
    weight m n (opp m n t) i j = weight m n t j i := by
  simp only [weight, opp, count_symm]

theorem reflected (m n : ℕ) (a b : Idx → ℂ) (t : Idx) :
    total m n a b (opp m n t) = star (total m n a b t) := by
  unfold total
  rw [Finset.sum_comm]
  simp only [star_sum,star_mul,star_add,star_star,star_natCast,weight_symm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A self-opposite label requires only a real readout. For the other
labels we use both coordinates of one representative of each pair. -/
theorem covers (ho : m%4 = 3 ∨ n%4 ≠ 3) :
    ∀ s : Idx, s ≠ 0 → ∃ i : Fin 8,
      (s = shift m n i.val ∨ s = opp m n (shift m n i.val)) ∧
      imag m n i.val = false ∧
      (opp m n (shift m n i.val) = shift m n i.val ∨
       ∃ j : Fin 8, imag m n j.val = true ∧ shift m n j.val = shift m n i.val) := by
  have hb (r : ℕ) : (r%4 == 3) = decide (r%4 = 3) := Bool.eq_iff_iff.mpr (by simp)
  by_cases hm : m%4 = 3 <;> by_cases hn : n%4 = 3
  · simp only [shift,imag,opp,rev,hm,hn,↓reduceIte]
    decide +kernel
  · simp only [shift,imag,opp,rev,hb,hm,hn,↓reduceIte]
    decide +kernel
  · exact False.elim (ho.elim hm (fun h => h hn))
  · simp only [shift,imag,opp,rev,hb,hm,hn,↓reduceIte]
    decide +kernel

theorem solve (hd : m*n ≤ 1000000) (hm : 1 < m) (hn : 1 < n)
    (ho : m%4 = 3 ∨ n%4 ≠ 3) (h : Ready m n a b A B) :
    ∃ u v : Idx → ℂ, Good m n u v ∧ ∀ t : Idx, t ≠ 0 → total m n u v t = 0 := by
  have hr : ‖eqs m n a b A B 0‖ ≤ (1 / 10^18 : ℝ) / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have ha : step a A 0 = a := by ext; simp [step,act]
    have hb : step b B 0 = b := by ext; simp [step,act]
    unfold eqs
    rw [ha,hb,Real.norm_eq_abs]
    exact (h.res i).trans (by norm_num)
  obtain ⟨x,_,hx⟩ := Cert.zero_of_secant _ (1/10^18) (by positivity) hr (secant hd hm hn h)
  let u := step a A x
  let v := step b B x
  refine ⟨u,v,?_,?_⟩
  · constructor
    · simp [u,step,h.good.zero]
    · intro i
      have ha : act A x (opp m n i) = -act A x i := by simp [act,h.paired,neg_mul,Finset.sum_neg_distrib]
      simp [u,step,ha,h.good.reflection]
    · intro i hi
      simp [u,step,h.good.unitA i hi]
    · intro i
      simp [v,step,h.good.unitB i]
  intro t ht
  obtain ⟨i,hs,hi,hj⟩ := covers ho t ht
  have hi' : part (imag m n i.val) (total m n u v (shift m n i.val)) = 0 := congrFun hx i
  rw [hi] at hi'
  have hz : total m n u v (shift m n i.val) = 0 := by
    apply Complex.ext hi'
    rcases hj with hj | ⟨j,hj,hij⟩
    · have hr := reflected m n u v (shift m n i.val)
      rw [hj] at hr
      have he := congrArg Complex.im hr
      rw [Complex.star_def,Complex.conj_im] at he
      simp only [Complex.zero_im]
      linarith
    · have hj' : part (imag m n j.val) (total m n u v (shift m n j.val)) = 0 := congrFun hx j
      rw [hj,hij] at hj'
      exact hj'
  rcases hs with rfl|rfl
  · exact hz
  · rw [reflected,hz,star_zero]

#print axioms solve
end FR09.Cross
