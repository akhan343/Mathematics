module
public import FR09.Signal

/-! A fourth-root signal on the additive group of order five.  The additive
character is selected so that the quadratic Gauss sum is positive. -/
@[expose] public section
noncomputable section

namespace FR09.QS
namespace Five

open Complex

abbrev G := ZMod 5

def eta (j : G) : ℂ :=
  if j.val = 0 then 0 else if j.val = 1 then 1 else if j.val = 2 then I
  else if j.val = 3 then -I else -1

def table (z : ℂ) (k j : G) : ℂ := z ^ (k * j).val

private lemma all_cases (i : G) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 :=
  (by decide : ∀ i : G, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) i

private lemma v1 : (1 : G).val = 1 := by decide
private lemma v2 : (2 : G).val = 2 := by decide
private lemma v3 : (3 : G).val = 3 := by decide
private lemma v4 : (4 : G).val = 4 := by decide

private lemma sum5 (f : G → ℂ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

lemma table_add {z : ℂ} (hz : z^5 = 1) (k x y : G) :
    table z k (x+y) = table z k x * table z k y := by
  unfold table
  rw [mul_add, ZMod.val_add, ← pow_add]
  generalize (k*x).val + (k*y).val = n
  conv_rhs => rw [← Nat.mod_add_div n 5, pow_add, pow_mul, hz, one_pow, mul_one]

lemma eta_fourth (j : G) (hj : j ≠ 0) : fourth (eta j) := by
  unfold eta
  rw [ite_eq_right (mt (ZMod.val_eq_zero j).mp hj)]
  split_ifs <;> simp [fourth]

lemma eta_odd (j : G) : eta (-j) = -eta j := by
  rcases all_cases j with rfl|rfl|rfl|rfl|rfl <;>
    simp [eta, show -(1 : G) = 4 by decide, show -(2 : G) = 3 by decide,
      show -(3 : G) = 2 by decide, show -(4 : G) = 1 by decide,v1,v2,v3,v4]

lemma table_row {z : ℂ} {r : ℝ} (hr : r ^ 2 = 5) (hz : 1+z+z^2+z^3+z^4=0) (k : G) :
    ∑ j, table z k j = (r : ℂ)^2 * impulse G k := by
  rw [← Complex.ofReal_pow, hr]
  by_cases hk : k = 0
  · subst k
    norm_num [table,impulse,sum5]
  rw [impulse, ite_eq_right hk,mul_zero]
  rcases all_cases k with rfl|rfl|rfl|rfl|rfl
  · contradiction
  all_goals
    norm_num [sum5,table,ZMod.val_mul,v1,v2,v3,v4]
    linear_combination hz

@[simp] lemma eta0 : eta 0 = 0 := rfl
@[simp] lemma eta1 : eta 1 = 1 := rfl
@[simp] lemma eta2 : eta 2 = I := rfl
@[simp] lemma eta3 : eta 3 = -I := rfl
@[simp] lemma eta4 : eta 4 = -1 := rfl

lemma spec {z : ℂ} {c : ℂ} (hc : c = z + I*z^2 - I*z^3 - z^4) (k : G) :
    ft (table z) eta k = c * star (eta k) := by
  rcases all_cases k with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [ft,sum5,table,ZMod.val_mul,v1,v2,v3,v4,Complex.star_def,hc]
  all_goals
    first
    | solve | ring
    | linear_combination (z^2-z^3) * Complex.I_sq
    | linear_combination (z^3-z^2) * Complex.I_sq

lemma specStar {z : ℂ} {c : ℂ} (hc : c = z - I*z^2 + I*z^3 - z^4) (k : G) :
    ft (table z) (fun j => star (eta j)) k = c * eta k := by
  rcases all_cases k with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [ft,sum5,table,ZMod.val_mul,v1,v2,v3,v4,Complex.star_def,hc]
  all_goals
    first
    | solve | ring
    | linear_combination (z^2-z^3) * Complex.I_sq
    | linear_combination (z^3-z^2) * Complex.I_sq

lemma specSq {z : ℂ} {c : ℂ} (hc : c = z - z^2 - z^3 + z^4) (k : G) :
    ft (table z) (fun j => eta j ^ 2) k = c * star (eta k) ^ 2 := by
  rcases all_cases k with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [ft,sum5,table,ZMod.val_mul,v1,v2,v3,v4,Complex.star_def,hc] <;> ring

/-- With a=(√5−1)/4, the root z=a+ib has z²=2az−1 and
z³=−2a(z+1). These identities suffice for all three Gauss sums. -/
private lemma powers {a b : ℝ} (ha : 4*a^2 + 2*a = 1) (hb : b^2 = 1-a^2)
    {z : ℂ} (h : z = ⟨a,b⟩) :
    z^2 = 2*a*z-1 ∧ z^3 = -2*a*(z+1) ∧ z^4 = 2*a-z ∧ z^5 = 1 := by
  have hx := congrArg Complex.ofReal ha
  push_cast at hx
  have h2 : z^2 = 2*a*z-1 := by
    rw [h,pow_two]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im] <;> nlinarith
  have h3 : z^3 = -2*a*(z+1) := by
    rw [pow_succ,h2,sub_mul, mul_assoc, ← pow_two,h2]
    linear_combination z * hx
  have h4 : z^4 = 2*a-z := by
    rw [pow_succ,h3,mul_assoc, add_mul, ← pow_two,h2]
    linear_combination -z * hx
  refine ⟨h2,h3,h4,?_⟩
  rw [pow_succ,h4,sub_mul, ← pow_two,h2]
  ring

private lemma scalar_data :
    ∃ (z g : ℂ) (r : ℝ), 0 < r ∧ r^2 = 5 ∧ ‖g‖ = 1 ∧ g.re * g.im ≠ 0 ∧
      z^5 = 1 ∧ 1+z+z^2+z^3+z^4 = 0 ∧
      (r : ℂ) * g = z + I*z^2 - I*z^3 - z^4 ∧
      -(r : ℂ)*star g = z - I*z^2 + I*z^3 - z^4 ∧
      (r : ℂ) = z - z^2 - z^3 + z^4 := by
  let r : ℝ := Real.sqrt 5
  have hr : r^2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  let a := (r-1)/4
  have ha : 4*a^2+2*a = 1 := by unfold a; nlinarith
  have hap : 0 < a := by unfold a; nlinarith
  let b := Real.sqrt (1-a^2)
  have hbp : 0 < 1-a^2 := by linarith
  have hb : b^2 = 1-a^2 := Real.sq_sqrt hbp.le
  have hb' : 0 < b := Real.sqrt_pos.mpr hbp
  let z : ℂ := ⟨a,b⟩
  obtain ⟨h2,h3,h4,h5⟩ := powers ha hb (show z = ⟨a,b⟩ from rfl)
  let c : ℂ := ⟨-4*a*b,2*b⟩
  have hnorm : ‖c‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hp.le).mp
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,hr]
    simp only [c]
    linear_combination (16*a^2+4)*hb + (-4*a^2+2*a+1)*ha
  let g := c / (r : ℂ)
  have hrg : (r : ℂ) * g = c := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')
  have hrg' : -(r : ℂ) * star g = -star c := by
    rw [← hrg, star_mul', neg_mul]
    simp
  refine ⟨z,g,r,hp,hr,?_,?_,h5,?_,?_,?_,?_⟩
  · simp [g,hnorm,abs_of_pos hp,hp.ne']
  · have hc : c.re * c.im ≠ 0 := by
      change -4*a*b*(2*b) ≠ 0
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hap.ne') hb'.ne')
        (mul_ne_zero (by norm_num) hb'.ne')
    rw [← hrg,Complex.re_ofReal_mul,Complex.im_ofReal_mul] at hc
    intro hh
    apply hc
    rw [mul_mul_mul_comm,hh,mul_zero]
  · rw [h4,h3,h2]
    ring
  · rw [hrg,h4,h3,h2]
    apply Complex.ext <;> norm_num [c,z,Complex.mul_re,Complex.mul_im] <;> linarith only [ha]
  · rw [hrg',h4,h3,h2]
    apply Complex.ext <;> norm_num [c,z,Complex.mul_re,Complex.mul_im,Complex.star_def] <;> linarith only [ha]
  · rw [h4,h3,h2]
    unfold a
    push_cast
    ring

end Five

open Five in
/-- Fourth-root Fourier datum for the group of order five. -/
theorem available_five : ∃ g : ℂ, ‖g‖ = 1 ∧ g.re * g.im ≠ 0 ∧ Available 5 g := by
  obtain ⟨z,g,r,hp,hr,hu,hg,h5,hz,hc,hc',hc''⟩ := Five.scalar_data
  refine ⟨g,hu,hg,G,inferInstance,inferInstance,inferInstance,table z,eta,
    (fun j => star (eta j)),r,ZMod.card 5, hp, ?_,hu,?_,table_add h5,table_row hr hz,
    ?_,eta0,by simp,eta_fourth,?_,eta_odd,spec hc,?_,specSq hc''⟩
  · simpa [G] using hr
  · intro k; simp [table]
  · intro j; simpa [table, mul_comm j] using table_row hr hz j
  · intro j hj
    rcases eta_fourth j hj with he|he|he|he <;> simp [fourth,he]
  · intro k
    rw [star_star]
    exact specStar hc' k

end FR09.QS
