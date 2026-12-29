module
public import FR11.QuinticGap

/-!
# The twisted product on complex quintics
-/

@[expose] public section
noncomputable section
namespace FR11.Quintic

open Complex Polynomial
open scoped ComplexConjugate

set_option maxHeartbeats 3000000

open Finset
abbrev V := Fin 6 → ℂ
abbrev Out := Fin 10 → ℂ

def coef (x y : V) (n : ℕ) : ℂ :=
  ∑ i, ∑ j, if i.val + j.val = n then
    (if i = (1 : Fin 6) ∧ j = (1 : Fin 6) then (2 : ℂ) else 1) * x i * y j else 0

def prod (x y : V) : Fin 11 → ℂ :=
  ![x 0 * y 0,
    x 0 * y 1 + x 1 * y 0,
    x 0 * y 2 + 2*x 1 * y 1 + x 2 * y 0,
    x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0,
    x 0 * y 4 + x 1 * y 3 + x 2 * y 2 + x 3 * y 1 + x 4 * y 0,
    x 0 * y 5 + x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1 + x 5 * y 0,
    x 1 * y 5 + x 2 * y 4 + x 3 * y 3 + x 4 * y 2 + x 5 * y 1,
    x 2 * y 5 + x 3 * y 4 + x 4 * y 3 + x 5 * y 2,
    x 3 * y 5 + x 4 * y 4 + x 5 * y 3,
    x 4 * y 5 + x 5 * y 4,
    x 5 * y 5]

theorem prod_eq (x y : V) (i : Fin 11) : prod x y i = coef x y i.val := by
  fin_cases i <;> norm_num [prod, coef, Fin.sum_univ_succ, add_assoc]

def out (s : ℝ) (x y : V) : Out :=
  let z := prod x y
  ![z 1 + s*z 0, z 2, z 3, z 4, z 5, z 6, z 7,
    z 8 - conj (z 0), z 9 + s*z 8, z 10]

theorem symm (s : ℝ) (x y : V) : out s x y = out s y x := by
  have hh : prod x y = prod y x := by funext i; fin_cases i <;> simp [prod] <;> ring
  unfold out
  rw [hh]

theorem add (s : ℝ) (x y z : V) : out s (x+y) z = out s x z + out s y z := by
  funext i
  fin_cases i <;> simp [out, prod] <;> ring

theorem smul (s r : ℝ) (x y : V) : out s (r • x) y = r • out s x y := by
  funext i
  fin_cases i <;> simp [out, prod, Complex.real_smul] <;> ring

theorem max_index (x : V) (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ∀ j, i < j → x j = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (univ.filter fun i => x i ≠ 0) id
    ⟨k, mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  refine ⟨i,(mem_filter.mp hi).2,fun j hj => ?_⟩
  by_contra h
  exact hj.not_ge (hm j (mem_filter.mpr ⟨mem_univ _, h⟩))

theorem first_ne {s : ℝ} {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (ho : out s x y = 0) : x 0 * y 0 ≠ 0 := by
  intro hz
  have hall (i : Fin 11) : prod x y i = 0 := by
    have hz' : prod x y 0 = 0 := hz
    have h8 : prod x y 8 = 0 := by
      have h : prod x y 8 - conj (prod x y 0) = 0 := congrFun ho 7
      simpa [hz'] using h
    have h9 : prod x y 9 = 0 := by
      have h : prod x y 9 + s*prod x y 8 = 0 := congrFun ho 8
      simpa [h8] using h
    have h1 : prod x y 1 = 0 := by
      have h : prod x y 1 + s*prod x y 0 = 0 := congrFun ho 0
      simpa [hz'] using h
    fin_cases i
    · exact hz'
    · exact h1
    · exact congrFun ho 1
    · exact congrFun ho 2
    · exact congrFun ho 3
    · exact congrFun ho 4
    · exact congrFun ho 5
    · exact congrFun ho 6
    · exact h8
    · exact h9
    · exact congrFun ho 9
  obtain ⟨i,hi,hxi⟩ := max_index x hx
  obtain ⟨j,hj,hyj⟩ := max_index y hy
  have he := hall ⟨i.val + j.val,by omega⟩
  rw [prod_eq] at he
  change coef x y (i.val+j.val) = 0 at he
  rw [coef,sum_eq_single i] at he
  · rw [sum_eq_single j] at he
    · simp only [ite_true] at he
      exact mul_ne_zero (mul_ne_zero (by split <;> norm_num) hi) hj he
    · intro b _ hb
      exact ite_eq_right (by omega)
    · simp
  · intro a _ ha
    apply sum_eq_zero
    intro b _
    split
    · by_cases h : i < a
      · rw [hxi _ h,mul_zero,zero_mul]
      · rw [hyj b (by omega),mul_zero]
    · rfl
  · simp

end FR11.Quintic
