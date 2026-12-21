module
public import SP03.FlowTreeEval

/-! How the concrete tensor denominator and left-step interaction select the two orbit factors. -/
@[expose] public section
noncomputable section
namespace SP03.CaseFlow
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {α ι K : Type*} [Field K]

namespace Packed
open Polynomial Merge
variable (φ : ℤ[X] →+* K) (u : Function.Injective φ)

def rectangle (F : ℤ → ℤ → K) (P Y : List ℤ) :=
  (P.map (fun x => (Y.map (F x)).prod)).prod

theorem rectangle_cons (F : ℤ → ℤ → K) (x : ℤ) (P Y : List ℤ) :
    rectangle F (x::P) Y = (Y.map (F x)).prod * rectangle F P Y := by simp [rectangle]

theorem rectangle_append (F : ℤ → ℤ → K) (P Y Z : List ℤ) :
    rectangle F P (Y++Z) = rectangle F P Y * rectangle F P Z := by
  induction P with
  | nil => simp [rectangle]
  | cons x P ih =>
    rw [rectangle_cons,rectangle_cons F x P Y,rectangle_cons F x P Z,ih]
    rw [List.map_append,List.prod_append]
    ring

theorem rectangle_perm (F : ℤ → ℤ → K) (P : List ℤ) {Y Z : List ℤ} (h : Y.Perm Z) :
    rectangle F P Y=rectangle F P Z := by
  unfold rectangle
  congr 1
  exact List.map_congr_left (fun a _ => (h.map _).prod_eq)

theorem rectangle_congr {F G : ℤ → ℤ → K} {P Y : List ℤ}
    (h : ∀ x ∈ P, ∀ y ∈ Y, F x y = G x y) : rectangle F P Y = rectangle G P Y := by
  unfold rectangle
  congr 1
  exact List.map_congr_left (fun x p => congrArg List.prod (List.map_congr_left (h x p)))

theorem list_mul (f g : ℤ → K) (Y : List ℤ) :
    (Y.map f).prod * (Y.map g).prod = (Y.map (fun y => f y*g y)).prod := by
  induction Y with
  | nil => simp
  | cons x Y ih =>
    simp only [List.map_cons,List.prod_cons,← ih]
    ring

theorem rectangle_mul (F G : ℤ → ℤ → K) (P Y : List ℤ) :
    rectangle F P Y * rectangle G P Y = rectangle (fun x y => F x y * G x y) P Y := by
  induction P with
  | nil => simp [rectangle]
  | cons x P ih =>
    rw [rectangle_cons,rectangle_cons G,rectangle_cons _ x P Y,← ih,← list_mul]
    ring

theorem fold_prod (P : List ℤ) (f : ℤ → Form) (a : Form) :
    evalForm φ (P.foldl (fun b x => (b*f x).trim) a) =
      evalForm φ a * (P.map (fun x => evalForm φ (f x))).prod := by
  induction P generalizing a with
  | nil => simp
  | cons x P ih => simp [ih,mul_assoc]

def raw (S : List ℤ) (x y : ℤ) :=
  if S.contains y then Form.pos (x+y) else Form.neg (x+y)

def factor (S : List ℤ) (x y : ℤ) :=
  if S.contains y then weight φ (x+y)/(1+weight φ (x+y)) else -1

theorem multiply (Y S P : List ℤ) (a : Form) :
    evalForm φ (Form.multiply a Y S P) =
      evalForm φ a * rectangle (fun x y => evalForm φ (raw S x y)) P Y := by
  unfold Form.multiply
  rw [fold_prod]
  congr 1
  unfold rectangle
  apply congrArg List.prod
  apply List.map_congr_left
  intro x _
  change evalForm φ (Y.foldl (fun b y => (b*raw S x y).trim) 1) = _
  rw [fold_prod,one,one_mul]

theorem chern (P Y : List ℤ) :
    evalForm φ (Form.chern P Y) =
      rectangle (fun x y => evalForm φ (Form.invSeries (x+y))) P Y := by
  unfold Form.chern
  rw [fold_prod,one,one_mul]
  unfold rectangle
  apply congrArg List.prod
  apply List.map_congr_left
  intro x _
  rw [fold_prod,one,one_mul]

include u in
theorem normalized (Y S P : List ℤ) (a : Form)
    (h : ∀ x ∈ P, ∀ y ∈ Y, (x+y).natAbs ≤ 256) :
    evalForm φ (Form.multiply a Y S P * Form.chern P Y) =
      evalForm φ a * rectangle (factor φ S) P Y := by
  rw [mul,multiply,chern,mul_assoc,rectangle_mul]
  congr 1
  refine rectangle_congr ?_
  intro x p y q
  have t := h x p y q
  rw [series φ t,raw,factor]
  split
  · rw [positive,div_eq_mul_inv]
  rw [negative φ t,neg_mul,mul_inv_cancel₀ (nz φ u t)]

end Packed

end SP03.CaseFlow
end
