module
public import SP03.TrioDefect

/-! Cramer determinants for the signed linear equations and their nonvanishing conditions. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {o : Fin 3 → Bool} {A B : Triple ℂ} {α β γ : ℂ}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}


variable {R : Type} [CommRing R]
def coeffs (a b : Triple R) : Sq 3 R := of fun i => ![b i,a i,-1]
def rhs (a b : Triple R) : Triple R := fun i => a i*b i
def values3 (a b : Triple R) := (coeffs a b).adjugate *ᵥ rhs a b

def Lines (A B : Triple ℂ) (α β γ : ℂ) :=
  ∀ i, B i*α + A i*β - γ = A i*B i

theorem values_eq (l : Lines A B α β γ) :
    values3 A B=(coeffs A B).det • ![α,β,γ] := by
  have h : coeffs A B *ᵥ ![α,β,γ] = rhs A B := by
    funext i
    simp [mulVec,dotProduct,Fin.sum_univ_succ,coeffs,rhs]
    linear_combination l i
  rw [values3,← h,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]

theorem interp_coeffs (a b : Triple ℂ) :
    (interp a b).mapMatrix (coeffs varsL varsR) = coeffs a b := by
  ext i j
  fin_cases j <;> simp [coeffs]

theorem interp_det (a b : Triple ℂ) :
    interp a b (coeffs varsL varsR).det=(coeffs a b).det := by
  rw [RingHom.map_det,interp_coeffs]

theorem interp_values (a b : Triple ℂ) (i : Fin 3) :
    interp a b (values3 varsL varsR i)=values3 a b i := by
  have k : (coeffs varsL varsR).map (interp a b)=coeffs a b := interp_coeffs a b
  have w : interp a b ∘ rhs varsL varsR=rhs a b := by funext j; simp [rhs]
  unfold values3
  have z : (coeffs varsL varsR).adjugate.map (interp a b)=((coeffs varsL varsR).map (interp a b)).adjugate :=
    RingHom.map_adjugate _ _
  rw [RingHom.map_mulVec,z,k,w]

def testA : Triple ℂ := ![1,2,3]
def testB : Triple ℂ := ![4,7,11]
theorem test_values : values3 testA testB=![9,-17,15] := by
  have l : Lines testA testB 9 (-17) 15 := by
    intro i; fin_cases i <;> norm_num [testA,testB]
  rw [values_eq l,show (coeffs testA testB).det=1 by norm_num [coeffs,det_fin_three,testA,testB],
    one_smul]

theorem lin_det (h : Free A B) : (coeffs A B).det≠0 :=
  transfer h (fun a b => (coeffs a b).det) _ interp_det testA testB
    (by norm_num [coeffs,det_fin_three,testA,testB])

theorem line_units (h : Free A B) (l : Lines A B α β γ) :
    α≠0 ∧ β≠0 ∧ α*β≠γ ∧ ∀ i, A i*B i+γ≠0 := by
  have u (i : Fin 3) : values3 A B i≠0 :=
    transfer h _ _ (fun a b => interp_values a b i) testA testB
      (by rw [test_values]; fin_cases i <;> norm_num)
  have s := u 0
  have t := u 1
  rw [values_eq l] at s t
  refine ⟨right_ne_zero_of_mul s,right_ne_zero_of_mul t,?_,?_⟩
  · have v := transfer h (fun a b => values3 a b 0*values3 a b 1 -
        (coeffs a b).det*values3 a b 2)
      (values3 varsL varsR 0*values3 varsL varsR 1-(coeffs varsL varsR).det*values3 varsL varsR 2)
      (by intro a b; rw [map_sub,map_mul,map_mul,interp_det,interp_values,interp_values,interp_values])
      testA testB (by rw [test_values]; norm_num [coeffs,det_fin_three,testA,testB])
    intro e
    apply v
    rw [values_eq l]
    simp
    linear_combination (coeffs A B).det^2 * e
  · intro i
    have v := transfer h (fun a b => (coeffs a b).det*(a i*b i)+values3 a b 2)
      ((coeffs varsL varsR).det*(varsL i*varsR i)+values3 varsL varsR 2)
      (by intro a b; simp only [map_add,map_mul,interp_det,interp_L,interp_R,interp_values])
      testA testB (by rw [test_values]; fin_cases i <;> norm_num [coeffs,det_fin_three,testA,testB])
    intro e
    apply v
    rw [values_eq l]
    simp
    linear_combination (coeffs A B).det * e

theorem line_unique (h : Free A B) {α' β' γ' : ℂ} (l : Lines A B α β γ)
    (k : Lines A B α' β' γ') : α=α' ∧ β=β' ∧ γ=γ' := by
  have e := (values_eq l).symm.trans (values_eq k)
  exact ⟨mul_left_cancel₀ (lin_det h) (congrFun e 0),mul_left_cancel₀ (lin_det h) (congrFun e 1),
    mul_left_cancel₀ (lin_det h) (congrFun e 2)⟩

end Trio

end SP03.Series.Gauge.Plane
end

