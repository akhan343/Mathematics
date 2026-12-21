module
public import SP03.TrioScalar

/-! Three invariant equations on the repeated spectrum, with the exceptional hypersurfaces excluded. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {o : Fin 3 → Bool} {A B : Triple ℂ} {α β γ : ℂ}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}


namespace Equal
variable {R : Type} [CommRing R]
def coeffs (a b : Triple R) : Sq 3 R := of fun i => ![(a i)^2+(b i)^2,2*a i*b i,-1]
def rhs (a b : Triple R) : Triple R := fun i => a i^2*b i^2
def values3 (a b : Triple R) := (coeffs a b).adjugate *ᵥ rhs a b

def Lines (A B : Triple ℂ) (α β γ : ℂ) :=
  ∀ i, (A i^2+B i^2)*α+2*A i*B i*β-γ=A i^2*B i^2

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
  fin_cases j <;> simp [coeffs,map_ofNat]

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

theorem test_values : values3 testA testB=![11020,-18288,38284] := by
  have l : Lines testA testB (11020/172) (-18288/172) (38284/172) := by
    intro i; fin_cases i <;> norm_num [testA,testB]
  rw [values_eq l,show (coeffs testA testB).det=172 by norm_num [coeffs,det_fin_three,testA,testB],
    ]
  funext i; fin_cases i <;> norm_num

theorem lin_det (h : Free A B) : (coeffs A B).det≠0 :=
  transfer h (fun a b => (coeffs a b).det) _ interp_det testA testB
    (by norm_num [coeffs,det_fin_three,testA,testB])


def disc (u h l : ℂ) := (u^2+h^2-l)^2-4*u^2*h^2

theorem good (h : Free A B) (l : Lines A B α β γ) :
    α≠0 ∧ β≠0 ∧ disc α β γ ≠0 ∧ ∀ i, A i*(α-B i^2)+B i*β≠0 := by
  have u (i : Fin 3) : values3 A B i≠0 :=
    transfer h _ _ (fun a b => interp_values a b i) testA testB
      (by rw [test_values]; fin_cases i <;> norm_num)
  have s := u 0
  have t := u 1
  rw [values_eq l] at s t
  refine ⟨right_ne_zero_of_mul s,right_ne_zero_of_mul t,?_,?_⟩
  · let f {R : Type} [CommRing R] (a b : Triple R) :=
      let v := values3 a b
      (v 0^2+v 1^2-(coeffs a b).det*v 2)^2-4*v 0^2*v 1^2
    have m := transfer h f (f varsL varsR) (by
      intro a b
      simp only [f,map_sub,map_add,map_mul,map_pow,map_ofNat,interp_values,interp_det])
      testA testB (by simp [f,test_values];norm_num [coeffs,testA,testB,det_fin_three])
    intro z
    apply m
    unfold f
    rw [values_eq l]
    simp
    unfold disc at z
    linear_combination (coeffs A B).det^4*z
  · intro i
    let f {R : Type} [CommRing R] (a b : Triple R) :=
      a i*(values3 a b 0-b i^2*(coeffs a b).det)+b i*values3 a b 1
    have m := transfer h f (f varsL varsR) (by
      intro a b
      simp only [f,map_sub,map_add,map_mul,map_pow,interp_values,interp_det,interp_L,interp_R])
      testA testB (by simp [f,test_values];fin_cases i <;> norm_num [coeffs,testA,testB,det_fin_three])
    intro z
    apply m
    unfold f
    rw [values_eq l]
    simp
    linear_combination (coeffs A B).det*z

theorem unique (h : Free A B) {α' β' γ' : ℂ} (l : Lines A B α β γ)
    (k : Lines A B α' β' γ') : α=α' ∧ β=β' ∧ γ=γ' := by
  have e := (values_eq l).symm.trans (values_eq k)
  exact ⟨mul_left_cancel₀ (lin_det h) (congrFun e 0),mul_left_cancel₀ (lin_det h) (congrFun e 1),
    mul_left_cancel₀ (lin_det h) (congrFun e 2)⟩

end Equal

end Trio

end SP03.Series.Gauge.Plane
end

