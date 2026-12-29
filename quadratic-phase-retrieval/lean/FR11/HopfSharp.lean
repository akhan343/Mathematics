module
public import FR11.HopfPositive

/-!
# Sharp number of Hopf blocks with quaternion-invariant scalar supplements

Fewer than 2n complete Hopf blocks always miss two vectors on the same
right quaternionic line. The two vectors may be taken in any prescribed
real hyperplane, and have equal values for every real-valued function
transforming by multiplication by the squared quaternion norm.
-/

@[expose] public section
noncomputable section
namespace FR11.Hopf.Generic
open Four Module

variable {n k : ℕ}

private theorem null_element {E F : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F)
    (hd : finrank ℝ F < finrank ℝ E) : ∃ x : E, x ≠ 0 ∧ L x = 0 := by
  have hh : ¬Function.Injective L := fun h =>
    hd.not_ge (LinearMap.finrank_le_finrank_of_injective h)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hh
  push Not at hh
  obtain ⟨x,hx,hx'⟩ := hh
  exact ⟨x,hx',hx⟩

theorem right_right (X : Vec n) (z w : V) : right (right X z) w = right X (z*w) := by
  funext i
  exact mul_assoc _ _ _

def move (X : Vec n) : V →ₗ[ℝ] Vec n where
  toFun := right X
  map_add' x y := by funext j; exact mul_add _ _ _
  map_smul' t x := by funext j; exact mul_smul_comm _ _ _

theorem fit (h : Vec n →ₗ[ℝ] ℝ) (X Y : Vec n) :
    ∃ z : V, z ≠ 0 ∧ h (right X z) = 0 ∧ h (right Y z) = 0 := by
  obtain ⟨z,hz,he⟩ := null_element ((h.comp (move X)).prod (h.comp (move Y)))
    (by rw [finrank_prod,Module.finrank_self,Quaternion.finrank_eq_four]; norm_num)
  exact ⟨z,hz,congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem conjugating (u : V) (hu : Axis u) : ∃ p : V, p ≠ 0 ∧ I*p = p*u := by
  by_cases h : I+u = 0
  · have e := eq_neg_of_add_eq_zero_right h
    exact ⟨J,j_axis.ne,by rw [e]; ext <;> norm_num [I,J]⟩
  exact ⟨I+u,h,by rw [mul_add,add_mul,i_axis.sq,hu.sq,add_comm]⟩

def test (P : Fin k → V) (A : Fin k → Vec n) :
    Vec n →ₗ[ℝ] (Fin k → ℝ) × (Fin k → ℝ) where
  toFun X := (fun i => (P i * eval (A i) X).imJ,fun i => (P i * eval (A i) X).imK)
  map_add' x y := by ext <;> simp [eval_vec_add,mul_add]
  map_smul' t x := by ext <;> simp [eval_vec_smul]

private theorem commute {z : V} (hj : z.imJ = 0) (hk : z.imK = 0) : z*I = I*z := by
  ext <;> simp [I,hj,hk]

theorem shared_line (hk : k < 2*n) (U : Fin k → V) (hU : ∀ i, Axis (U i))
    (A : Fin k → Vec n) :
    ∃ X : Vec n, X ≠ 0 ∧ ∀ i, eval (A i) X * I = U i * eval (A i) X := by
  choose P hP hp using fun i => conjugating _ (hU i)
  obtain ⟨X,hX,he⟩ := null_element (test P A) (by
    rw [finrank_prod,finrank_pi,finrank_pi_fintype]
    simp [V,Quaternion.finrank_eq_four]
    omega)
  refine ⟨X,hX,?_⟩
  intro i
  have hj : (P i * eval (A i) X).imJ = 0 := congrFun (congrArg Prod.fst he) i
  have hl : (P i * eval (A i) X).imK = 0 := congrFun (congrArg Prod.snd he) i
  apply mul_left_cancel₀ (hP i)
  rw [← mul_assoc,commute hj hl,← mul_assoc,hp,mul_assoc]

private theorem equal_hopf {u z : V} (hu : Axis u) (hz : z*I = u*z) (q : V) :
    block u (z*q) = block u (z*(I*q)) := by
  rw [← mul_assoc,hz,mul_assoc]
  have aux (x : V) : star (u*x) * u = star x := by
    rw [star_mul,mul_assoc,hu.imag,neg_mul,hu.sq,neg_neg,mul_one]
  unfold block
  rw [aux,mul_assoc]

theorem right_injective {X : Vec n} (hx : X ≠ 0) : Function.Injective (right X) := by
  obtain ⟨j,hj⟩ : ∃ j, X j ≠ 0 := Function.ne_iff.mp hx
  exact fun _ _ he => mul_left_cancel₀ hj (congrFun he j)

theorem too_few (hk : k < 2*n) (U : Fin k → V) (hU : ∀ i, Axis (U i)) (A : Fin k → Vec n)
    (h : Vec n →ₗ[ℝ] ℝ) :
    ∃ X Y : Vec n, h X = 0 ∧ h Y = 0 ∧ Y ≠ X ∧ Y ≠ -X ∧
      (∀ i, block (U i) (eval (A i) X) = block (U i) (eval (A i) Y)) ∧
      (∀ F : Vec n → ℝ, (∀ Z q, F (right Z q) = Quaternion.normSq q * F Z) → F X = F Y) := by
  obtain ⟨Z,hZ,he⟩ := shared_line hk U hU A
  obtain ⟨q,hq,hx,hy⟩ := fit h Z (right Z I)
  rw [right_right] at hy
  refine ⟨right Z q,right Z (I*q),hx,hy,?_,?_,?_,?_⟩
  · intro e
    have h1 : I = 1 := mul_right_cancel₀ hq ((right_injective hZ e).trans (one_mul q).symm)
    have h2 := congrArg QuaternionAlgebra.re h1
    norm_num [I] at h2
  · intro e
    have h1 : I = -1 := by
      apply mul_right_cancel₀ hq
      apply right_injective hZ
      rw [e,neg_one_mul]
      funext j
      simp [right]
    have h2 := congrArg QuaternionAlgebra.re h1
    norm_num [I] at h2
  · intro i
    rw [eval_right,eval_right]
    exact equal_hopf (hU i) (he i) q
  · intro F hF
    have hI : Quaternion.normSq I = 1 := by norm_num [Quaternion.normSq_def',I]
    rw [hF,hF,map_mul,hI,one_mul]

theorem invariant_scalar (a X : Vec n) (q : V) :
    scalar a (right X q) (right X q) = Quaternion.normSq q * scalar a X X :=
  scalar_right _ _ _ _

#print axioms too_few
#print axioms invariant_scalar

end FR11.Hopf.Generic
