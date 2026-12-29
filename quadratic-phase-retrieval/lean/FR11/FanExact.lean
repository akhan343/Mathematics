module
public import FR11.Fan

/-!
# The two classical exact real families

Real polynomial multiplication gives 2d-1 coordinates. Pairing real
coefficients into complex numbers gives 2d-2 in even dimensions.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
open Polynomial
variable {d m : ℕ}

section Polynomials
variable {K : Type} [RCLike K] (n : ℕ)

def toPoly : (Fin (n+1) → K) →ₗ[ℝ] K[X] :=
  (((degreeLT K (n+1)).subtype).comp
    (degreeLTEquiv K (n+1)).symm.toLinearMap).restrictScalars ℝ

theorem toPoly_inj : Function.Injective (toPoly (K := K) n) :=
  Subtype.val_injective.comp (degreeLTEquiv K (n+1)).symm.injective

theorem toPoly_deg (x : Fin (n+1) → K) : (toPoly n x).natDegree ≤ n := by
  have h : (toPoly n x).degree < (n+1 : ℕ) :=
    mem_degreeLT.mp ((degreeLTEquiv K (n+1)).symm x).property
  by_cases hz : toPoly n x = 0
  · simp [hz]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr h)

def coeffs : K[X] →ₗ[ℝ] (Fin (2*n+1) → K) :=
  LinearMap.pi fun i => (lcoeff K i.val).restrictScalars ℝ

theorem coeffs_zero {p : K[X]} (hp : p.natDegree ≤ 2*n) (h : coeffs n p = 0) :
    p = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [coeff_zero]
  by_cases hi : i < 2*n+1
  · exact congrFun h ⟨i,hi⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

variable (u : Vec d →ₗ[ℝ] (Fin (n+1) → K)) (v : (Fin (2*n+1) → K) →ₗ[ℝ] Vec m)

def convolution (x y : Vec d) : Vec m :=
  v (coeffs n (toPoly n (u x) * toPoly n (u y)))

theorem convolution_symm (x y : Vec d) :
    convolution n u v x y = convolution n u v y x := by
  unfold convolution
  rw [mul_comm (toPoly n (u x))]

theorem convolution_add (x y z : Vec d) :
    convolution n u v (x+y) z = convolution n u v x z + convolution n u v y z := by
  simp only [convolution,map_add,add_mul]

theorem convolution_smul (a : ℝ) (x y : Vec d) :
    convolution n u v (a • x) y = a • convolution n u v x y := by
  simp only [convolution,map_smul,smul_mul_assoc]

theorem convolution_zero (hu : Function.Injective u) (hv : Function.Injective v)
    (x y : Vec d) (h : convolution n u v x y = 0) : x = 0 ∨ y = 0 := by
  have he := hv (h.trans (map_zero v).symm)
  have hd := natDegree_mul_le.trans (show (toPoly n (u x)).natDegree +
      (toPoly n (u y)).natDegree ≤ 2*n by
    have := toPoly_deg n (u x)
    have := toPoly_deg n (u y)
    omega)
  have hi : Function.Injective ((toPoly n).comp u) := (toPoly_inj n).comp hu
  have hz (w : Vec d) (e : toPoly n (u w) = 0) : w = 0 :=
    hi (e.trans (map_zero ((toPoly n).comp u)).symm)
  exact (mul_eq_zero.mp (coeffs_zero n hd he)).imp (hz x) (hz y)

def family := matrices (convolution n u v)

theorem family_hermitian : ∀ j, (family n u v j).IsHermitian :=
  matrices_hermitian (convolution_symm n u v)

theorem family_retrieves (hu : Function.Injective u) (hv : Function.Injective v) :
    Retrieves (family n u v) :=
  matrices_retrieves (convolution_symm n u v) (convolution_add n u v)
    (convolution_smul n u v) (convolution_zero n u v hu hv)

theorem convolution_feasible (hu : Function.Injective u) (hv : Function.Injective v) :
    Feasible ℝ d m :=
  ⟨_, family_hermitian n u v, family_retrieves n u v hu hv⟩

end Polynomials

def pair (r : ℕ) : Vec (2*r) →ₗ[ℝ] (Fin r → ℂ) where
  toFun x j := ⟨x (finProdFinEquiv (0,j)),x (finProdFinEquiv (1,j))⟩
  map_add' x y := by funext; simp [Complex.ext_iff]
  map_smul' a x := by funext; simp [Complex.ext_iff]

def unpair (r : ℕ) : (Fin r → ℂ) →ₗ[ℝ] Vec (2*r) where
  toFun x i :=
    let p : Fin 2 × Fin r := finProdFinEquiv.symm i
    if p.1 = 0 then (x p.2).re else (x p.2).im
  map_add' x y := by funext; dsimp; split <;> simp
  map_smul' a x := by funext; dsimp; split <;> simp

theorem unpair_apply (r : ℕ) (x : Fin r → ℂ) (k : Fin 2) (j : Fin r) :
    unpair r x (finProdFinEquiv (k,j)) = if k = 0 then (x j).re else (x j).im := by
  change (let p : Fin 2 × Fin r := finProdFinEquiv.symm (finProdFinEquiv (k,j))
          if p.1 = 0 then (x p.2).re else (x p.2).im) = _
  rw [Equiv.symm_apply_apply]

theorem pair_inj (r : ℕ) : Function.Injective (pair r) := by
  apply Function.LeftInverse.injective (g := unpair r)
  intro x
  funext i
  obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [unpair_apply]
  fin_cases k <;> simp [pair]

theorem unpair_inj (r : ℕ) : Function.Injective (unpair r) := by
  apply Function.LeftInverse.injective (g := pair r)
  intro x
  funext j
  change (⟨unpair r x (finProdFinEquiv (0,j)),unpair r x (finProdFinEquiv (1,j))⟩ : ℂ) = _
  rw [unpair_apply,unpair_apply]
  simp

def realFamily (n : ℕ) : Family ℝ (n+1) (2*n+1) :=
  family (K := ℝ) n LinearMap.id LinearMap.id

def pairedFamily (n : ℕ) : Family ℝ (2*(n+1)) (2*(2*n+1)) :=
  family n (pair (n+1)) (unpair (2*n+1))

theorem real_feasible (n : ℕ) : Feasible ℝ (n+1) (2*n+1) :=
  convolution_feasible (K := ℝ) n LinearMap.id LinearMap.id Function.injective_id
    Function.injective_id

theorem paired_feasible (n : ℕ) : Feasible ℝ (2*(n+1)) (2*(2*n+1)) :=
  convolution_feasible n (pair _) (unpair _) (pair_inj _) (unpair_inj _)

theorem exact_power (e : ℕ) : minimum ℝ (2^(e+1)+1) = 2*2^(e+1)+1 :=
  le_antisymm (minimum_le (real_feasible _)) (lower_power e (by omega))

theorem exact_power_extra (e : ℕ) : minimum ℝ (2^(e+1)+2) = 2*2^(e+1)+2 := by
  refine le_antisymm ?_ (lower_power_extra e (by omega))
  have h := minimum_le (paired_feasible (2^e))
  rwa [show 2*(2^e+1) = 2^(e+1)+2 by ring,
    show 2*(2*2^e+1) = 2*2^(e+1)+2 by ring] at h

theorem exact_five : minimum ℝ 5 = 9 := exact_power 1
theorem exact_six : minimum ℝ 6 = 10 := exact_power_extra 1

#print axioms family_retrieves
#print axioms real_feasible
#print axioms paired_feasible
#print axioms exact_power
#print axioms exact_power_extra
#print axioms exact_five
#print axioms exact_six

end FR11.Fan
