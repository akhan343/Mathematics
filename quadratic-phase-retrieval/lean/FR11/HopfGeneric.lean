module
public import FR11.HopfCounting

/-!
# Generic families on quaternionic vector spaces

For every n ≥ 2, 2n quaternionic Hopf blocks and 2n−4 scalar rows give
8n−4 real symmetric measurements on 4n real variables. The scalar rows
are positive definite. All coordinates of the quaternionic rows may be
taken algebraically independent over the rationals.
-/

@[expose] public section
noncomputable section
namespace FR11.Hopf.Generic
open Four Matrix

variable {n k r d : ℕ}

abbrev Outputs (k r : ℕ) := (Fin k × Fin 3) ⊕ Fin r

def index (k r : ℕ) : Fin (3*k+r) ≃ Outputs k r :=
  Fintype.equivOfCardEq (by simp [Outputs,mul_comm])

def triple (z : V) : Fin 3 → ℝ := ![z.imI,z.imJ,z.imK]

theorem triple_add (z w : V) (j : Fin 3) :
    triple (z+w) j = triple z j + triple w j := by fin_cases j <;> rfl

theorem triple_scale (z : V) (t : ℝ) (j : Fin 3) :
    triple (t • z) j = t * triple z j := by fin_cases j <;> rfl

theorem triple_zero {z : V} (hz : z.re = 0) (h : ∀ j, triple z j = 0) : z = 0 :=
  QuaternionAlgebra.ext hz (h 0) (h 1) (h 2)

variable (A : Fin k → Vec n) (D : Fin r → Vec n)

def output (X Y : Vec n) : Outputs k r → ℝ :=
  Sum.elim (fun p => triple (cross I (eval (A p.1) X) (eval (A p.1) Y)) p.2)
    (fun i => scalar (D i) X Y)

def B (T : (Fin d → ℝ) →ₗ[ℝ] Vec n) (x y : Fin d → ℝ) (i : Fin (3*k+r)) :=
  output A D (T x) (T y) (index k r i)

variable (T : (Fin d → ℝ) →ₗ[ℝ] Vec n)

theorem B_comm (x y : Fin d → ℝ) : B A D T x y = B A D T y x := by
  funext i
  unfold B
  cases index k r i with
  | inl p => exact congrArg (fun z => triple z p.2) (cross_comm _ _ _)
  | inr i => exact scalar_comm _ _ _

theorem B_add (x y z : Fin d → ℝ) : B A D T (x+y) z = B A D T x z + B A D T y z := by
  funext i
  simp only [B,Pi.add_apply,map_add]
  cases index k r i <;> simp [output,eval_vec_add,cross_add,triple_add,scalar_add]

theorem B_scale (t : ℝ) (x y : Fin d → ℝ) : B A D T (t • x) y = t • B A D T x y := by
  funext i
  simp only [B,Pi.smul_apply,map_smul,smul_eq_mul]
  cases index k r i <;> simp [output,eval_vec_smul,cross_smul_left,triple_scale,scalar_scale]

theorem B_avoids (ht : Function.Injective T)
    (hn : 2 ≤ n) (hk : 2*n ≤ k) (hr : 8*n-4 ≤ 3*k+r)
    (h : AlgebraicIndependent ℚ (parameters A D))
    (x y : Fin d → ℝ) (he : B A D T x y = 0) : x = 0 ∨ y = 0 := by
  have ho (i : Outputs k r) : output A D (T x) (T y) i = 0 := by
    have hi := congrFun he ((index k r).symm i)
    simpa only [B,Equiv.apply_symm_apply,Pi.zero_apply] using hi
  have hb (i : Fin k) : cross I (eval (A i) (T x)) (eval (A i) (T y)) = 0 :=
    triple_zero (cross_re i_axis _ _) (fun j => ho (.inl (i,j)))
  rcases avoids hn hk hr h (T x) (T y) hb (fun i => ho (.inr i)) with hx|hy
  · exact Or.inl (ht (hx.trans (map_zero T).symm))
  · exact Or.inr (ht (hy.trans (map_zero T).symm))

def family := matrices (B A D T)

theorem hermitian : ∀ i, (family A D T i).IsHermitian :=
  matrices_hermitian (B_comm _ _ _)

theorem retrieves (ht : Function.Injective T)
    (hn : 2 ≤ n) (hk : 2*n ≤ k) (hr : 8*n-4 ≤ 3*k+r)
    (h : AlgebraicIndependent ℚ (parameters A D)) : Retrieves (family A D T) :=
  matrices_retrieves (B_comm _ _ _) (B_add _ _ _) (B_scale _ _ _)
    (B_avoids A D T ht hn hk hr h)

theorem quad_eq (x : Fin d → ℝ) (i : Outputs k r) :
    quad (family A D T) x ((index k r).symm i) = output A D (T x) (T x) i := by
  simp only [quad,star_trivial,family,
    matrices_apply (B_comm A D T) (B_add A D T) (B_scale A D T),B,Equiv.apply_symm_apply]

theorem dot_self (z : V) : dot z z = Quaternion.normSq z := by
  rw [dot,Quaternion.star_mul_self,Quaternion.re_coe]

theorem scalar_pos (a X : Vec n) (hx : X ≠ 0) : 0 < scalar a X X := by
  simp only [scalar,base,dot_self]
  apply add_pos_of_nonneg_of_pos Quaternion.normSq_nonneg
  obtain ⟨i,hi⟩ : ∃ i, X i ≠ 0 := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => Quaternion.normSq_nonneg)
    ⟨i,Finset.mem_univ _,lt_of_le_of_ne Quaternion.normSq_nonneg
      (Quaternion.normSq_ne_zero.mpr hi).symm⟩

theorem scalar_posDef (ht : Function.Injective T) (i : Fin r) :
    (family A D T ((index k r).symm (.inr i))).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (hermitian _ _ _ _)
  intro x hx
  change 0 < quad (family A D T) x _
  rw [quad_eq]
  exact scalar_pos (D i) (T x) (fun h => hx (ht (h.trans (map_zero _).symm)))

def coordinates (n : ℕ) : (Fin (4*n) → ℝ) ≃ₗ[ℝ] Vec n :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_pi,Module.finrank_pi_fintype]
    simp [V,Quaternion.finrank_eq_four,mul_comm])

theorem feasible_restriction (ht : Function.Injective T) (hn : 2 ≤ n) :
    Feasible ℝ d (8*n-4) := by
  obtain ⟨U,W,h⟩ := exists_parameters n (2*n) (2*n-4)
  rw [show 8*n-4 = 3*(2*n)+(2*n-4) by omega]
  exact ⟨family U W T,hermitian U W T,retrieves U W T ht hn le_rfl (by omega) h⟩

theorem feasible (n : ℕ) (hn : 2 ≤ n) : Feasible ℝ (4*n) (8*n-4) :=
  feasible_restriction (coordinates n).toLinearMap (coordinates n).injective hn

theorem upper (n : ℕ) (hn : 2 ≤ n) : minimum ℝ (4*n) ≤ 8*n-4 :=
  minimum_le (feasible n hn)

theorem with_positive (ht : Function.Injective T) (hn : 3 ≤ n) :
    ∃ M : Family ℝ d (8*n-4), (∀ i, (M i).IsHermitian) ∧ Retrieves M ∧ ∃ i, (M i).PosDef := by
  obtain ⟨U,W,h⟩ := exists_parameters n (2*n) (2*n-4)
  rw [show 8*n-4 = 3*(2*n)+(2*n-4) by omega]
  exact ⟨family U W T,hermitian U W T,retrieves U W T ht (by omega) le_rfl (by omega) h,
    _,scalar_posDef U W T ht ⟨0,by omega⟩⟩

#print axioms retrieves
#print axioms feasible_restriction
#print axioms feasible
#print axioms upper
#print axioms with_positive

end FR11.Hopf.Generic
