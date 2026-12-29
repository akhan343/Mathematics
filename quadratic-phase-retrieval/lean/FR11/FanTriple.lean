module
public import FR11.FanRecursion
public import FR11.HopfGeneric

/-!
# A sharp infinite family with a triple of rows sharing a kernel

For r=2^s ≥ 4, in dimensions r+3 and r+4, exactly 2r+4 measurements
are required if three rows have common kernel of dimension at least r.
The lower bound holds also for any surjective recombination into three
outputs. No quaternionic structure is imposed by the lower bound.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
open Module Matrix
variable {d m t r n k b : ℕ}

def sparse (d r t m : ℕ) : Prop :=
  ∃ A : Family ℝ d m, (∀ j, (A j).IsHermitian) ∧ Retrieves A ∧ CommonKernel A r t

theorem sparse_min {d r t m : ℕ} (hm : sparse d r t m) (hd : r+2 ≤ d)
    (ht : t < minimum ℝ (d-r)) (e : ℕ) (hr : r = 2^(e+1))
    (he : m = 2*r+1+t) : IsLeast {j | sparse d r t j} m := by
  refine ⟨hm,?_⟩
  rintro j ⟨A,hA,h,hc⟩
  rw [he]
  exact recursive_bound hA h hd hc ht e hr

theorem kernel_budget {X Y : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (L : X →ₗ[ℝ] Y) (hd : r+finrank ℝ Y ≤ finrank ℝ X) : r ≤ finrank ℝ L.ker := by
  have := L.range.finrank_le
  have := L.finrank_range_add_finrank_ker
  omega

namespace Triple
open Hopf Hopf.Four Hopf.Generic

def idx (b : ℕ) (i : Fin k) : Fin 3 ↪ Fin (3*k+b) where
  toFun j := (index k b).symm (.inl (i,j))
  inj' _ _ h := congrArg Prod.snd (Sum.inl.inj ((index k b).symm.injective h))

def value (a : Generic.Vec n) : Generic.Vec n →ₗ[ℝ] V where
  toFun := eval a
  map_add' := eval_vec_add a
  map_smul' t X := eval_vec_smul a X t

def realpart : V →ₗ[ℝ] ℝ where
  toFun z := z.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def imaginary : V →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun z := (z.imI,z.imJ,z.imK)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem at_block (A : Fin k → Generic.Vec n) (D : Fin b → Generic.Vec n)
    (T : Fan.Vec d →ₗ[ℝ] Generic.Vec n) (i : Fin k)
    (x y : Fan.Vec d) (hy : eval (A i) (T y) = 0) :
    select (idx b i) (outputs (Generic.family A D T) x y) = 0 := by
  funext j
  change x ⬝ᵥ (matrices (Generic.B A D T) ((index k b).symm (.inl (i,j))) *ᵥ y) = 0
  rw [matrices_apply (B_comm A D T) (B_add A D T) (B_scale A D T)]
  simp only [Generic.B, Equiv.apply_symm_apply,output,Sum.elim_inl,hy,Hopf.cross]
  fin_cases j <;> simp [triple]

theorem of_block (A : Fin k → Generic.Vec n) (D : Fin b → Generic.Vec n)
    (T : Fan.Vec d →ₗ[ℝ] Generic.Vec n) (i : Fin k) (hT : Function.Injective T)
    (hn : 2 ≤ n) (hk : 2*n ≤ k) (hb : 8*n-4 ≤ 3*k+b)
    (h : AlgebraicIndependent ℚ (parameters A D))
    {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (L : Fan.Vec d →ₗ[ℝ] X) (hd : r + finrank ℝ X ≤ d)
    (hL : ∀ y, L y = 0 → eval (A i) (T y) = 0) : sparse d r 3 (3*k+b) := by
  refine ⟨Generic.family A D T,Generic.hermitian _ _ _,
    Generic.retrieves A D T hT hn hk hb h,
    L.ker,kernel_budget L (by simpa [Fan.Vec] using hd),
    select (idx b i),select_onto _,fun x y hy => at_block _ _ _ _ _ _ (hL y hy)⟩

theorem full (n : ℕ) (hn : 2 ≤ n) : sparse (4*n) (4*n-4) 3 (8*n-4) := by
  obtain ⟨A,D,h⟩ := exists_parameters n (2*n) (2*n-4)
  rw [show 8*n-4 = 3*(2*n)+(2*n-4) by omega]
  let i : Fin (2*n) := ⟨0,by omega⟩
  exact of_block A D (coordinates n).toLinearMap i (coordinates n).injective
    hn le_rfl (by omega) h ((value (A i)).comp (coordinates n).toLinearMap)
    (by rw [Quaternion.finrank_eq_four]; omega) (fun _ h => h)

theorem hyperplane (n : ℕ) (hn : 2 ≤ n) : sparse (4*n-1) (4*n-4) 3 (8*n-4) := by
  obtain ⟨A,D,h⟩ := exists_parameters n (2*n) (2*n-4)
  rw [show 8*n-4 = 3*(2*n)+(2*n-4) by omega]
  let i : Fin (2*n) := ⟨0,by omega⟩
  let H := realpart.comp (value (A i))
  have hk : finrank ℝ (Fan.Vec (4*n-1)) ≤ finrank ℝ H.ker := by
    apply kernel_budget
    simp [Fan.Vec,Generic.Vec,finrank_pi_fintype,V,Quaternion.finrank_eq_four]
    omega
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp hk
  let T := H.ker.subtype.comp f
  refine of_block A D T i (Subtype.val_injective.comp hf)
    hn le_rfl (by omega) h (imaginary.comp ((value (A i)).comp T))
    (by simp [finrank_prod]; omega) (fun y hy => ?_)
  exact QuaternionAlgebra.ext (show (eval (A i) (T y)).re = 0 from (f y).property)
    (congrArg Prod.fst hy) (congrArg (fun z => z.2.1) hy) (congrArg (fun z => z.2.2) hy)

end Triple

theorem triple_full (e : ℕ) (hr : r = 2^(e+2)) :
    IsLeast {m | sparse (r+4) r 3 m} (2*r+4) := by
  have h := Triple.full (2^e+1) (Nat.succ_le_succ (by positivity : 0 < (2:ℕ)^e))
  rw [pow_add] at hr
  rw [show 4*(2^e+1) = r+4 by omega,show r+4-4 = r by omega,
    show 8*(2^e+1)-4 = 2*r+4 by omega] at h
  apply sparse_min h (by omega) _ (e+1) (by rw [hr,← pow_add]) (by omega)
  exact lt_of_lt_of_le (by decide : 3 < 2*2^(0+1)+1) (lower_power 0 (by omega))

theorem triple_hyperplane (e : ℕ) (hr : r = 2^(e+2)) :
    IsLeast {m | sparse (r+3) r 3 m} (2*r+4) := by
  have h := Triple.hyperplane (2^e+1) (Nat.succ_le_succ (by positivity : 0 < (2:ℕ)^e))
  rw [pow_add] at hr
  rw [show 4*(2^e+1)-1 = r+3 by omega,show 4*(2^e+1)-4 = r by omega,
    show 8*(2^e+1)-4 = 2*r+4 by omega] at h
  apply sparse_min h (by omega) _ (e+1) (by rw [hr,← pow_add]) (by omega)
  exact lt_of_lt_of_le (by decide : 3 < 2*2^(0+1)+1) (lower_power 0 (by omega))

theorem triple_seven : IsLeast {m | sparse 7 4 3 m} 12 := triple_hyperplane 0 rfl
theorem triple_eight : IsLeast {m | sparse 8 4 3 m} 12 := triple_full 0 rfl

#print axioms Triple.of_block
#print axioms Triple.full
#print axioms Triple.hyperplane
#print axioms triple_hyperplane
#print axioms triple_full
#print axioms triple_seven
#print axioms triple_eight

end FR11.Fan
