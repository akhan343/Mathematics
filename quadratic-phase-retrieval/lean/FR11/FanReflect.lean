module
public import FR11.FanParity
public import FR11.HopfBudget

/-! # The exact cost of equivariance under one coordinate reflection -/
@[expose] public section
noncomputable section
namespace FR11.Fan
open Module Matrix
variable {d m n : ℕ}

/-- The lower bound by powers of two is strictly larger than d for d ≥ 3. -/
theorem strict_minimum (hd : 3 ≤ d) : d < minimum ℝ d := by
  have hp := Nat.log_pos (b := 2) (n := d-1) (by decide) (by omega)
  obtain ⟨e,he⟩ : ∃ e, Nat.log 2 (d-1) = e+1 := ⟨_,(Nat.succ_pred_eq_of_pos hp).symm⟩
  have h₁ := Nat.pow_log_le_self 2 (show d-1 ≠ 0 by omega)
  have h₂ := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (d-1)
  rw [he] at h₁
  rw [pow_succ,he] at h₂
  exact lt_of_lt_of_le (by omega) (lower_power e (by omega))

namespace Reflection
open Hopf.Generic

theorem missing_value (A : Family ℝ d m) (hd : d < m) :
    ∃ q : Fan.Vec m, ∀ x, outputs A x x ≠ q := by
  let N := m*(d*d) + 1
  obtain ⟨q,hq⟩ := exists_independent (Fin N × Fin m)
  by_contra! hs
  choose x hx using fun i => hs (fun j => q (i,j))
  have ca : Cost (m*(d*d)) (fun K => ∀ i j l, A i j l ∈ K) := by
    apply Cost.allFin
    intro i
    apply Cost.allFin
    intro j
    simpa using Cost.allFin (P := fun l K => A i j l ∈ K) (fun l => Cost.one _)
  have cx : Cost (N*d) (fun K => ∀ i j, x i j ∈ K) := by
    apply Cost.allFin
    intro i
    simpa using Cost.allFin (P := fun j K => x i j ∈ K) (fun j => Cost.one _)
  have cc : Cost (m*(d*d)+N*d) (fun K => ∀ i, q i ∈ K) := by
    apply (ca.merge cx).map
    rintro K ⟨hA,hx'⟩ ⟨i,j⟩
    rw [show q (i,j) = outputs A (x i) (x i) j from (congrFun (hx i) j).symm]
    change (∑ a, x i a * ∑ b, A j a b * x i b) ∈ K
    exact K.sum_mem (fun a _ => K.mul_mem (hx' i a)
      (K.sum_mem (fun b _ => K.mul_mem (hA _ _ _) (hx' i b))))
  have hb := independent_lower hq cc
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hb
  have hh := Nat.mul_le_mul_left N hd
  rw [Nat.mul_succ N d] at hh
  omega

end Reflection

def flipFirst (x : Vec (d+1)) : Vec (d+1) :=
  Fin.cons (α := fun _ => ℝ) (-x 0) (Fin.tail x)

def reflection (d m : ℕ) : Prop :=
  ∃ A : Family ℝ (d+1) m, (∀ j, (A j).IsHermitian) ∧ Retrieves A ∧
  ∃ E : Vec m →ₗ[ℝ] Vec m, ∀ x y, E (outputs A x y) = outputs A (flipFirst x) (flipFirst y)

theorem reflection_lower (hh : reflection d m) : minimum ℝ d + d ≤ m := by
  obtain ⟨A,hA,h,E,he⟩ := hh
  let L : Vec (d+1) →ₗ[ℝ] ℝ := LinearMap.proj 0
  have hu : d ≤ finrank ℝ L.ker := by
    have hg := L.finrank_range_add_finrank_ker
    have hk := L.range.finrank_le
    rw [show finrank ℝ (Vec (d+1)) = d+1 by simp [Vec]] at hg
    rw [Module.finrank_self] at hk
    omega
  let z : Vec (d+1) := Pi.single 0 1
  have hz : z ≠ 0 := by simp [z]
  have hx (x) (h : x ∈ L.ker) : flipFirst x = x := by
    change x 0 = 0 at h
    unfold flipFirst
    rw [show -x 0 = x 0 by rw [h,neg_zero],Fin.cons_self_tail]
  have hn : flipFirst z = -z := by
    funext i
    cases i using Fin.cases <;> simp [flipFirst,z,Fin.tail]
  refine (Nat.add_le_add_left hu _).trans (parity_general A hA h L.ker hu z hz E ?_ ?_)
  · intro x hl y hr
    rw [he,hx _ hl,hx _ hr]
  · intro x hl
    rw [he,hx _ hl,hn]
    funext i
    exact congrArg (fun w => x ⬝ᵥ w) (mulVec_neg z (A i)) |>.trans (dotProduct_neg _ _)

namespace Reflection
variable (A : Family ℝ d m) (q : Vec m)

def cut (x : Vec (d+1)) : Vec d := fun i => x i.succ

theorem cut_zero {x : Vec (d+1)} (hx : x 0 = 0) (hy : cut x = 0) : x = 0 := by
  funext i
  cases i using Fin.cases with
  | zero => exact hx
  | succ i => exact congrFun hy i

def extension (x y : Vec (d+1)) : Vec (m+d) :=
  Fin.append (outputs A (cut x) (cut y) + (x 0*y 0) • q)
    (x 0 • cut y + y 0 • cut x)

theorem ext_symm (hA : ∀ i, (A i).IsHermitian) (x y : Vec (d+1)) :
    extension A q x y = extension A q y x := by
  have hs : outputs A (cut x) (cut y) = outputs A (cut y) (cut x) :=
    funext fun i => bilinear_symm (hA i) _ _
  unfold extension
  rw [hs,mul_comm (x 0),add_comm (x 0 • _)]

theorem ext_add (x y z : Vec (d+1)) :
    extension A q (x+y) z = extension A q x z + extension A q y z := by
  have he : cut (x+y) = cut x + cut y := rfl
  have ha : outputs A (cut x + cut y) (cut z) = outputs A (cut x) (cut z) + outputs A (cut y) (cut z) :=
    funext fun _ => add_dotProduct _ _ _
  funext i
  cases i using Fin.addCases <;>
    simp only [extension,he,ha,Fin.append_left,Fin.append_right,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,add_mul,mul_add] <;> ring

theorem ext_scale (a : ℝ) (x y : Vec (d+1)) :
    extension A q (a • x) y = a • extension A q x y := by
  have he : cut (a • x) = a • cut x := rfl
  have ha : outputs A (a • cut x) (cut y) = a • outputs A (cut x) (cut y) :=
    funext fun _ => smul_dotProduct _ _ _
  funext i
  cases i using Fin.addCases <;>
    simp only [extension,he,ha,Fin.append_left,Fin.append_right,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul] <;> ring

theorem ext_regular (hA : ∀ i, (A i).IsHermitian) (h : Retrieves A)
    (hq : ∀ x, outputs A x x ≠ q) (x y : Vec (d+1))
    (he : extension A q x y = 0) : x = 0 ∨ y = 0 := by
  have hb : outputs A (cut x) (cut y) + (x 0*y 0) • q = 0 := by
    funext i
    simpa only [extension,Fin.append_left,Pi.zero_apply] using congrFun he (Fin.castAdd d i)
  have hc : x 0 • cut y + y 0 • cut x = 0 := by
    funext i
    simpa only [extension,Fin.append_right,Pi.zero_apply] using congrFun he (Fin.natAdd m i)
  by_cases hx : x 0 = 0
  · by_cases hy : y 0 = 0
    · rw [hx,zero_mul,zero_smul,add_zero] at hb
      exact ((retrieves_iff_nonsingular hA).mp h _ _ (fun i => congrFun hb i)).imp
        (cut_zero hx) (cut_zero hy)
    rw [hx,zero_smul,zero_add] at hc
    exact Or.inl (cut_zero hx ((smul_eq_zero.mp hc).resolve_left hy))
  by_cases hy : y 0 = 0
  · rw [hy,zero_smul,add_zero] at hc
    exact Or.inr (cut_zero hy ((smul_eq_zero.mp hc).resolve_left hx))
  exfalso
  apply hq ((x 0)⁻¹ • cut x)
  funext j
  have h₁ := congrFun hb j
  change cut x ⬝ᵥ (A j *ᵥ cut y) + x 0 * y 0 * q j = 0 at h₁
  have h₂ : cut x ⬝ᵥ (A j *ᵥ (x 0 • cut y + y 0 • cut x)) = 0 := by
    rw [hc,mulVec_zero,dotProduct_zero]
  rw [mulVec_add,mulVec_smul,mulVec_smul,dotProduct_add,dotProduct_smul,dotProduct_smul] at h₂
  simp only [smul_eq_mul] at h₂
  have h₃ : cut x ⬝ᵥ (A j *ᵥ cut x) = (x 0)^2 * q j := by
    apply mul_left_cancel₀ hy
    linear_combination h₂ - x 0 * h₁
  simp only [outputs,smul_dotProduct,mulVec_smul,dotProduct_smul,smul_eq_mul,h₃]
  field_simp

def op (m d : ℕ) : Vec (m+d) →ₗ[ℝ] Vec (m+d) where
  toFun u := Fin.append (fun j => u (Fin.castAdd d j)) (fun j => -u (Fin.natAdd m j))
  map_add' u v := by funext i; cases i using Fin.addCases <;> simp [add_comm]
  map_smul' a u := by funext i; cases i using Fin.addCases <;> simp

theorem ext_commutes (x y : Vec (d+1)) :
    op m d (extension A q x y) = extension A q (flipFirst x) (flipFirst y) := by
  have hc (u : Vec (d+1)) : cut (flipFirst u) = cut u := by
    funext i; simp [flipFirst,cut,Fin.tail]
  have hz (u : Vec (d+1)) : flipFirst u 0 = -u 0 := by simp [flipFirst]
  funext i
  cases i using Fin.addCases <;>
    simp [op,extension,hc,hz,add_comm]

theorem upper (hA : ∀ i, (A i).IsHermitian) (h : Retrieves A) (hd : d < m) :
    reflection d (m+d) := by
  obtain ⟨v,hv⟩ := missing_value A hd
  have hs := ext_symm A v hA
  refine ⟨_,matrices_hermitian hs,matrices_retrieves hs
    (ext_add A v) (ext_scale A v) (ext_regular A v hA h hv),op m d,?_⟩
  have he (x y) : outputs (matrices (extension A v)) x y = extension A v x y :=
    funext fun i => matrices_apply hs (ext_add A v) (ext_scale A v) x y i
  intro x y
  rw [he,he,ext_commutes]

end Reflection

theorem reflection_exact (hd : 3 ≤ d) :
    IsLeast {m | reflection d m} (minimum ℝ d + d) := by
  obtain ⟨A,hA,h⟩ := minimum_feasible (𝕜 := ℝ) (d := d)
  exact ⟨Reflection.upper A hA h (strict_minimum hd),fun _ hm => reflection_lower hm⟩

theorem reflection_seven : IsLeast {m | reflection 6 m} 16 := by
  simpa [exact_six] using reflection_exact (d := 6) (by decide)

#print axioms strict_minimum
#print axioms Reflection.missing_value
#print axioms reflection_lower
#print axioms Reflection.ext_regular
#print axioms Reflection.upper
#print axioms reflection_exact
#print axioms reflection_seven

end FR11.Fan

namespace FR11.Fan.Reflection
open Polynomial

/-- The first-degree monomial is missed by the diagonal of the paired product. -/
def missed : Vec 10 := unpair 5 (coeffs 2 (X : ℂ[X]))

theorem missed_value (x : Vec 6) : outputs (pairedFamily 2) x x ≠ missed := by
  intro h
  let u := pair 3
  let v := unpair 5
  have he (x y : Vec 6) :
      outputs (pairedFamily 2) x y = convolution 2 u v x y :=
    funext fun j => matrices_apply (convolution_symm 2 u v) (convolution_add 2 u v)
      (convolution_smul 2 u v) x y j
  rw [he] at h
  let p := toPoly 2 (u x)
  have hp : coeffs 2 (p*p) = coeffs 2 (X : ℂ[X]) := unpair_inj 5 h
  have h₀ : (p*p).coeff 0 = (X : ℂ[X]).coeff 0 := congrFun hp 0
  have h₁ : (p*p).coeff 1 = (X : ℂ[X]).coeff 1 := congrFun hp 1
  simp [mul_coeff_zero] at h₀
  simp [mul_coeff_one,h₀] at h₁

def family : Family ℝ 7 16 := matrices (extension (pairedFamily 2) missed)

theorem hermitian : ∀ i, (family i).IsHermitian :=
  matrices_hermitian (ext_symm _ _ (family_hermitian 2 (pair 3) (unpair 5)))

theorem retrieves : Retrieves family := by
  have hA := family_hermitian 2 (pair 3) (unpair 5)
  have h := family_retrieves 2 (pair 3) (unpair 5) (pair_inj 3) (unpair_inj 5)
  exact matrices_retrieves (ext_symm _ _ hA) (ext_add _ _) (ext_scale _ _)
    (ext_regular _ missed hA h missed_value)

theorem equivariance (x y : Vec 7) :
    op 10 6 (outputs family x y) = outputs family (flipFirst x) (flipFirst y) := by
  have he (x y) : outputs family x y = extension (pairedFamily 2) missed x y :=
    funext fun j => matrices_apply
      (ext_symm _ _ (family_hermitian 2 (pair 3) (unpair 5))) (ext_add _ _) (ext_scale _ _) x y j
  rw [he,he,ext_commutes]

#print axioms missed_value
#print axioms hermitian
#print axioms retrieves
#print axioms equivariance

end FR11.Fan.Reflection
