module
public import SP03.MergeLimit
public import SP03.PackBase

/-! A submultiplicative majorant for the first 26 Taylor coefficients. Only rational inequalities are used. -/
@[expose] public section
namespace SP03.Merge.Pack
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000


noncomputable section
open Finset Polynomial

def wt (p : ℤ[X]) (i : ℕ) : ℚ := |(p.coeff i : ℚ)| / 512^i
def mass (p : ℤ[X]) : ℚ := ∑ i ∈ range 26, wt p i

theorem wt_nonneg (p : ℤ[X]) (i : ℕ) : 0 ≤ wt p i := by unfold wt; positivity
theorem mass_nonneg (p : ℤ[X]) : 0 ≤ mass p :=
  sum_nonneg fun i _ => wt_nonneg p i

theorem mass_add (p q : ℤ[X]) : mass (p+q) ≤ mass p + mass q := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [wt,wt,wt,coeff_add,Int.cast_add,← add_div]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)

theorem mass_neg (p : ℤ[X]) : mass (-p)=mass p := by simp [mass,wt]

theorem wt_mul (p q : ℤ[X]) (k : ℕ) :
    wt (p*q) k ≤ ∑ ij ∈ antidiagonal k, wt p ij.1 * wt q ij.2 := by
  rw [wt,coeff_mul,Int.cast_sum]
  refine le_trans (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [sum_div]
  apply le_of_eq
  refine sum_congr rfl fun x h => ?_
  rw [wt,wt,div_mul_div_comm,← pow_add,mem_antidiagonal.mp h,Int.cast_mul,abs_mul]

theorem mass_mul (p q : ℤ[X]) : mass (p*q) ≤ mass p * mass q := by
  unfold mass
  refine le_trans (sum_le_sum fun i _ => wt_mul p q i) ?_
  let s := (range 26).sigma (fun i => antidiagonal i)
  let f : ℕ × ℕ → ℚ := fun x => wt p x.1 * wt q x.2
  have h : Set.InjOn (fun a : Σ _ : ℕ, ℕ × ℕ => a.2) ↑s := by
    rintro ⟨i,x⟩ a ⟨j,y⟩ b (rfl : x=y)
    simp [s] at a b
    congr 1; exact a.2.symm.trans b.2
  have sub : s.image Sigma.snd ⊆ range 26 ×ˢ range 26 := by
    intro x u
    obtain ⟨⟨i,z⟩,m,rfl⟩ := mem_image.mp u
    simp [s] at m
    simp only [mem_product,mem_range]
    omega
  rw [sum_mul_sum]
  rw [show (∑ i ∈ range 26, ∑ j ∈ range 26, wt p i * wt q j) =
    ∑ x ∈ range 26 ×ˢ range 26, f x from (sum_product _ _ f).symm]
  rw [sum_sigma']
  refine le_trans (le_of_eq (sum_image h (f:=f)).symm) ?_
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
    mul_nonneg (wt_nonneg _ _) (wt_nonneg _ _)

theorem mass_C (x : ℤ) : mass (C x) = |(x:ℚ)| := by
  simp only [mass,wt,coeff_C]; simp [apply_ite,ite_div]

theorem mass_one : mass 1=1 := by simpa using mass_C 1

theorem mass_X_pow (k : ℕ) : mass (X^k) ≤ 1 := by
  simp [mass,wt,coeff_X_pow,apply_ite,ite_div]
  split
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℚ)≤512))
  · simp

theorem mass_linear (x : ℤ) : mass (X*C x)= |(x:ℚ)| / 512 := by
  simp [mass,wt,coeff_X,apply_ite,ite_div,ite_mul]

theorem mass_scale (p : ℤ[X]) (a : ℕ) : mass (C (a:ℤ)*p)=(a:ℚ)*mass p := by
  simp only [mass,wt,coeff_C_mul,Int.cast_mul,Int.cast_natCast,abs_mul,
    Nat.abs_cast,mul_div_assoc,mul_sum]

theorem coefficient_bound (p : ℤ[X]) (i : ℕ) (h : i<26) :
    |(p.coeff i:ℚ)| ≤ mass p * 512^i := by
  apply (div_le_iff₀ (by positivity : 0<(512:ℚ)^i)).mp
  exact single_le_sum (f:=wt p) (fun j _ => wt_nonneg p j) (mem_range.mpr h)

end
end SP03.Merge.Pack
