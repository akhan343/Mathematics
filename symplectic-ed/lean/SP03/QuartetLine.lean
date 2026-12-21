module
public import SP03.QuartetSeed
public import SP03.FanPlace

/-! The point and direction are fixed under every rational derivation. -/
@[expose] public section
noncomputable section
namespace SP03.Quartet
open Matrix PrimeLift PrimeFiber Matching

def along (t : ℂ) : D := origin+t • direction
open Triple (mirror parity)
open Fan (first)

theorem nz (i : I) : direction i ≠ 0 := by
  rcases i with i|i <;> fin_cases i <;> norm_num [direction,dirZ,fromZ]

theorem plain : Fan.Plain point := by
  intro i
  fin_cases i <;> norm_num [point,xZ,r,fromZ,first]

theorem symmetric : pointᵀ=point ∧ mirror point=point := by
  constructor <;> ext i j <;> rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;> norm_num [point,xZ,r,fromZ,mirror,parity]

set_option maxHeartbeats 20000000 in
theorem critical_at (t : ℂ) : critical (diagonal (along t)) point := by
  rw [polynomial_system,Sp,skew]
  constructor <;> ext i j <;> rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [residual,Matrix.mul_apply,std_blocks,Fin.sum_univ_four,Matrix.one_apply,
      point,xZ,r,fromZ,origin,dZ,direction,dirZ,along,diagonal_apply] <;> ring

theorem rigid (δ : Derivation ℚ ℂ ℂ) (u : ℚ) : δ (u:ℂ) = 0 :=
  δ.map_algebraMap u
theorem scalars (δ : Derivation ℚ ℂ ℂ) : δ r=0 ∧ ∀ x : ℤ, δ (fromZ x)=0 := by
  constructor
  · simpa [r] using rigid δ (1/324)
  · intro x; simp [fromZ]
theorem fixed_point (δ : Derivation ℚ ℂ ℂ) : md δ point=0 := by
  ext i j
  change δ (r * fromZ (xZ i j)) = 0
  rw [Derivation.leibniz,(scalars δ).1,(scalars δ).2,smul_zero,smul_zero,add_zero]

theorem shift {δ : Derivation ℚ ℂ ℂ} {t : ℂ} (h : δ t=1) :
    md δ (diagonal (along t)) = diagonal direction := by
  rw [md_diag]
  congr 1
  funext i
  change δ (r*fromZ (dZ i)+t*fromZ (dirZ i))=_
  rw [map_add,Derivation.leibniz,Derivation.leibniz,h,(scalars δ).1,
    (scalars δ).2,(scalars δ).2,smul_zero,smul_zero,smul_zero,zero_add,zero_add,zero_add,
    smul_eq_mul,mul_one]
  rfl

def family : Fan.Line 3 :=
  ⟨origin,direction,point,plain,symmetric,nz,critical_at,regular,fixed_point,
    fun δ _ => (scalars δ).2 _,fun h => shift h⟩

end SP03.Quartet
