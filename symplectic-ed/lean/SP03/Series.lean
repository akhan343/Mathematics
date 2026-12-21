module
public import SP03.Pivot
public import SP03.DataDeriv
public import Mathlib.RingTheory.HahnSeries.Summable

/-! Coefficient derivations and the Euler derivative on the Hahn field.
Rational exponents allow every finite ramification. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open HahnSeries

abbrev F := HahnSeries ℚ ℂ

instance : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective

variable (a : ℂ) (d : Derivation ℚ ℂ ℂ)

def slope (q : ℚ) (z : ℂ) := a * (q:ℂ) * z + d z

theorem slope_support (x : F) :
    Function.support (fun q => slope a d q (x.coeff q)) ⊆ x.support := by
  intro q h
  rw [mem_support]
  intro z
  exact h (by simp [slope,z])

def coefficientMap : F →ₗ[ℚ] F where
  toFun x := ⟨fun q => slope a d q (x.coeff q), x.isPWO_support.mono (slope_support a d x)⟩
  map_add' x y := by
    ext q
    simp only [slope,coeff_add,map_add,mul_add]
    ring
  map_smul' r x := by
    ext q
    change slope a d q ((r • x).coeff q) = (r • (⟨fun i => slope a d i (x.coeff i),
      x.isPWO_support.mono (slope_support a d x)⟩ : F)).coeff q
    rw [coeff_smul,coeff_smul]
    have e : d (r • x.coeff q) = r • d (x.coeff q) := d.toLinearMap.map_smul r _
    simp only [slope,e]
    simp only [Rat.smul_def]
    ring

theorem coeff_map (x : F) (q : ℚ) :
    (coefficientMap a d x).coeff q = slope a d q (x.coeff q) := rfl

def differentiate : Derivation ℚ F F where
  toLinearMap := coefficientMap a d
  map_one_eq_zero' := by
    ext q
    rw [coeff_map,coeff_one,coeff_zero]
    split <;> simp_all [slope]
  leibniz' x y := by
    rw [smul_eq_mul,smul_eq_mul,mul_comm y]
    ext q
    rw [coeff_map,coeff_mul,coeff_add,coeff_mul_right' (y:=coefficientMap a d y) y.isPWO_support (slope_support a d y),
      coeff_mul_left' (x:=coefficientMap a d x) x.isPWO_support (slope_support a d x)]
    simp only [slope,Finset.mul_sum,map_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [← (Finset.mem_antidiagonal.mp hij).2.2, Rat.cast_add,coeff_map,coeff_map,
      Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    unfold slope
    ring

theorem coeff_diff (x : F) (q : ℚ) :
    (differentiate a d x).coeff q = a * (q:ℂ) * x.coeff q + d (x.coeff q) := rfl

theorem diff_C (z : ℂ) : differentiate a d (C z) = C (d z) := by
  ext q
  rw [coeff_diff]
  change a * (q:ℂ) * (single (0:ℚ) z).coeff q + d ((single (0:ℚ) z).coeff q) =
    (single (0:ℚ) (d z)).coeff q
  simp only [coeff_single]
  split <;> simp_all

def parameter : F := single (1:ℚ) (1:ℂ)

theorem diff_parameter : differentiate a d parameter = C a * parameter := by
  ext q
  rw [coeff_diff]
  change _ = ((single (0:ℚ) a) * parameter).coeff q
  rw [coeff_single_zero_mul]
  simp only [parameter,coeff_single]
  split <;> simp_all
end SP03.Series
end
