module
public import SP03.ConeProbe
public import SP03.PriceOrder

/-! The order of a shifted linear functional is the truncated matrix order,
including the tie. The first coefficient is fixed under an Euler derivation. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open Matrix Gauge.Plane.Pole DiagPhase DiagonalLoss
set_option maxHeartbeats 3000000

variable {d : Idx 4 → ℂ} {X E V L : M} {U Z : HF} {r t q : ℚ} {δ : Derv}

open HahnSeries

def reading (t : ℚ) (L : M) (Z : HF) : F := HahnSeries.single t 1 + pairing (datum L) Z

theorem reading_coeff (t s : ℚ) (L : M) (Z : HF) :
    (reading t L Z).coeff s =
      (if s=t then 1 else 0) + pairing (part s Z) L := by
  have b : pairing (datum L) Z=pairing Z (datum L) := by
    rw [pairing,pairing,← trace_transpose ((datum L)ᵀ * Z),transpose_mul,transpose_transpose]
  rw [reading,coeff_add,b,BoundaryRoute.datum_pair,coeff_single]
  simp [eq_comm]

theorem empty_pair (L : M) : pairing (0:M) L=0 := by
  rw [pairing,transpose_zero,Matrix.zero_mul,trace_zero]

theorem reading_order (ht : t<0) (v : Sees L Z) :
    reading t L Z ≠ 0 ∧ (reading t L Z).order=cost t Z := by
  suffices w : (reading t L Z).coeff (cost t Z) ≠ 0 ∧
      ∀ r < cost t Z, (reading t L Z).coeff r=0 from
    ⟨ne_zero_of_coeff_ne_zero w.1,order_at w.1 w.2⟩
  by_cases l : low 0 Z
  · rw [cost_zero ht l,reading_coeff,low_iff.mp l _ ht,empty_pair,ite_eq_left rfl,add_zero]
    refine ⟨one_ne_zero,fun r u => ?_⟩
    rw [reading_coeff,low_iff.mp l _ (u.trans ht),empty_pair,ite_eq_right u.ne,zero_add]
  have n : Z≠0 := by rintro rfl; exact l (fun _ _ _ _ => rfl)
  obtain ⟨q,j,y⟩ := leading n
  rw [cost_first j y]
  refine ⟨?_,fun r u => ?_⟩
  · rcases lt_trichotomy t q with a|a|a
    · rw [min_eq_left a.le,reading_coeff,low_iff.mp j _ a,empty_pair,ite_eq_left rfl,add_zero]
      exact one_ne_zero
    · subst t
      rw [min_self,reading_coeff,ite_eq_left rfl,add_comm,Ne,← eq_neg_iff_add_eq_zero]
      exact (v q y).2
    rw [min_eq_right a.le,reading_coeff,ite_eq_right a.ne,zero_add]
    exact (v q y).1
  have z := lt_min_iff.mp u
  rw [reading_coeff,low_iff.mp j _ z.2,empty_pair,ite_eq_right z.1.ne,zero_add]

def Rigid (δ : Derv) (Z : HF) :=
  ∀ q : ℚ, q<0 → low q Z → part q Z≠0 → md δ (part q Z)=0

theorem reading_rigid (ht : t<0) (v : Sees L Z) (z : Rigid δ Z) (l : md δ L=0) :
    δ (reading t L Z).leadingCoeff=0 := by
  have k : md δ (part (cost t Z) Z)=0 := by
    by_cases h : low 0 Z
    · rw [cost_zero ht h,low_iff.mp h _ ht,md_nil]
    obtain ⟨q,j,y⟩ := leading (show Z≠0 by rintro rfl; exact h (fun _ _ _ _ => rfl))
    rw [cost_first j y]
    rcases lt_or_ge t q with a|a
    · rw [min_eq_left a.le,low_iff.mp j _ a,md_nil]
    rw [min_eq_right a]
    exact z q (a.trans_lt ht) j y
  rw [leadingCoeff_eq,(reading_order ht v).2,reading_coeff,map_add,md_pairing,k,l,empty_pair]
  split <;> simp [pairing]

theorem fixed_product {ι : Type} (s : Finset ι) (f : ι → F)
    (w : ∀ i, δ (f i).leadingCoeff=0) : δ (∏ i ∈ s, f i).leadingCoeff=0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.prod_insert h,HahnSeries.leadingCoeff_mul,Derivation.leibniz,w,ih,
      smul_zero,smul_zero,add_zero]

#print axioms reading_order
#print axioms reading_rigid

end SP03.Series.PoleVariation
end
