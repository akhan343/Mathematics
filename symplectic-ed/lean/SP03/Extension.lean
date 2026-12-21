module
public import SP03.NoEscape
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.Algebraic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Extension of the order comparison to an overfield. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open HahnSeries

def ring : ValuationSubring F := ⟨integral,ordered⟩

variable {L : Type} [Field L] [Algebra F L]
local notation "ι" => algebraMap F L

def Extends (V : ValuationSubring L) : Prop :=
  ∀ x : F, V.valuation (ι x) ≤ 1 ↔ x ∈ integral

theorem extend (L : Type) [Field L] [Algebra F L] :
    ∃ V : ValuationSubring L, Extends V := by
  let f : ring →+* L := (algebraMap F L).comp ring.subtype
  obtain ⟨V,h,l⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨V, fun x => ?_⟩
  rw [V.valuation_le_one_iff]
  refine ⟨fun k => ?_,fun b => h ⟨x,b⟩⟩
  by_contra bad
  have n : x ≠ 0 := fun e => bad (e.symm ▸ integral.zero_mem)
  let a : ring := ⟨x⁻¹,(ordered _).resolve_left bad⟩
  have u : IsUnit a := by
    apply l.map_nonunit
    refine isUnit_iff_exists_inv.mpr ⟨⟨_,k⟩, Subtype.ext ?_⟩
    change algebraMap F L x⁻¹ * algebraMap F L x = 1
    rw [← map_mul,inv_mul_cancel₀ n,map_one]
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp u
  have e : x⁻¹ * (b:F) = 1 := congrArg Subtype.val hb
  exact bad ((inv_mul_eq_one₀ n).mp e ▸ b.property)

def term (q : ℚ) : F := single q 1
theorem term_ne (q : ℚ) : term q ≠ 0 := single_ne_zero one_ne_zero
theorem term_order (q : ℚ) : (term q).order = q := order_single one_ne_zero

variable {V : ValuationSubring L} (h : Extends V)
local notation "v" => V.valuation

include h
theorem cmp {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (ι x) ≤ v (ι y) ↔ y.order ≤ x.order := by
  have pos : 0 < v (ι y) := by rw [pos_iff_ne_zero]; simp [hy]
  rw [← div_le_one₀ pos,← map_div₀,← map_div₀,h]
  change x/y ∈ band 0 ↔ _
  rw [band_iff,Int.cast_zero,← le_order_iff_forall (div_ne_zero hx hy)]
  have e := order_mul hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy,order_one] at e
  rw [div_eq_mul_inv,order_mul hx (inv_ne_zero hy)]
  constructor <;> intro b <;> linarith

theorem cmp_lt {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (ι x) < v (ι y) ↔ y.order < x.order := by
  rw [← not_le,cmp h hy hx,not_le]

theorem level {x : F} (hx : x ≠ 0) : v (ι x) = v (ι (term x.order)) := by
  rw [le_antisymm_iff,cmp h hx (term_ne _),cmp h (term_ne _) hx,term_order]
  simp

theorem lower {q : ℚ} {x : F} :
    v (ι x) < v (ι (term q)) ↔ ∀ i ≤ q, x.coeff i = 0 := by
  by_cases z : x = 0
  · simp [z,pos_iff_ne_zero,term_ne]
  rw [cmp_lt h z (term_ne _),term_order]
  refine ⟨fun e i le => coeff_eq_zero_of_lt_order (le.trans_lt e),fun e => ?_⟩
  exact lt_of_not_ge fun l => z (coeff_order_eq_zero.mp (e _ l))

theorem value_level {x : L} (a : IsAlgebraic F x) (n : x ≠ 0) :
    ∃ q, v x = v (ι (term q)) := by
  obtain ⟨k,r,hk,_,e⟩ := Valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic v a
  have rn : r ≠ 0 := by
    intro l
    rw [l,map_zero,map_zero] at e
    exact pow_ne_zero _ (by simp [n]) e
  refine ⟨r.order/k,(pow_left_inj₀ zero_le zero_le hk.ne').mp ?_⟩
  rw [e,level h rn,← map_pow,← map_pow]
  have eq : k • (r.order / (k:ℚ)) = r.order := by
    rw [nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast hk.ne')]
  simp only [term,single_pow,eq,one_pow]

theorem approx_coeff {x : F} (b : v (ι x) ≤ 1) :
    v (ι x - ι (C (x.coeff 0))) < 1 := by
  rw [← map_sub]
  have e : term 0 = 1 := rfl
  have k : v (ι (term 0)) = 1 := by rw [e,map_one,map_one]
  rw [← k,lower h]
  intro q l
  rw [coeff_sub,sub_eq_zero]
  change _ = (single (0:ℚ) (x.coeff 0)).coeff q
  rw [coeff_single]
  split
  · subst q; rfl
  · exact band_iff.mp (show x ∈ band 0 from (h x).mp b) q (by simpa using lt_of_le_of_ne l ‹_›)

end SP03.Series
end
