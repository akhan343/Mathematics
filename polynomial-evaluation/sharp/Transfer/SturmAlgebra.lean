module
public import Mathlib.Tactic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import TauCeti.Algebra.Polynomial.Sturm.Infinity
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Defs

/-!
# Positive pseudo-division for Sturm queries

The degree-k cancellation multiplies the dividend by the square of
the divisor's leading coefficient. Passing that same positive factor
to the other argument of the next Sturm chain preserves every sign.
No division occurs in the symbolic recurrence.
-/
@[expose] public section
namespace MF25.QE.Sturm
open Polynomial SignType

noncomputable def eliminate (p q : ℝ[X]) (i : ℕ) : ℝ[X] :=
  C q.leadingCoeff * (C q.leadingCoeff * p -
    C (p.coeff (q.natDegree + i)) * (q * X ^ i))

theorem eliminate_degree (p q : ℝ[X]) (i : ℕ) (hq : q ≠ 0)
    (hp : p.degree < ↑(q.natDegree + (i + 1))) :
    (eliminate p q i).degree < ↑(q.natDegree + i) := by
  rw [eliminate,degree_C_mul (leadingCoeff_ne_zero.mpr hq),degree_lt_iff_coeff_zero]
  intro k hk
  rw [coeff_sub,coeff_C_mul,coeff_C_mul]
  rcases hk.eq_or_lt with rfl|hl
  · rw [coeff_mul_X_pow,coeff_natDegree,mul_comm,sub_self]
  · have h₁ := (degree_lt_iff_coeff_zero _ _).mp hp k (by omega)
    have h₂ : (q * X^i).coeff k = 0 := coeff_eq_zero_of_natDegree_lt
      (by rw [natDegree_mul_X_pow i hq]; exact hl)
    rw [h₁,h₂,mul_zero,mul_zero,sub_zero]

theorem eliminate_mod (p q : ℝ[X]) (i : ℕ) (hq : q ≠ 0) :
    eliminate p q i % q = C (q.leadingCoeff * q.leadingCoeff) * (p % q) := by
  have hn := mul_ne_zero (leadingCoeff_ne_zero.mpr hq) (leadingCoeff_ne_zero.mpr hq)
  have hlt : (C (q.leadingCoeff * q.leadingCoeff) * (p % q)).degree < q.degree := by
    rw [degree_C_mul hn]
    exact degree_mod_lt _ hq
  rw [← (mod_eq_self_iff hq).mpr hlt]
  apply mod_eq_of_dvd_sub
  refine ⟨C (q.leadingCoeff * q.leadingCoeff) * (p / q) -
    C q.leadingCoeff * C (p.coeff (q.natDegree + i)) * X ^ i,?_⟩
  rw [EuclideanDomain.mod_eq_sub_mul_div,eliminate,map_mul]
  ring

abbrev Entry := ℕ × SignType

noncomputable def entry (p : ℝ[X]) : Entry := (p.natDegree, sign p.leadingCoeff)

theorem entry_scale {a : ℝ} (ha : 0 < a) (p : ℝ[X]) :
    entry (C a * p) = entry p := by
  rw [entry,entry,natDegree_C_mul ha.ne',leadingCoeff_mul,leadingCoeff_C,
    sign_mul,sign_pos ha,one_mul]

theorem sturm_scale {a : ℝ} (ha : 0 < a) (p q : ℝ[X]) :
    (sturmSeq (C a * p) (C a * q)).map entry = (sturmSeq p q).map entry := by
  rw [sturmSeq_mul_left (C_ne_zero.mpr ha.ne'), List.map_map]
  exact List.map_congr_left fun p _ => entry_scale ha p

def variation (l : List Entry) : ℤ :=
  ((l.map (fun a => a.2 * (-1)^a.1)).signVariations : ℤ) - (l.map Prod.snd).signVariations

theorem variation_entry (l : List ℝ[X]) :
    variation (l.map entry) =
      (TauCeti.Sturm.signVariationsAtBot l : ℤ) - TauCeti.Sturm.signVariationsAtTop l := by
  have top : (l.map entry).map Prod.snd = (l.map leadingCoeff).map sign := by
    rw [List.map_map,List.map_map]
    rfl
  have bot : (l.map entry).map (fun a => a.2 * (-1)^a.1) =
      (l.map (fun p => p.leadingCoeff * (-1)^p.natDegree)).map sign := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro p _
    simp [Function.comp,entry,sign_mul,sign_pow]
  rw [variation,bot,top,List.signVariations_map_sign,List.signVariations_map_sign,
    TauCeti.Sturm.signVariationsAtBot_def,TauCeti.Sturm.signVariationsAtTop_def]

theorem sturm_query (p q : ℝ[X]) :
    variation ((sturmSeq p (q * derivative p)).map entry) = tarskiQuery p q := by
  rw [variation_entry, tarskiQuery_eq_sum]
  exact TauCeti.Sturm.sum_sign_sturmSeq_univ p q

end MF25.QE.Sturm
