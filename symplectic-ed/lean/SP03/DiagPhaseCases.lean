module
public import SP03.DiagPhaseRay

/-! Bookkeeping of all sixteen cases, with separate hypotheses for the point and pole counts. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2500000

open DiagonalLoss Triple.Census Triple.FourSplit Module Odd.Recursion
variable {d : I → ℂ} {V : ComplexMat 4}

/-- Includes the new free-orbit lower bound. These are four external inputs. -/
def Packets (d : I → ℂ) := 8 ≤ Census32.U d ∧ 27 ≤ Census32.V d ∧
   20 ≤ Census32.W d ∧ 314 ≤ Census32.Z d

theorem regular (a : AlgebraicIndependent ℚ d) (p : Packets d) :
    30976 ≤ Nat.card (Reg d) := by
  have k := Census32.census a
  obtain ⟨_,_,_,_⟩ := p
  omega

theorem lower (a : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (p : Packets d)
    (w : Witnesses d V) :
    31392 ≤ edDegree 4 ∧
      (GenericCount 4 31392 → Nat.card (Reg d)=30976 ∧ Nat.card (Esc (ray d V))=416 ∧
      Census32.U d=8 ∧ Census32.V d=27 ∧ Census32.W d=20 ∧ Census32.Z d=314) := by
  have v : AlgebraicIndependent ℚ d := a.comp Sum.inl Sum.inl_injective
  have b := regular v p
  have e := Census32.census v
  obtain ⟨g⟩ := complex_model
  have u := independent_input g (mono_low 1 V) (by rw [part_mono]; exact a)
  have j : Nat.card (Reg d) + Nat.card (Esc (ray d V)) ≤ edDegree 4 :=
    (regular_add_poles (input_reduction d (mono_low 1 V) one_pos) u).2
  have l := poles a w
  obtain ⟨_,_,_,_⟩ := p
  rw [generic_iff_degree]
  exact ⟨by omega,fun t => by omega⟩

theorem odd_lower (a : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (p : Packets d)
    (w : Witnesses d V) {x : Weights 3} (i : AlgebraicIndependent ℚ x) :
    14608 ≤ remainder x := by
  have g := Odd.Recursion.degree i
  rw [Triple.Triangle.ed_three,show 3+1=4 by decide] at g
  have e := (lower a p w).1
  omega

theorem all_cases (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) (p : Packets d)
    (l : 416 ≤ loss d) :
    GenericCount 4 31392 ↔ loss d=416 ∧ finrank ℂ (mirrorMinus d)=750 ∧
      Census32.U d=8 ∧ Census32.V d=27 ∧ Census32.W d=20 ∧ Census32.Z d=314 ∧
      IsReduced (A d) := by
  have k := Diagonal.character_count v f
  rw [Diagonal.generic v f,← Diagonal.reduced_iff v f]
  unfold Census32.units at k ⊢
  obtain ⟨_,_,_,_⟩ := p
  omega

theorem thirteenth (a : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (p : Packets d)
    (w : Witnesses d V) (f : Finite (Fiber d)) (g : GenericCount 4 31392)
    {k : ℕ} (h : loss d = 32*k) :
    k=13 ∧ finrank ℂ (mirrorMinus d)=750 ∧ IsReduced (A d) := by
  obtain ⟨r,q,_,_,_,_,j⟩ := (all_cases (a.comp Sum.inl Sum.inl_injective) f p (penalty a w f)).mp g
  have t : 32*k=(416 : ℕ) := h.symm.trans r
  exact ⟨by omega,q,j⟩

end SP03.Series.DiagPhase
end
