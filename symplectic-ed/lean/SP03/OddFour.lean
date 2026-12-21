module
public import SP03.OddTest

/-! The odd-only rank test for the remaining rank-four computation. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open Series.Gauge.Plane.Pole Matching Triple.Census
namespace Split
variable {U : ComplexMat 4}

def score (a : Sample Cut.support U) := (signs (marked a.off)).gainAt

theorem finite_test (a : Sample Cut.support U) (n : ℕ) :
    GenericCount 4 (2176+2*n) ↔
      ∃ d h, score a (d+2) h=n ∧ score a d (h+2)=n := by
  let := (Cut.length (Cut.powers_test Cut.Verify.certificate) Cut.supported a).1
  rw [generic_iff_degree,degree a,Nat.add_right_inj,Nat.mul_right_inj (by decide : 2≠0)]
  exact (signs (marked a.off)).complete n

theorem rank_four (a : Sample Cut.support U) :
    GenericCount 4 31392 ↔
      ∃ d h, score a (d+2) h=14608 ∧ score a d (h+2)=14608 :=
  finite_test a 14608

theorem below (a : Sample Cut.support U) {d h : ℕ}
    (e : score a (d+2) h=score a d h) (k : score a d h < 31744) :
    ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) :=
  refute a (ne_of_lt (lt_of_le_of_lt (Signs.upper (u:=signs (marked a.off)) (d:=d) (h:=h) e) k))

theorem below_iff (a : Sample Cut.support U) :
    edDegree 4 < prediction 4 ↔
      ∃ d h, score a (d+2) h=score a d h ∧ score a d h < 31744 := by
  rw [degree a,SP03.different.1]
  constructor
  · intro k
    let := (Cut.length (Cut.powers_test Cut.Verify.certificate) Cut.supported a).1
    let v := signs (marked a.off)
    obtain ⟨b,t⟩ := v.terminates
    obtain ⟨j,q⟩ := t b le_rfl
    refine ⟨b,j+2,?_,?_⟩
    · exact (q (j+2) (by omega)).trans
        ((Signs.stable (q (j+2) (by omega))).symm.trans (Signs.stable (q j le_rfl)))
    · have z : finrank ℂ (part a) = score a b (j+2) := Signs.stable (q j le_rfl)
      omega
  rintro ⟨d,h,e,k⟩
  have z : finrank ℂ (part a) ≤ score a d h :=
    Signs.upper (u:=signs (marked a.off)) (d:=d) (h:=h) e
  omega

end Split

end SP03.Odd
