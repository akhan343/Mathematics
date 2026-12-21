module
public import SP03.JetFinite
public import SP03.JetRight

/-! The right form equation shortens the coefficient window by two pole orders. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet.RightFinite
open Matrix
variable {m : ℕ} {s k : ℕ} {a : ℚ} {D V : ComplexMat m}

abbrev Index (s k : ℕ) := Fin (s+3*k+1)
abbrev series (a : ℚ) (s k : ℕ) (A : Index s k → ComplexMat m) :=
  FiniteCore.series true a s k A
abbrev row (s k : ℕ) (D V : ComplexMat m) (A : Index s k → ComplexMat m) :=
  FiniteCore.row true s k D V A
abbrev check (s k : ℕ) (D V : ComplexMat m) (A : Index s k → ComplexMat m) :=
  FiniteCore.check true s k D V A

variable {A : Index s k → ComplexMat m}
theorem check_iff (ha : 0 < a) :
    check s k D V A ↔ low (((s:ℚ) + k + 1)*a)
      (rightEqs (datum D + mono (s*a) V) (series a s k A)) :=
  FiniteCore.check_iff (right:=true) (s:=s) (k:=k) ha

theorem verified (ha : 0 < a) (h : check s k D V A) :
    low (-(k:ℚ)*a) (series a s k A) ∧
    part (-(k:ℚ)*a) (series a s k A) = A 0 ∧
    low (((s:ℚ) + k + 1)*a) (rightEqs (datum D + mono (s*a) V) (series a s k A)) :=
  ⟨FiniteCore.series_low (right:=true) (s:=s) (k:=k) ha A,
    FiniteCore.series_head (right:=true) (s:=s) (k:=k) ha A,(check_iff ha).mp h⟩

#print axioms verified
#print axioms check_iff
end SP03.Series.Jet.RightFinite
end

