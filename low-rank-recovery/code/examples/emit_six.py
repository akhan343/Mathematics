"""Emit the sparse measurements and a right inverse for the Lean proof.

Usage: python3 code/examples/emit_six.py > lean/RA17/Six/Rows.lean
Lean checks all claimed properties without trusting this conversion.
"""
import json
from pathlib import Path

data = json.loads(Path(__file__).with_name("six.json").read_text(encoding="utf8"))
rows = data["measurements"]
coefficients = []
inverse = ["0"]*36
for a, row in enumerate(rows):
    formula = []
    for p,v in row:
        fun = f"e {p//6} {p%6}"
        if abs(v) != 1:
            fun = f"({abs(v)}:ℝ) • " + fun
        formula.append(("+ " if formula else "") + fun if v>0 else "- " + fun)
    coefficients.append(" ".join(formula))
    q,s = row[-1]
    inverse[q] = f"v {a}" if s == 1 else f"v {a} / {s}"
print("""module

public import RA17.Six.Pencil

/-! Explicit measurement coordinates for the size-six pencil.
Generated from code/examples/six.json by code/examples/emit_six.py.
All properties of these formulas are proved in RA17.Six.
-/

@[expose] public section
noncomputable section

namespace RA17.Six

def e (i j : Fin 6) : Mat 6 →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ i j

def sensing : Mat 6 →ₗ[ℝ] (Fin 19 → ℝ) :=
  LinearMap.pi ![""" + ",\n    ".join(coefficients) + """]

/-- Probe matrices under the original real trace convention. -/
def nineteen : Fin 19 → Mat 6 := probes sensing

def sectionMap (v : Fin 19 → ℝ) : Mat 6 :=
  !![""" + ";\n     ".join(", ".join(inverse[i:i+6]) for i in range(0,36,6)) + """]

private theorem entry_apply (i j : Fin 6) (M : Mat 6) : (e i j) M = M i j := rfl

set_option maxHeartbeats 4000000 in
theorem sensing_surj : Function.Surjective sensing := by
  intro v
  refine ⟨sectionMap v, ?_⟩
  funext i
  fin_cases i <;> simp [sensing,sectionMap,entry_apply] <;> ring

set_option maxHeartbeats 6000000 in
theorem sensing_pencil (u : Params) : sensing (pencil u) = 0 := by
  funext i
  fin_cases i <;>
    simp [sensing,entry_apply,pencil,realForm,
      show perm.symm 0 = .inl 0 from rfl, show perm.symm 1 = .inl 1 from rfl,
      show perm.symm 2 = .inl 2 from rfl, show perm.symm 3 = .inr 0 from rfl,
      show perm.symm 4 = .inr 1 from rfl, show perm.symm 5 = .inr 2 from rfl,
      linearPart,herm,antiPart,antilin,entry] <;> ring

#print axioms sensing_surj
#print axioms sensing_pencil

end RA17.Six""")
