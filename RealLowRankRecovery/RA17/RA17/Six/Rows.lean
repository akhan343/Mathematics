module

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
  LinearMap.pi ![- (3:ℝ) • e 0 2 - e 0 3 - (3:ℝ) • e 1 2 + e 1 4 + (3:ℝ) • e 2 0 + (3:ℝ) • e 2 1,
    (2:ℝ) • e 0 1 + (2:ℝ) • e 0 2 - e 0 4 + e 0 5 - (2:ℝ) • e 1 0 - e 1 3 - (2:ℝ) • e 2 0 + e 2 3,
    (6:ℝ) • e 0 1 + (6:ℝ) • e 0 2 + (2:ℝ) • e 0 3 - (3:ℝ) • e 0 4 - (6:ℝ) • e 1 0 - (3:ℝ) • e 1 3 - (2:ℝ) • e 1 4 + (3:ℝ) • e 1 5 - (6:ℝ) • e 2 0 + (3:ℝ) • e 2 4,
    (3:ℝ) • e 0 1 + (3:ℝ) • e 0 2 - (3:ℝ) • e 1 0 - e 1 4 - (3:ℝ) • e 2 0 + e 2 5,
    - (2:ℝ) • e 0 1 + (6:ℝ) • e 0 2 + e 0 3 - (2:ℝ) • e 0 4 + (2:ℝ) • e 1 0 - (2:ℝ) • e 1 3 - (6:ℝ) • e 2 0 + e 3 0,
    e 0 0 - (12:ℝ) • e 0 1 - (12:ℝ) • e 0 2 + (6:ℝ) • e 0 4 - (6:ℝ) • e 0 5 + (10:ℝ) • e 1 0 + (4:ℝ) • e 1 3 + (12:ℝ) • e 2 0 + (2:ℝ) • e 3 1 - (6:ℝ) • e 3 2 - e 3 3 + (2:ℝ) • e 3 4,
    e 0 0 - (4:ℝ) • e 0 1 - (4:ℝ) • e 0 2 + (2:ℝ) • e 0 4 - (2:ℝ) • e 0 5 + (4:ℝ) • e 1 0 - (4:ℝ) • e 1 3 + (2:ℝ) • e 2 0 + (6:ℝ) • e 3 1 - (2:ℝ) • e 3 2 - e 3 3 + (2:ℝ) • e 3 5,
    - e 0 4 - e 1 3 + e 3 1 + e 4 0,
    - (2:ℝ) • e 0 1 + (6:ℝ) • e 0 2 + (2:ℝ) • e 0 3 - (2:ℝ) • e 0 4 + (2:ℝ) • e 1 0 - (2:ℝ) • e 1 3 - e 1 4 - (6:ℝ) • e 2 0 + e 4 1,
    - e 0 0 + (36:ℝ) • e 0 1 + (36:ℝ) • e 0 2 + (8:ℝ) • e 0 3 - (18:ℝ) • e 0 4 + (6:ℝ) • e 0 5 - (36:ℝ) • e 1 0 + (2:ℝ) • e 1 1 - (12:ℝ) • e 1 3 - (8:ℝ) • e 1 4 + (12:ℝ) • e 1 5 - (36:ℝ) • e 2 0 + (2:ℝ) • e 2 2 - (6:ℝ) • e 3 1 + (6:ℝ) • e 3 2 + (3:ℝ) • e 3 3 + (12:ℝ) • e 4 2,
    e 0 0 - (14:ℝ) • e 0 1 - (12:ℝ) • e 0 2 + (6:ℝ) • e 0 4 - (6:ℝ) • e 0 5 + (12:ℝ) • e 1 0 + (4:ℝ) • e 1 3 + (12:ℝ) • e 2 0 + (2:ℝ) • e 3 1 - (6:ℝ) • e 3 2 - e 3 3 + (2:ℝ) • e 4 3,
    e 0 0 - (12:ℝ) • e 0 1 - (12:ℝ) • e 0 2 + (6:ℝ) • e 0 4 - (6:ℝ) • e 0 5 + (12:ℝ) • e 1 0 + (12:ℝ) • e 1 3 + (12:ℝ) • e 2 0 + (2:ℝ) • e 2 2 - (6:ℝ) • e 3 1 - (6:ℝ) • e 3 2 + e 3 3 + (2:ℝ) • e 4 4,
    e 0 0 - (12:ℝ) • e 0 1 - (15:ℝ) • e 0 2 - e 0 3 + (6:ℝ) • e 0 4 - (6:ℝ) • e 0 5 + (12:ℝ) • e 1 0 + e 1 1 - (3:ℝ) • e 1 2 + e 1 4 + (15:ℝ) • e 2 0 + e 2 2 + (6:ℝ) • e 3 1 - (6:ℝ) • e 3 2 + (3:ℝ) • e 4 5,
    (2:ℝ) • e 0 1 + (2:ℝ) • e 0 2 - e 0 4 - (2:ℝ) • e 1 0 - e 1 3 - (2:ℝ) • e 2 0 + e 3 2 + e 5 0,
    e 0 0 - (12:ℝ) • e 0 1 - (12:ℝ) • e 0 2 + (6:ℝ) • e 0 4 - (6:ℝ) • e 0 5 + (12:ℝ) • e 1 0 - (2:ℝ) • e 1 1 - (12:ℝ) • e 1 5 + (12:ℝ) • e 2 0 - (2:ℝ) • e 2 2 + (6:ℝ) • e 3 1 - (6:ℝ) • e 3 2 - (3:ℝ) • e 3 3 + (12:ℝ) • e 5 1,
    e 0 1 + (9:ℝ) • e 0 2 + (2:ℝ) • e 0 3 - (2:ℝ) • e 0 4 - e 1 0 - (2:ℝ) • e 1 3 - e 1 4 - (9:ℝ) • e 2 0 + e 5 2,
    e 0 0 - (4:ℝ) • e 0 1 - (6:ℝ) • e 0 2 + (2:ℝ) • e 0 4 - (2:ℝ) • e 0 5 + (4:ℝ) • e 1 0 - (4:ℝ) • e 1 3 + (4:ℝ) • e 2 0 + (6:ℝ) • e 3 1 - (2:ℝ) • e 3 2 - e 3 3 + (2:ℝ) • e 5 3,
    e 0 0 - (12:ℝ) • e 0 1 - (12:ℝ) • e 0 2 + (6:ℝ) • e 0 4 - (6:ℝ) • e 0 5 + (12:ℝ) • e 1 0 + e 1 1 - (3:ℝ) • e 1 2 + (12:ℝ) • e 2 0 + e 2 2 + (6:ℝ) • e 3 1 - (6:ℝ) • e 3 2 + (3:ℝ) • e 5 4,
    e 0 0 + (12:ℝ) • e 0 1 + (12:ℝ) • e 0 2 - (6:ℝ) • e 0 4 + (6:ℝ) • e 0 5 - (12:ℝ) • e 1 0 + (2:ℝ) • e 1 1 - (12:ℝ) • e 1 3 - (12:ℝ) • e 2 0 + (6:ℝ) • e 3 1 + (6:ℝ) • e 3 2 + e 3 3 + (2:ℝ) • e 5 5]

/-- Probe matrices under the original real trace convention. -/
def nineteen : Fin 19 → Mat 6 := probes sensing

def sectionMap (v : Fin 19 → ℝ) : Mat 6 :=
  !![0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, v 0 / 3, 0, v 1, v 2 / 3, v 3;
     v 4, 0, 0, 0, v 5 / 2, v 6 / 2;
     v 7, v 8, v 9 / 12, v 10 / 2, v 11 / 2, v 12 / 3;
     v 13, v 14 / 12, v 15, v 16 / 2, v 17 / 3, v 18 / 2]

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

end RA17.Six
