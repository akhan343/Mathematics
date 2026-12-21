module
public import SP03.CensusCommon

/-! The size of the exceptional locus of the paired sign action. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Census
open Matrix PrimeLift PrimeFiber Matching

open Series.Gauge.Plane.Pole
variable {m n : ℕ} {d : Idx m → ℂ}

variable {a : D}
def free (X : ComplexMat 3) := ∀ g : G, turn g X=X → g=0
abbrev OpenPts (a : D) := {x : Fiber a // free x.val}

theorem fixed_iff (g : G) (X : Fiber a) : g +ᵥ X=X ↔ turn g X.val=X.val :=
  ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem turn_sum (g h : G) (X : ComplexMat 3) :
    turn (g+h) X=turn g (turn h X) := by
  ext i j
  simp only [turn_apply,signs_add]
  ring

abbrev u : G := (1,0)
abbrev v : G := (0,1)
abbrev w : G := (1,1)

open scoped Classical

def weight (P : Prop) : ℕ := if P then 1 else 0

theorem tally (X : ComplexMat 3) :
    weight (turn u X=X) + weight (turn v X=X) + weight (turn w X=X) + weight (free X) =
      1+2*weight (common X) := by
  have all : ∀ g : G, g=0 ∨ g=u ∨ g=v ∨ g=w := by decide +kernel
  have z : turn 0 X=X := by ext i j; rw [turn_apply,signs_zero,signs_zero,one_mul,mul_one]
  have c : common X ↔ turn u X=X ∧ turn v X=X ∧ turn w X=X := by
    refine ⟨fun h => ⟨h _,h _,h _⟩,fun ⟨b,e,f⟩ g => ?_⟩
    rcases all g with rfl|rfl|rfl|rfl <;> assumption
  have r : free X ↔ turn u X≠X ∧ turn v X≠X ∧ turn w X≠X := by
    refine ⟨fun h => ⟨fun t => (by decide : u≠0) (h _ t),fun t =>
      (by decide : v≠0) (h _ t),fun t => (by decide : w≠0) (h _ t)⟩,fun ⟨b,e,f⟩ g t => ?_⟩
    rcases all g with rfl|rfl|rfl|rfl
    · rfl
    · exact (b t).elim
    · exact (e t).elim
    · exact (f t).elim
  have add {g h k : G} (e : g+h=k) (t : turn g X=X) (s : turn h X=X) : turn k X=X := by
    rw [← e,turn_sum,s,t]
  have p := add (show u+v=w by decide)
  have q := add (show u+w=v by decide)
  have s := add (show v+w=u by decide)
  by_cases i : turn u X=X <;> by_cases j : turn v X=X <;> by_cases k : turn w X=X <;>
    simp_all [weight]

theorem total [Fintype (Fiber a)] (P : ComplexMat 3 → Prop) :
    (∑ X : Fiber a, weight (P X.val))=count a P := by
  rw [count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [weight]

theorem exceptional (h : AlgebraicIndependent ℚ a) :
    Nat.card (Fiber a) = 160 + Nat.card (OpenPts a) := by
  let := finite_diag (by decide) h
  let := Fintype.ofFinite (Fiber a)
  have s := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun (X : Fiber a) _ => tally X.val)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,
    total (fun X => turn u X=X),total (fun X => turn v X=X),total (fun X => turn w X=X),
    total free,total common, fixed_nonzero h u (by decide), fixed_nonzero h v (by decide),
    fixed_nonzero h w (by decide),fixed_common h,Finset.sum_const,smul_eq_mul,mul_one,
    Finset.card_univ,← Nat.card_eq_fintype_card] at s
  change Nat.card (Fiber a) = 160 + count a free
  omega

end SP03.Triple.Census
