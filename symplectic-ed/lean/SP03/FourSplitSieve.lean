module
public import SP03.FourSplitIntersect

/-! Möbius counting on the four coordinate pairs, verified on the 64 incidence patterns. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open scoped Classical
def gap (X : M) (u v : Fin 4) : Prop :=
  ∀ i j, Pencil.halfIdx i = u → Pencil.halfIdx j = v → X i j=0 ∧ X j i=0

def barrier (g : Label) (a b c d e f : Bool) : Bool :=
  ((decide (g 0 = g 1)) || a) && ((decide (g 0 = g 2)) || b) &&
  ((decide (g 0 = g 3)) || c) && ((decide (g 1 = g 2)) || d) &&
  ((decide (g 1 = g 3)) || e) && ((decide (g 2 = g 3)) || f)

theorem pattern_iff (X : M) (g : Label) :
    barrier g (decide (gap X 0 1)) (decide (gap X 0 2)) (decide (gap X 0 3))
      (decide (gap X 1 2)) (decide (gap X 1 3)) (decide (gap X 2 3)) = true ↔ locus g X := by
  simp only [barrier,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ i j p
    have l (u v) (a : g u = g v ∨ gap X u v)
        (s : Pencil.halfIdx i=u) (t : Pencil.halfIdx j=v) : X i j=0 :=
      ((a.resolve_left (by simpa [s,t] using p)) i j s t).1
    have r (u v) (a : g u = g v ∨ gap X u v)
        (s : Pencil.halfIdx j=u) (t : Pencil.halfIdx i=v) : X i j=0 :=
      ((a.resolve_left (by simpa [s,t] using Ne.symm p)) j i s t).2
    generalize hi : Pencil.halfIdx i = m
    generalize hj : Pencil.halfIdx j = n
    fin_cases m <;> fin_cases n <;>
      first | exact l _ _ a hi hj | exact r _ _ a hj hi
            | exact l _ _ b hi hj | exact r _ _ b hj hi
            | exact l _ _ c hi hj | exact r _ _ c hj hi
            | exact l _ _ d hi hj | exact r _ _ d hj hi
            | exact l _ _ e hi hj | exact r _ _ e hj hi
            | exact l _ _ f hi hj | exact r _ _ f hj hi
            | exact (p (by simp [hi,hj])).elim
  intro p
  have z (u v) : g u=g v ∨ gap X u v := by
    refine or_iff_not_imp_left.mpr fun k i j l r => ⟨p i j ?_,p j i ?_⟩
    · simpa [l,r] using k
    simpa [l,r] using Ne.symm k
  exact ⟨⟨⟨⟨⟨z _ _,z _ _⟩,z _ _⟩,z _ _⟩,z _ _⟩,z _ _⟩

def tripleRule (s : Fin 4 → Bool) (t : Fin 3 → Bool) : Prop :=
  (s 0).toNat+(s 1).toNat+(s 2).toNat+(s 3).toNat+
    (t 0).toNat+(t 1).toNat+(t 2).toNat+6*(s 0 && s 1 && s 2 && s 3).toNat =
    (s 0 || s 1 || s 2 || s 3 || t 0 || t 1 || t 2).toNat+
    2*((s 0 && s 1).toNat+(s 0 && s 2).toNat+(s 0 && s 3).toNat+
       (s 1 && s 2).toNat+(s 1 && s 3).toNat+(s 2 && s 3).toNat)

instance (s : Fin 4 → Bool) (t : Fin 3 → Bool) : Decidable (tripleRule s t) :=
  by unfold tripleRule; infer_instance

set_option maxHeartbeats 1300000 in
theorem patterns : ∀ a b c d e f : Bool, tripleRule
    (fun i => barrier (solo i) a b c d e f)
    (fun i => barrier (two i) a b c d e f) := by decide +kernel

end SP03.Triple.FourSplit
end
