module
public import SP03.SymmetricCutProjection
public import SP03.SymmetricCutCeiling

/-! A finite projected rank test in the symmetric ten-parameter family. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000

open Module Window
variable {x : Params} {d h : ℕ}

instance finiteProbes (x : Params) (n : ℕ) : Module.Finite ℂ (probes x n) :=
  Module.Finite.iff_fg.mpr ((fg_words n).map _)

instance finiteMultiples (x : Params) (n : ℕ) : Module.Finite ℂ (multiples x n) :=
  Module.Finite.iff_fg.mpr ((fg_rows n).map _)

def score (x : Params) (d h : ℕ) := gain (probes x d) (multiples x h)

theorem probes_le (x : Params) : Monotone (probes x) :=
  fun _ _ t => Submodule.map_mono (increasing _ t)

theorem reduced {C : Space (Entry 4) ℂ} (r : probes x d ≤ C ⊔ multiples x h) :
    jointAt x d ≤ C.map (Q x).toLinearMap := by
  rw [← image]
  rintro _ ⟨p,k,rfl⟩
  obtain ⟨q,u,z,v,e⟩ := Submodule.mem_sup.mp (r k)
  exact ⟨q,u,show Q x q = Q x p by rw [← e,map_add,annihilate v,add_zero]⟩

theorem score_bound (a : AlgebraicIndependent ℚ x) (d h : ℕ) :
    finrank ℂ (jointAt x d) ≤ score x d h := by
  let := (length a).1
  obtain ⟨C,t,_,r,b⟩ := agreement (le_refl (probes x d)) (le_refl (multiples x h)) rfl
  let : Module.Finite ℂ C := Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp (finiteProbes x d)).of_le t)
  exact (Submodule.finrank_mono (reduced r)).trans ((Submodule.finrank_map_le _ _).trans b.le)

theorem rank_upper (a : AlgebraicIndependent ℚ x)
    (g : score x (d+2) h = score x d h) :
    finrank ℂ (joint x) ≤ score x d h := by
  let := (length a).1
  obtain ⟨C,t,_,r,_⟩ := agreement (probes_le x (Nat.le_add_right d 2))
    (le_refl (multiples x h)) g
  have q : jointAt x (d+2) ≤ jointAt x d :=
    (reduced r).trans ((Submodule.map_mono t).trans (image x d).le)
  rw [border a (Submodule.finrank_mono q)]
  exact score_bound a d h

theorem short_test (a : AlgebraicIndependent ℚ x)
    (g : score x (d+2) h = score x d h) (b : score x d h ≤ 3652) :
    GenericCount 4 31392 :=
  (exact_iff_joint a).mpr ((rank_upper a g).trans b)

theorem refute (a : AlgebraicIndependent ℚ x)
    (g : score x (d+2) h = score x d h) (b : score x d h < 7936) :
    ¬(∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  intro all
  have r := all 4 (by decide)
  rw [generic_iff_degree,degree_eight a,different.1] at r
  have j := rank_upper a g
  omega

theorem one_test (a : AlgebraicIndependent ℚ x) (b : score x 7306 h ≤ 3652) :
    GenericCount 4 31392 :=
  (exact_iff_joint a).mpr ((single_bound a 3652).mpr ((score_bound a _ h).trans b))

#print axioms rank_upper
#print axioms short_test
#print axioms refute
#print axioms one_test

end SP03.SymmetricCut
end
