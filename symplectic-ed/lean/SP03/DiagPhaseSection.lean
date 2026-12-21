module
public import SP03.DiagPhaseSpace

/-! One velocity gives simple sections on all eight conics, avoiding any prescribed finite list. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2500000

open Filter BoundaryRoute
variable {d : I → ℂ} {X : M}

def blend (U V : M) (z : ℂ) := (1-z) • U + z • V

def along (g : M → ℂ) := ∀ U V, ∃ p : Polynomial ℂ, ∀ z, p.eval z = g (blend U V z)

theorem along_pair (W : M) : along (pairing W) := by
  intro U V
  refine ⟨(1-Polynomial.X)*Polynomial.C (pairing W U)+Polynomial.X*Polynomial.C (pairing W V),?_⟩
  intro z
  simp [blend,pairing,Matrix.mul_add,trace_add,trace_smul]
  exact mul_comm _ _

theorem along_test (d : I → ℂ) (p : Conic) : along (test d p) := by
  intro U V
  have bo (x y z : ℂ) : along (fun E => BoundaryRoute.form d E p.1
      (phaseBit p.2.1) (signBit p.2.2) x y z) := along_pair _
  obtain ⟨a,r⟩ := bo (-1) Complex.I 0 U V
  obtain ⟨b,s⟩ := bo 0 0 1 U V
  obtain ⟨c,t⟩ := bo 1 Complex.I 0 U V
  exact ⟨b^2-a*c,fun z => by simp [r,s,t,test,topCoeff,bottom,middle]⟩

theorem simultaneous {ι : Type} (g : ι → M → ℂ) (P : Submodule ℂ M)
    (f : ∀ i, along (g i)) (w : ∀ i, ∃ U ∈ P, g i U ≠ 0) (s : Finset ι) :
    ∃ U ∈ P, ∀ i ∈ s, g i U ≠ 0 := by
  classical
  have avoid (i : ι) (U V : M) (q : g i U ≠ 0 ∨ g i V ≠ 0) :
      ∀ᶠ z in cofinite, g i (blend U V z) ≠ 0 := by
    obtain ⟨p,k⟩ := f i U V
    have n : p ≠ 0 := by
      rintro rfl
      rcases q with q|q
      · exact q (by simpa [blend] using (k 0).symm)
      exact q (by simpa [blend] using (k 1).symm)
    simpa only [k] using Polynomial.eventually_eval_ne_zero_cofinite n
  induction s using Finset.induction_on with
  | empty => exact ⟨0,P.zero_mem,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨U,h,u⟩ := ih
    obtain ⟨V,l,v⟩ := w i
    have m : ∀ᶠ z in cofinite, ∀ j ∈ insert i s, g j (blend U V z) ≠ 0 := by
      rw [eventually_all_finset]
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|b
      · exact avoid j U V (.inr v)
      exact avoid j U V (.inl (u j b))
    obtain ⟨z,b⟩ := m.exists
    exact ⟨_,P.add_mem (P.smul_mem _ h) (P.smul_mem z l),b⟩

def infinity (d : I → ℂ) (p : Conic) :=
  AlgBridge.turn p.1 (family d (phaseBit p.2.1) (signBit p.2.2) (-1) Complex.I 0)

theorem transversal {ι : Type} [Fintype ι] (a : AlgebraicIndependent ℚ d)
    (c : critical (diagonal d) X) (B : ι → M) (h : ∀ i, AlgBridge.Sector d (B i)) :
    ∃ U ∈ speeds d X, (∀ i, pairing (B i) U ≠ 0) ∧
      ∀ p : Conic, pairing (infinity d p) U ≠ 0 ∧ test d p U ≠ 0 := by
  classical
  let g : ι ⊕ Conic ⊕ Conic → M → ℂ := Sum.elim (fun i => pairing (B i))
    (Sum.elim (fun i => pairing (infinity d i)) (test d))
  have j : ∀ i, along (g i) := by
    rintro (i|i|i)
    · exact along_pair _
    · exact along_pair _
    exact along_test _ _
  have w : ∀ i, ∃ U ∈ speeds d X, g i U ≠ 0 := by
    rintro (i|i|i)
    · exact no_base a c (h i)
    · exact no_base a c (top_direction a i)
    exact test_nonzero a c i
  obtain ⟨U,m,b⟩ := simultaneous g _ j w Finset.univ
  exact ⟨U,m,fun i => b (.inl i) (Finset.mem_univ _),fun p =>
    ⟨b (.inr (.inl p)) (Finset.mem_univ _),b (.inr (.inr p)) (Finset.mem_univ _)⟩⟩

end SP03.Series.DiagPhase
end
