module
public import SP03.SteinRational

/-! The degree is the field index of the explicit substitution on the three blocks. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

def Pullback (f : Base m →+* Base m) :=
  ∀ i, f (variableAt m i)=graph (bs m) (cs m) (image m) i

theorem unique {f g : Base m →+* Base m} (h : Pullback f) (k : Pullback g) : f=g := by
  let j := algebraMap (Parameters m) (Base m)
  have e : f.comp j=g.comp j := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact DFunLike.congr_fun (Subsingleton.elim
        ((f.comp j).comp MvPolynomial.C) ((g.comp j).comp MvPolynomial.C)) c
    · intro i
      exact (h i).trans (k i).symm
  exact IsFractionRing.ringHom_ext (A:=Parameters m) (DFunLike.congr_fun e)

theorem exists_pullback (m : ℕ) :
    den (ds m)≠0 ∧ ∃! f : Base m →+* Base m, Pullback f := by
  obtain ⟨e,t⟩ := rational m
  have h := graph_action e t
  exact ⟨h.1,e.symm.toRingHom.comp (coeff m),h.2,fun _ u => unique u h.2⟩

def pullback (m : ℕ) := Classical.choose (exists_pullback m).2.exists
theorem pullback_spec (m : ℕ) : Pullback (pullback m) :=
  Classical.choose_spec (exists_pullback m).2.exists

open Module
theorem function_degree {f : Base m →+* Base m} (h : Pullback f) :
    finrank f.fieldRange (Base m)=edDegree m := by
  obtain ⟨e,t⟩ := rational m
  have u : f=e.symm.toRingHom.comp (coeff m) := unique h (graph_action e t).2
  have e' : (algebraMap f.fieldRange (Base m)).comp f.rangeRestrictFieldEquiv.toRingHom =
      e.symm.toRingHom.comp (algebraMap (Base m) (RingOf m)) := by
    exact u
  exact (Algebra.finrank_eq_of_equiv_equiv f.rangeRestrictFieldEquiv e.symm e').symm.trans
    (symbolic_dimension m)

theorem generic_iff_index (m n : ℕ) :
    GenericCount m n ↔ finrank (pullback m).fieldRange (Base m)=n := by
  rw [function_degree (pullback_spec m),generic_iff_degree]

theorem rank_four_gap :
    (GenericCount 4 31392 ↔ finrank (pullback 4).fieldRange (Base 4)=31392) ∧
    (¬ GenericCount 4 65664 ↔ finrank (pullback 4).fieldRange (Base 4)≠65664) :=
  ⟨generic_iff_index _ _,not_congr (generic_iff_index _ _)⟩

end SP03.Stein
