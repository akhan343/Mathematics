module
public import SP03.CensusOrbit

/-! A fixed separating polynomial for every free orbit, including hypothetical singular orbits. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Census
open Matrix PrimeLift PrimeFiber Matching

open Series.Gauge.Plane.Pole
variable {m n : ℕ} {d : Idx m → ℂ}

abbrev Labels := MvPolynomial (Entry 3) ℂ
abbrev Values := Polynomial Labels

def form (Y : ComplexMat 3) : Labels :=
  ∑ i : Entry 3, MvPolynomial.C (flat Y i)*MvPolynomial.X i

theorem form_inj : Function.Injective form := by
  have read (Y : ComplexMat 3) (i : Entry 3) :
      MvPolynomial.eval (Pi.single i (1:ℂ)) (form Y) = flat Y i := by
    simp [form,Pi.single_apply]
  intro A B e
  ext i j
  change flat A (i,j)=flat B (i,j)
  rw [← read,← read,e]

open Polynomial
def label (Y : ComplexMat 3) : Values :=
  ∏ g : G, (X - C (form (turn g Y)))

theorem degree_label (Y : ComplexMat 3) : (label Y).natDegree=4 := by
  rw [label,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp [show Fintype.card G=4 by decide]

theorem label_turn (g : G) (Y : ComplexMat 3) : label (turn g Y)=label Y := by
  unfold label
  simp only [← turn_sum]
  exact Fintype.prod_equiv (Equiv.addRight g) _ _ (fun _ => rfl)

theorem label_iff (A B : ComplexMat 3) : label A=label B ↔ ∃ g : G, turn g B=A := by
  have roots (Y : ComplexMat 3) : eval (form A) (label Y)=0 ↔ ∃ g : G, turn g Y=A := by
    simp only [label,eval_prod,eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff,sub_eq_zero,
      form_inj.eq_iff,Finset.mem_univ,true_and]
    exact exists_congr fun _ => eq_comm
  refine ⟨fun e => (roots B).mp ?_,?_⟩
  · rw [← e,roots]
    refine ⟨0,?_⟩
    ext i j
    rw [turn_apply,signs_zero,signs_zero,one_mul,mul_one]
  · rintro ⟨g,rfl⟩
    exact label_turn g B

variable {a : D}
theorem identifies (x y : OpenPts a) : label x.val.val=label y.val.val ↔
    AddAction.orbitRel G (OpenPts a) x y := by
  rw [label_iff,AddAction.orbitRel_apply]
  exact ⟨fun ⟨g,t⟩ => ⟨g,Subtype.ext (Subtype.ext t)⟩,
    fun ⟨g,t⟩ => ⟨g,congrArg (fun z : OpenPts a => z.val.val) t⟩⟩

def scalar (a : D) : Classes a → Values :=
  Quotient.lift (fun x : OpenPts a => label x.val.val) (fun x y => (identifies x y).mpr)

theorem scalar_inj : Function.Injective (scalar a) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y => exact fun h => Quotient.sound ((identifies x y).mp h)

end SP03.Triple.Census
