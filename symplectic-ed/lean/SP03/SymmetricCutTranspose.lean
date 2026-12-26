module
public import SP03.SymmetricCutHalves

/-! Changing the sign on the left of the isolated pair exchanges the two transpose eigenspaces. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000

open Module
variable {x : Params}

theorem odd_iff {y : A x} : y ∈ (sign x).odd ↔ sigma x y= -y :=
  (sign x).action.mem

theorem odd_tau {y : A x} (h : y ∈ (sign x).odd) : tau x y ∈ (sign x).odd := by
  rw [odd_iff,← tau_sigma,odd_iff.mp h,map_neg]

def both (x : Params) := negative (sign x).odd (tau x)
def joint (x : Params) := negative (both x) (mu x)

theorem fixed_sg (f : ℂ ≃+* ℂ) (i : I) : f (sg i)=sg i := by
  unfold sg Odd.Split.sg
  split <;> simp

namespace RowSign
abbrev mask : Triple.FourSplit.Masks := (0,1,0)
def weight : Label → ℂ := Sum.elim sg (fun _ => 1)

theorem agrees (i : I) : Triple.FourSplit.sg mask i=sg i := by
  rcases i with i|i <;> fin_cases i <;>
    norm_num [Triple.FourSplit.sg,Triple.FourSplit.bits,mask,Triple.Census.sign,
      sg,Odd.Split.sg,Pencil.halfIdx]

structure Lift (x : Params) where
  f : ℂ ≃+* ℂ
  law : ∀ l, f (x l)=weight l * x l

theorem exists_lift (a : AlgebraicIndependent ℚ x) : Nonempty (Lift x) := by
  have h : AlgebraicIndependent ℚ (fun i => weight i * x i) := by
    apply Matching.dense_data a
    intro δ k i
    have p := k i
    rcases i with i|i
    · unfold weight sg Odd.Split.sg at p
      simp only [Sum.elim_inl] at p
      split at p <;> simpa using p
    simpa [weight] using p
  obtain ⟨g,e⟩ := conjugate a h
  exact ⟨⟨g,e⟩⟩

namespace Lift
variable (v : Lift x)

def rev : Lift x where
  f := v.f.symm
  law l := by
    apply v.f.injective
    rw [RingEquiv.apply_symm_apply,map_mul,v.law]
    cases l with
    | inl i => simp only [weight,Sum.elim_inl,fixed_sg,← mul_assoc,sg2,one_mul]
    | inr i => simp [weight]

theorem datum (i j : I) : v.f (data x i j) = sg i * data x i j := by
  by_cases e : i=j
  · subst j
    simpa [data,slot,weight] using v.law (.inl i)
  have support : ∀ i j : I, i ≠ j → slot i j ≠ none → Pencil.halfIdx i ≠ 2 := by decide +kernel
  by_cases w : slot i j=none
  · simp [data,w]
  have h : sg i=1 := by simp [sg,Odd.Split.sg,support i j e w]
  rw [h,one_mul]
  simp only [data,of_apply,slot,ite_eq_right e]
  split_ifs <;> simp [v.law,weight]

theorem ok :
    eqs (((alg x).comp v.f.toRingHom).mapMatrix (data x))
      (Triple.FourSplit.leftSign (A x) mask * Z x)=0 := by
  have h : ((alg x).comp v.f.toRingHom).mapMatrix (data x) =
      Triple.FourSplit.leftSign (A x) mask * U x := by
    ext i j
    rw [Triple.FourSplit.leftSign,diagonal_mul,agrees]
    change alg x (v.f (data x i j)) = alg x _ * alg x (data x i j)
    rw [v.datum,map_mul]
  rw [h,Triple.FourSplit.left_eqs,point]

def change : A x →+* A x := pull v.ok

theorem scalar (z : ℂ) : v.change (alg x z) = alg x (v.f z) := pull_alg v.ok z
theorem on_sign (i : I) : v.change (alg x (sg i)) = alg x (sg i) := by
  rw [v.scalar,fixed_sg]
theorem entry (i j : I) : v.change (coord x i j) = alg x (sg i) * coord x i j := by
  rw [change,pull_coord,Triple.FourSplit.leftSign,diagonal_mul,agrees]; rfl

theorem undo (y : A x) : v.rev.change (v.change y)=y := by
  have e : v.rev.change.comp v.change=RingHom.id _ := by
    apply on_coords
    · intro z
      rw [RingHom.comp_apply,v.scalar,v.rev.scalar,RingHom.id_apply]
      exact congrArg (alg x) (v.f.symm_apply_apply z)
    intro i j
    rw [RingHom.comp_apply,v.entry,map_mul,v.rev.on_sign,v.rev.entry,RingHom.id_apply,
      ← mul_assoc,← map_mul,sg2,map_one,one_mul]
  exact DFunLike.congr_fun e y

theorem comm (y : A x) : v.change (sigma x y) = sigma x (v.change y) := by
  have e : v.change.comp (sigma x).toRingHom=(sigma x).toRingHom.comp v.change := by
    apply on_coords
    · intro z
      change v.change (sigma x (alg x z))=sigma x (v.change (alg x z))
      rw [sigma_alg,v.scalar,sigma_alg]
    intro i j
    change v.change (sigma x (coord x i j))=sigma x (v.change (coord x i j))
    simp only [sigma_coord,map_mul,v.on_sign,v.entry,sigma_alg]
    ring
  exact DFunLike.congr_fun e y

theorem exchange (y : A x) : tau x (v.change y) = sigma x (v.change (tau x y)) := by
  have e : (tau x).toRingHom.comp v.change =
      (sigma x).toRingHom.comp (v.change.comp (tau x).toRingHom) := by
    apply on_coords
    · intro z
      change tau x (v.change (alg x z))=sigma x (v.change (tau x (alg x z)))
      rw [tau_alg,v.scalar,sigma_alg,tau_alg]
    intro i j
    change tau x (v.change (coord x i j))=sigma x (v.change (tau x (coord x i j)))
    rw [v.entry,map_mul,tau_alg,tau_coord,v.entry,map_mul,sigma_alg,sigma_coord,
      ← mul_assoc,← mul_assoc,← map_mul,sg2,map_one,one_mul,mul_comm]
  exact DFunLike.congr_fun e y

theorem keep (y : A x) (h : y ∈ (sign x).odd) : v.change y ∈ (sign x).odd := by
  rw [odd_iff,← v.comm,odd_iff.mp h,map_neg]

end Lift
end RowSign

theorem transpose_half (a : AlgebraicIndependent ℚ x) :
    finrank ℂ (sign x).odd = 2 * finrank ℂ (both x) := by
  let := (length a).1
  obtain ⟨v⟩ := RowSign.exists_lift a
  apply halves _ _ tau2 (fun _ h => odd_tau h) v.f v.change
    (show Function.LeftInverse v.rev.change v.change from v.undo).injective v.scalar v.keep
  intro y h
  rw [v.exchange,odd_iff.mp (v.keep _ (odd_tau h))]

#print axioms transpose_half

end SP03.SymmetricCut
end
