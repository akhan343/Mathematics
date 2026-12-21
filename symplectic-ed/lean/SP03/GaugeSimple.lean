module
public import SP03.GaugeRows

/-! The dual-number test implies regularity of the square system
with the reciprocal variable included. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ}

open MvPolynomial TrivSqZeroExt
variable {ι : Type}

def jet (x z : ι → ℂ) (i : ι) : Jet := (x i,z i)

theorem base_eval (x z : ι → ℂ) (P : MvPolynomial ι ℂ) :
    (eval₂Hom liftC (jet x z) P).fst = eval x P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [eval₂Hom_C,eval_C]; rfl
  | add p q hp hq => rw [map_add,map_add,fst_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,eval₂Hom_X',eval_X,fst_mul,hp]; rfl

theorem jet_eval [Fintype ι] (x z : ι → ℂ) (P : MvPolynomial ι ℂ)
    (y : eval x P=0) (a : ι → MvPolynomial ι ℂ)
    (h : P-C (eval x P)=∑ j, a j*(X j-C (x j)))
    (k : ∑ j, eval x (a j)*z j=0) : eval₂Hom liftC (jet x z) P=0 := by
  apply TrivSqZeroExt.ext
  · exact (base_eval _ _ _).trans y
  rw [y,map_zero,sub_zero] at h
  rw [h,map_sum,snd_sum]
  have e (i) : (eval₂Hom liftC (jet x z) (a i*(X i-C (x i)))).snd =
      eval x (a i)*z i := by
    rw [map_mul,map_sub,eval₂Hom_C,eval₂Hom_X',DualNumber.snd_mul,base_eval,fst_sub,snd_sub]
    change eval x (a i)*(z i-0)+_*(x i-x i)=_
    rw [sub_zero,sub_self,mul_zero,add_zero]
  simp only [e,k,snd_zero]

theorem regular_of_jets [Fintype ι] (p : ι → MvPolynomial ι ℂ)
    (b : ∀ w : ι → Jet, (∀ i, eval₂Hom liftC w (p i)=0) → ∀ i, (w i).snd=0)
    (x : ι → ℂ) (h : polys p x=0) : RegularAt (polys p) x := by
  classical
  choose a ha using fun i => differences (p i) x
  let M : Matrix ι ι ℂ := of fun i j => eval x (a i j)
  have inj : Function.Injective M.mulVec := by
    intro z t q
    have g : M *ᵥ (z-t)=0 := by rw [mulVec_sub,q,sub_self]
    have u := b (jet x (z-t)) fun i => jet_eval _ _ _ (congrFun h i) (a i) (ha i) (congrFun g i)
    exact sub_eq_zero.mp (funext u)
  intro y
  obtain ⟨z,rfl⟩ := (mulVec_surjective_iff_isUnit.mpr (mulVec_injective_iff_isUnit.mp inj)) y
  exact ⟨z,hasDerivAt_pi.mpr fun i => diff_slope _ _ z _ (ha i)⟩

def constPart : Jet →+* Jet := liftC.comp (fstHom ℂ ℂ ℂ).toRingHom

theorem kill {X : Sq r Jet} (h : diff eps X=0) : X.map constPart=X := by
  apply Matrix.ext
  intro i j
  have t : eps (X i j)=0 := congrArg (fun M => M i j) h
  exact TrivSqZeroExt.ext rfl (congrArg TrivSqZeroExt.snd t).symm

theorem jets {U : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U))
    (E : Thin m r) (w : Slot r → Jet) (p : ∀ i, eval₂Hom liftC w (rows E U i)=0) :
    ∀ i, (w i).snd=0 := by
  obtain ⟨u,l,k⟩ := (rows_iff _ _ _ _).mp p
  have unit : IsUnit (assemble E U liftC w).1 :=
    isUnit_of_mul_isUnit_right (show IsUnit (w none * (assemble E U liftC w).1) by
      rw [u]; exact isUnit_one)
  obtain ⟨x,y⟩ := rigid a E (X := read w true) (Y := read w false) ⟨unit,l,k⟩
  have g : constPart (assemble E U liftC w).1=(assemble E U liftC w).1 := by
    have eq : transport constPart (assemble E U liftC w)=assemble E U liftC w := by
      rw [assemble,map_program,kill x,kill y]
      rfl
    exact congrArg Prod.fst eq
  have z := congrArg constPart u
  rw [map_mul,g,map_one] at z
  have e : constPart ∘ w = w :=
    tuple_ext (unit.mul_right_cancel (z.trans u.symm)) (kill x) (kill y)
  exact fun i => congrArg TrivSqZeroExt.snd (congrFun e i).symm

theorem simple {U : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U))
    (E : Thin m r) (x : Slot r → ℂ) (h : polys (rows E U) x=0) :
    RegularAt (polys (rows E U)) x :=
  regular_of_jets _ (jets a E) x h

end SP03.Series.Gauge
end
