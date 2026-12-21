module
public import SP03.LocalUpper
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Smooth.AdicCompletion

/-! Rectifying a polynomial perturbation of independent data by a change
of coefficient field. All lifts are constructed over the rationals. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open MvPolynomial
variable {ι σ : Type} {B D : Type} [CommRing B] [CommRing D] [Algebra ℚ B]

theorem basis_lift {v : ι → ℂ} (a : IsTranscendenceBasis ℚ v)
    (π : B →+* D) (s : Function.Surjective π) (k : IsNilpotent (RingHom.ker π))
    (f : ℂ →+* D) (w : ι → B) (h : ∀ i, π (w i) = f (v i)) :
    ∃ g : ℂ →+* B, π.comp g = f ∧ ∀ i, g (v i) = w i := by
  let p := (aeval (R:=ℚ) v).toRingHom
  let q := (aeval (R:=ℚ) w).toRingHom
  let := p.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial ι ℚ) ℂ := etale_eval a
  let := q.toAlgebra
  let := (π.comp q).toAlgebra
  let j : B →ₐ[MvPolynomial ι ℚ] D := {π with commutes' := fun _ => rfl}
  have e : f.comp p = π.comp q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact DFunLike.congr_fun (RingHom.ext_rat ((f.comp p).comp MvPolynomial.C)
        ((π.comp q).comp MvPolynomial.C)) r
    · intro i
      change f (aeval v (X i : MvPolynomial ι ℚ)) = π (q (X i))
      rw [aeval_X]
      simpa [q] using (h i).symm
  let l : ℂ →ₐ[MvPolynomial ι ℚ] D :=
    { f with commutes' := fun x => DFunLike.congr_fun e x }
  let g := Algebra.FormallySmooth.liftOfSurjective l j s k
  refine ⟨g.toRingHom,RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply l j s k),?_⟩
  intro i
  have t : g (aeval v (X i : MvPolynomial ι ℚ)) = q (X i) := g.commutes _
  simpa [q] using t

theorem parameters_lift {u : σ → ℂ} (a : AlgebraicIndependent ℚ u)
    (π : B →+* D) (s : Function.Surjective π) (k : IsNilpotent (RingHom.ker π))
    (f : ℂ →+* D) (w : σ → B) (h : ∀ i, π (w i) = f (u i)) :
    ∃ g : ℂ →+* B, π.comp g = f ∧ ∀ i, g (u i) = w i := by
  classical
  obtain ⟨S,sub,b⟩ := exists_isTranscendenceBasis_superset (A:=ℂ)
    (s:=Set.range u) (R:=ℚ) a.to_subtype_range
  let i := fun t => (⟨u t,sub ⟨t,rfl⟩⟩ : S)
  have inj : Function.Injective i := fun _ _ e => a.injective (congrArg Subtype.val e)
  choose v hv using fun y : S => s (f y.val)
  let t := Function.extend i w v
  have e (y : S) : π (t y) = f y.val := by
    by_cases m : ∃ j, i j = y
    · obtain ⟨j,rfl⟩ := m
      unfold t
      rw [inj.extend_apply]
      exact h j
    · simpa [t,Function.extend,m] using hv y
  obtain ⟨g,eq,hg⟩ := basis_lift b π s k f t e
  exact ⟨g,eq,fun j => (hg (i j)).trans (inj.extend_apply _ _ _)⟩

namespace Jet
open PowerSeries
abbrev S := PowerSeries ℂ
def ideal : Ideal S := Ideal.span {PowerSeries.X}
abbrev Q (n : ℕ) := S ⧸ ideal^(n+1)
def modAt (n : ℕ) := Ideal.Quotient.mk (ideal^(n+1))
def step (n : ℕ) : Q (n+1) →+* Q n := Ideal.Quotient.factorPow ideal (Nat.le_succ (n+1))

theorem mapped (n : ℕ) (x : S) : step n (modAt (n+1) x) = modAt n x := rfl

theorem onto_step (n : ℕ) : Function.Surjective (step n) :=
  Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ (n+1)))

theorem kernel_nil (n : ℕ) : IsNilpotent (RingHom.ker (step n)) := by
  refine ⟨2,?_⟩
  change (RingHom.ker (step n)) ^ 2 = ⊥
  refine (_root_.pow_two (RingHom.ker (step n))).trans ?_
  rw [eq_bot_iff,Ideal.mul_le]
  intro x hx y hy
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective y
  have a : r ∈ ideal^(n+1) := Ideal.Quotient.eq_zero_iff_mem.mp hx
  have b : s ∈ ideal^(n+1) := Ideal.Quotient.eq_zero_iff_mem.mp hy
  rw [Ideal.mem_bot,← map_mul,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_le_pow_right (by omega : n+1+1 ≤ n+1+(n+1))
    (by rw [pow_add]; exact Ideal.mul_mem_mul a b)

theorem mul_step (n : ℕ) {x y : Q (n+1)} (e : step n x = step n y) :
    modAt (n+1) PowerSeries.X * x = modAt (n+1) PowerSeries.X * y := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective y
  have a : r-s ∈ ideal^(n+1) := Ideal.Quotient.eq.mp e
  unfold modAt
  rw [← map_mul,← map_mul,Ideal.Quotient.eq,← mul_sub,pow_succ']
  exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) a

variable (u v w : σ → ℂ)

def Stage (n : ℕ) :=
  {f : ℂ →+* Q n // ∀ i, f (u i) + modAt n PowerSeries.X *
    (f (v i) + modAt n PowerSeries.X * f (w i)) = modAt n (PowerSeries.C (u i))}

def first : Stage u v w 0 :=
  ⟨(modAt 0).comp PowerSeries.C,fun i => by
    have z : modAt 0 PowerSeries.X = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (by rw [pow_one]; exact Ideal.subset_span (Set.mem_singleton _))
    simp [z]⟩

theorem next (a : AlgebraicIndependent ℚ u) (n : ℕ) (f : Stage u v w n) :
    ∃ g : Stage u v w (n+1), (step n).comp g.val = f.val := by
  choose h e using fun x : ℂ => onto_step n (f.val x)
  let t := modAt (n+1) PowerSeries.X
  let b (i : σ) := modAt (n+1) (PowerSeries.C (u i)) - t * (h (v i) + t * h (w i))
  have j (i : σ) : step n (b i) = f.val (u i) := by
    simp only [b,t,map_sub,map_mul,map_add,e,mapped]
    exact sub_eq_of_eq_add (f.property i).symm
  obtain ⟨g,k,d⟩ := parameters_lift a (step n) (onto_step n) (kernel_nil n) f.val b j
  refine ⟨⟨g,fun i => ?_⟩,k⟩
  have l (x : ℂ) : step n (g x) = step n (h x) := (DFunLike.congr_fun k x).trans (e x).symm
  have m : step n (g (v i) + t * g (w i)) = step n (h (v i) + t * h (w i)) := by
    rw [map_add,map_mul,l,l,map_add,map_mul]
  rw [d,mul_step n m]
  exact sub_add_cancel _ _

def stage (a : AlgebraicIndependent ℚ u) : (n : ℕ) → Stage u v w n
  | 0 => first u v w
  | n+1 => (next u v w a n (stage a n)).choose

theorem correct (a : AlgebraicIndependent ℚ u) :
    ∃ g : ℂ →+* S, (∀ z, PowerSeries.constantCoeff (g z) = z) ∧
      ∀ i, g (u i) + PowerSeries.X * (g (v i) + PowerSeries.X * g (w i)) =
        PowerSeries.C (u i) := by
  let f (n) := (stage u v w a n).val
  have h {n} : (step n).comp (f (n+1)) = f n := (next u v w a n _).choose_spec
  have mono : StrictMono (fun n : ℕ => n+1) := fun _ _ h => Nat.succ_lt_succ h
  let : IsAdicComplete ideal S := by unfold ideal S; infer_instance
  let g := IsAdicComplete.StrictMono.liftRingHom ideal mono f h
  have k (n) (z : ℂ) : modAt n (g z) = f n z :=
    IsAdicComplete.StrictMono.mk_liftRingHom ideal mono f h (n:=n) z
  refine ⟨g,fun z => ?_,?_⟩
  · have t : g z - PowerSeries.C z ∈ ideal^(0+1) :=
      Ideal.Quotient.eq.mp (show modAt 0 (g z) = modAt 0 (PowerSeries.C z) from k 0 z)
    rwa [pow_one,ideal,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,map_sub,
      PowerSeries.constantCoeff_C,sub_eq_zero] at t
  · apply _root_.funext_iff.mp
    apply IsHausdorff.StrictMono.funext' ideal mono
    intro n i
    change modAt n _ = modAt n _
    simp only [map_add,map_mul,k]
    exact (stage u v w a n).property i

end Jet
end SP03.Series
end
