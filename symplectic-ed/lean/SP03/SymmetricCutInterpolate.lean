module
public import SP03.SymmetricCutTerms

/-! An interpolation identity with values in an arbitrary finite complex algebra, including nilpotents. -/
@[expose] public section
noncomputable section
namespace SP03.QuadSpan
open Matrix MvPolynomial
set_option maxHeartbeats 1200000
variable {ι R : Type} [CommRing R]
variable [Algebra ℂ R] [Fintype ι] [DecidableEq ι]
variable {p : ι → Polynomial R} {y : ι → R} {M : Matrix ι ι (S ι R)}

theorem move (k : M *ᵥ delta y = separated p) (f : S ι ℂ)
    (q : S ι ℂ →ₐ[ℂ] R) (e : ∀ i, q (X i) = y i) :
    M.det * (push ι R f - C (q f)) ∈ J (separated p) := by
  let g := Ideal.Quotient.mk (J (separated p))
  have t (i : ι) : g M.det * (g (X i) - g (C (y i)))=0 := by
    rw [← map_sub,← map_mul]
    have b := congrFun (mulVec_mulVec (delta y) M.adjugate M) i
    rw [k,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at b
    change g (M.det * delta y i) = 0
    rw [← b,mulVec,dotProduct,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have w : g (separated p j)=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,rfl⟩)
    rw [map_mul,w,mul_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change g _ = 0
  rw [map_mul,map_sub,mul_sub,sub_eq_zero]
  induction f using MvPolynomial.induction_on with
  | C c =>
    have s : q (C c) = algebraMap ℂ R c := q.commutes _
    rw [s,push,map_C]
  | add f z h r =>
    simp only [map_add,mul_add,h,r]
  | mul_X f i h =>
    have w := t i
    rw [mul_sub,sub_eq_zero] at w
    have u : push ι R (X i) = X i := map_X _ _
    simp only [map_mul,e,u]
    rw [← mul_assoc,h,mul_right_comm,w,mul_right_comm,mul_assoc]

theorem interpolate [Nontrivial R] (q : S ι ℂ →ₐ[ℂ] R) (sur : Function.Surjective q)
    (e : ∀ i, q (X i) = y i) (f : ι → Polynomial ℂ)
    (b : ∀ i, (f i).Monic) (m : ∀ i, 0 < (f i).natDegree)
    (z : ∀ i, ((f i).map (algebraMap ℂ R)).eval (y i)=0)
    (k : M *ᵥ delta y = separated fun i => (f i).map (algebraMap ℂ R))
    (V : Submodule ℂ R) (l : Small V M.det) : V = ⊤ := by
  let p (i) := (f i).map (algebraMap ℂ R)
  let r := fun i => divided (p i) (y i)
  have H := compare M _ (lift_other p) k (divided_system z)
  rw [det_diagonal] at H
  apply top_unique
  intro t _
  obtain ⟨u,a⟩ := sur t
  have v : push ι R u * M.det - C t * (∏ i, separated r i) ∈ J (separated p) := by
    have w := move k u q e
    rw [a] at w
    convert (J (separated p)).add_mem w (Ideal.mul_mem_left _ (C t) H) using 1
    ring
  have d (i) : 0 < (p i).natDegree := by unfold p; rw [(b i).natDegree_map]; exact m i
  obtain ⟨g,h,n⟩ := remove (p:=p) z (fun i => (b i).map _) d {x | Small V x}
    (fun i _ j => Small.closed j i (b i)) t .univ (l.factor u) v
  choose c w using fun i => IsAlgClosed.exists_root (f i)
    (show (f i).degree ≠ 0 by
      rw [Polynomial.degree_eq_natDegree (b i).ne_zero]
      exact_mod_cast (m i).ne')
  let E := eval fun j => algebraMap ℂ R (c j)
  have ker : J (separated p) ≤ RingHom.ker E := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change eval _ (along j ((f j).map _))=0
    rw [along_map,eval_point,eval_along,(w j).eq_zero,map_zero]
  have t' : E (g - C t)=0 := ker n
  rw [map_sub,sub_eq_zero] at t'
  have l' := Small.at_point (show Small V g from h) c
  change E g ∈ V at l'
  rw [t'] at l'
  simpa only [E,eval_C] using l'

end SP03.QuadSpan
end
