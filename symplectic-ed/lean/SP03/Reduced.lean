module
public import SP03.RegularOpen

/-! A direct proof that a square polynomial system with regular zeros
has reduced coordinate algebra. The adjugate of a matrix of divided
differences supplies the local ideal certificate. -/
@[expose] public section
noncomputable section
namespace SP03
open MvPolynomial Matrix
variable {ι : Type} [Fintype ι]

theorem differences (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    ∃ a : ι → MvPolynomial ι ℂ,
      p - C (eval x p) = ∑ j, a j * (X j - C (x j)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a+b,?_⟩
    simp only [map_add,Pi.add_apply,add_mul,Finset.sum_add_distrib,← ha,← hb]
    abel
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨fun j => X i * a j + if j=i then C (eval x p) else 0,?_⟩
    simp only [map_mul,eval_X,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_assoc,← Finset.mul_sum,← ha]
    ring

omit [Fintype ι] in
theorem eval_line_diff (p : MvPolynomial ι ℂ) (x z : ι → ℂ) :
    DifferentiableAt ℂ (fun t : ℂ => eval (x+t • z) p) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; fun_prop
  | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact hp.fun_mul (by fun_prop)

theorem diff_slope (p : MvPolynomial ι ℂ) (x z : ι → ℂ) (a : ι → MvPolynomial ι ℂ)
    (h : p - C (eval x p) = ∑ j, a j * (X j - C (x j))) :
    HasDerivAt (fun t : ℂ => eval (x+t • z) p) (∑ j, eval x (a j) * z j) 0 := by
  have e (t : ℂ) : eval (x+t • z) p =
      eval x p + ∑ j, eval (x+t • z) (a j) * (t * z j) := by
    have g := congrArg (eval (x+t • z)) h
    simp only [map_sub,eval_C,map_sum,map_mul,eval_X,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,add_sub_cancel_left] at g
    exact (sub_eq_iff_eq_add'.mp g)
  simp_rw [e]
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum (A:=fun j t => eval (x+t • z) (a j) * (t*z j))
  intro j _
  simpa using (eval_line_diff (a j) x z).hasDerivAt.fun_mul
    ((hasDerivAt_id' (0:ℂ)).mul_const (z j))

def polys (p : ι → MvPolynomial ι ℂ) (x : ι → ℂ) (i : ι) := eval x (p i)
def systemIdeal (p : ι → MvPolynomial ι ℂ) := Ideal.span (Set.range p)

theorem local_certificate (p : ι → MvPolynomial ι ℂ) (x : ι → ℂ)
    (h : polys p x = 0) (reg : RegularAt (polys p) x) :
    ∃ s : MvPolynomial ι ℂ, eval x s ≠ 0 ∧
      ∀ q, eval x q = 0 → s*q ∈ systemIdeal p := by
  classical
  choose a ha using fun i => differences (p i) x
  let A : Matrix ι ι (MvPolynomial ι ℂ) := of a
  let v := fun i => X i - C (x i)
  have e : A *ᵥ v = p := by
    funext i
    have hi : eval x (p i) = 0 := congrFun h i
    have eq := ha i
    rw [hi,map_zero,sub_zero] at eq
    exact eq.symm
  have sur : Function.Surjective ((eval x).mapMatrix A).mulVec := by
    intro w
    obtain ⟨z,hz⟩ := reg w
    refine ⟨z,?_⟩
    funext i
    exact (diff_slope _ _ z _ (ha i)).unique (hasDerivAt_pi.mp hz i)
  refine ⟨A.det,?_,?_⟩
  · rw [RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp sur)).ne_zero
  have eq : A.adjugate *ᵥ p = A.det • v := by
    rw [← e,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  have mem (i : ι) : A.det * v i ∈ systemIdeal p := by
    change (A.det • v) i ∈ _
    rw [← eq,mulVec,dotProduct]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩)
  intro q hq
  obtain ⟨b,hb⟩ := differences q x
  rw [hq,map_zero,sub_zero] at hb
  rw [hb,Finset.mul_sum]
  apply Ideal.sum_mem
  intro i _
  rw [mul_left_comm]
  exact Ideal.mul_mem_left _ _ (mem i)

def multipliers {R : Type} [CommRing R] (I : Ideal R) (q : R) : Ideal R where
  carrier := {a | a*q ∈ I}
  zero_mem' := by change 0*q ∈ I; simp
  add_mem' := by
    intro a b ha hb
    change (a+b)*q ∈ I
    rw [add_mul]
    exact I.add_mem ha hb
  smul_mem' := by
    intro c a ha
    change (c*a)*q ∈ I
    rw [mul_assoc]
    exact I.mul_mem_left _ ha

omit [Fintype ι] in
theorem eval_mem (p : ι → MvPolynomial ι ℂ) {x : ι → ℂ} (h : polys p x = 0)
    {q} (hq : q ∈ systemIdeal p) : eval x q = 0 := by
  have l : systemIdeal p ≤ RingHom.ker (eval x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact congrFun h i
  exact l hq

theorem regular_membership (p : ι → MvPolynomial ι ℂ)
    (reg : ∀ x, polys p x = 0 → RegularAt (polys p) x) (q : MvPolynomial ι ℂ) :
    q ∈ systemIdeal p ↔ ∀ x, polys p x = 0 → eval x q = 0 := by
  refine ⟨fun h _ e => eval_mem p e h,?_⟩
  intro van
  by_contra bad
  let I := systemIdeal p
  let J := multipliers I q
  have proper : J ≠ ⊤ := by
    rw [ne_eq,Ideal.eq_top_iff_one]
    change ¬ (1: MvPolynomial ι ℂ)*q ∈ I
    rwa [one_mul]
  obtain ⟨M,hM,le⟩ := Ideal.exists_le_maximal J proper
  obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  have ev (s) (hs : s*q ∈ I) : eval x s = 0 := by
    have a := le (show s ∈ J from hs)
    rwa [hx,mem_vanishingIdeal_singleton_iff,aeval_eq_eval] at a
  have root : polys p x = 0 := by
    funext i
    exact ev _ (I.mul_mem_right _ (Ideal.subset_span ⟨i,rfl⟩))
  obtain ⟨s,hs,cert⟩ := local_certificate p x root (reg x root)
  exact hs (ev s (cert _ (van x root)))

abbrev CoordinateRing (p : ι → MvPolynomial ι ℂ) := MvPolynomial ι ℂ ⧸ systemIdeal p

theorem product_algebra {n : ℕ} (p : ι → MvPolynomial ι ℂ)
    (reg : ∀ x, polys p x = 0 → RegularAt (polys p) x)
    (e : {x // polys p x = 0} ≃ Fin n) :
    Nonempty (CoordinateRing p ≃ₐ[ℂ] (Fin n → ℂ)) := by
  let x := fun i => (e.symm i).val
  let F : MvPolynomial ι ℂ →ₐ[ℂ] (Fin n → ℂ) := AlgHom.pi (fun i => aeval (x i) : Fin n → MvPolynomial ι ℂ →ₐ[ℂ] ℂ)
  have sur : Function.Surjective F := by
    intro w
    obtain ⟨q,hq⟩ := interpolate x (Subtype.val_injective.comp e.symm.injective) w
    exact ⟨q.val,funext fun i => hq i⟩
  have ker : systemIdeal p = RingHom.ker F := by
    ext q
    rw [regular_membership p reg,RingHom.mem_ker]
    constructor
    · intro h
      exact funext fun i => h _ (e.symm i).property
    · intro h a ha
      have v := congrFun h (e ⟨a,ha⟩)
      change eval (e.symm (e ⟨a,ha⟩)).val q = 0 at v
      rwa [e.symm_apply_apply] at v
  unfold CoordinateRing
  rw [ker]
  exact ⟨Ideal.quotientKerAlgEquivOfSurjective sur⟩

def criticalIdeal {m : ℕ} (u : Coords m) := systemIdeal (fixedQuadrics u)
abbrev CriticalRing {m : ℕ} (u : Coords m) := CoordinateRing (fixedQuadrics u)

theorem generic_product (m : ℕ) :
    OnOpen fun u : Coords m => Nonempty (CriticalRing u ≃ₐ[ℂ] (Fin (edDegree m) → ℂ)) := by
  refine ((generic_regular m).and (generic_iff_open.mp (degree_spec m))).mono ?_
  rintro u ⟨reg,⟨e⟩⟩
  have h : polys (fixedQuadrics u) = fullSystem u := funext fun x => funext (eval_fixed u x)
  exact product_algebra _ (by rwa [h]) (by rwa [h])

theorem generic_dimension (m : ℕ) :
    OnOpen fun u : Coords m =>
      Module.Finite ℂ (CriticalRing u) ∧ Module.finrank ℂ (CriticalRing u) = edDegree m := by
  refine (generic_product m).mono ?_
  rintro u ⟨e⟩
  exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    by simpa using e.toLinearEquiv.finrank_eq⟩

end SP03
end
