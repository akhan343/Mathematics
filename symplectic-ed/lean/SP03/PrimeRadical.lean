module
public import SP03.PrimeEquations
public import SP03.Reduced

/-! Reducedness at a regular fiber, including in positive characteristic.
The adjugate of the divided-difference matrix gives the local ideal certificate. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift MvPolynomial
variable {m : ℕ} {K : Type} [Field K]

variable {ι : Type} [Fintype ι]

theorem differences (p : MvPolynomial ι K) (x : ι → K) :
    ∃ a : ι → MvPolynomial ι K,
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

theorem coefficient {U Y : Mat m K} {i : Entry m} {a : Entry m → Pol m K}
    (e : equations U i = ∑ j, a j * (X j - C (entries Y j))) (j : Entry m) :
    eval (entries Y) (a j) = jac U Y i j := by
  let H : Mat m K := single j.1 j.2 1
  have l := linear_coeff Y U H i
  rw [e,map_sum,Finset.sum_eq_single j] at l
  · rw [map_mul,along_X,show entries H j = 1 by simp [entries,H],
      Polynomial.C_1,mul_one,show (1:ℕ)=0+1 from rfl,Polynomial.coeff_mul_X,along_zero] at l
    exact l
  · intro x _ n
    have z : entries H x = 0 := by
      simp [entries,H,show ¬ (j.1=x.1 ∧ j.2=x.2) from
        fun w => n (Prod.ext w.1 w.2).symm]
    rw [map_mul,along_X,z,map_zero,mul_zero,mul_zero]
  · simp

theorem local_ideal {U Y : Mat m K} (s : Simple U Y) :
    ∃ d : Pol m K, eval (entries Y) d ≠ 0 ∧
      ∀ q, eval (entries Y) q = 0 → d*q ∈ ideal U := by
  classical
  let x := entries Y
  let p := equations U
  choose a ha using fun i => differences (p i) x
  let A : Matrix (Entry m) (Entry m) (Pol m K) := of a
  let v := fun i => X i - C (x i)
  have e : A *ᵥ v = p := by
    funext i
    have hi : eval x (p i) = 0 := by rw [show p=equations U from rfl,← show entries Y=x from rfl,
      poly_eq,s.1,Matrix.zero_apply]
    have eq := ha i
    rw [hi,map_zero,sub_zero] at eq
    exact eq.symm
  have det : (eval x).mapMatrix A = jac U Y :=
    Matrix.ext fun i j => coefficient (a:=a i) (congrFun e.symm i) j
  refine ⟨A.det,by rw [RingHom.map_det,det]; exact s.2,?_⟩
  have eq : A.adjugate *ᵥ p = A.det • v := by
    rw [← e,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  have mem (i) : A.det * v i ∈ ideal U := by
    change (A.det • v) i ∈ _
    rw [← eq,mulVec,dotProduct]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩)
  intro q hq
  obtain ⟨b,hb⟩ := differences q (entries Y)
  rw [hq,map_zero,sub_zero] at hb
  rw [hb,Finset.mul_sum]
  apply Ideal.sum_mem
  intro i _
  rw [mul_left_comm]
  exact Ideal.mul_mem_left _ _ (mem i)

theorem mem_zero {U Y : Mat m K} (e : eqs U Y = 0) {q : Pol m K}
    (h : q ∈ ideal U) : eval (entries Y) q = 0 := by
  have z : ideal U ≤ RingHom.ker (eval (entries Y)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change eval (entries Y) (equations U i)=0
    rw [poly_eq,e,Matrix.zero_apply]
  exact z h

theorem regular_membership [IsAlgClosed K] {U : Mat m K} (reg : Regular U) (q : Pol m K) :
    q ∈ ideal U ↔ ∀ Y, eqs U Y = 0 → eval (entries Y) q = 0 := by
  refine ⟨fun h _ e => mem_zero e h,?_⟩
  intro van
  by_contra bad
  let I := ideal U
  let J := SP03.multipliers I q
  have proper : J ≠ ⊤ := by
    rw [ne_eq,Ideal.eq_top_iff_one]
    change ¬ (1: Pol m K)*q ∈ I
    rwa [one_mul]
  obtain ⟨M,hM,le⟩ := Ideal.exists_le_maximal J proper
  obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  have ev (s) (hs : s*q ∈ I) : eval x s = 0 := by
    have a := le (show s ∈ J from hs)
    rwa [hx,mem_vanishingIdeal_singleton_iff,aeval_eq_eval] at a
  let Y : Mat m K := of fun i j => x (i,j)
  have root : eqs U Y = 0 := by
    ext i j
    rw [show eqs U Y i j = _ from (poly_eq Y U (i,j)).symm]
    exact ev _ (I.mul_mem_right _ (Ideal.subset_span ⟨(i,j),rfl⟩))
  obtain ⟨s,hs,cert⟩ := local_ideal (U:=U) (Y:=Y) ⟨root,reg Y root⟩
  exact hs (ev s (cert _ (van Y root)))

end SP03.PrimeFiber
