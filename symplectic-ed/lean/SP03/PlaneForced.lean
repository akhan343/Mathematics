module
public import SP03.PlanePencil

/-! Four occupied pairs force two distinct nonzero eigenvalues, even for unnormalized frames. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


open Slice.Four
variable {d : Idx m → ℂ} {K L : Sq 2 ℂ} {s t u v l : ℂ}

theorem forced {n : Fin 4 → Idx m} (o : Oriented n)
    (a : AlgebraicIndependent ℚ d) (h : ∀ j, pairRow d u v s l (n j)) :
    u≠0 ∧ v≠0 ∧ u≠v := by
  obtain ⟨Y,_,b⟩ := o.independent a
  let x := Y default
  have g : Nice n d (point x) (readV x) := (b default).1
  have j : Slice.Four.Valid d (point x) (readV x) := (b default).2
  let z : V ℂ := ![u,v,s,-l]
  have k : z=invariant (point x) := by
    apply mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (o.det a))
    funext i
    have e : Slice.Four.F (d (n i)) (d (n i).swap) (point x)=0 := by
      by_contra ne
      exact occupied g i ((j.1 _).zero (isUnit_iff_ne_zero.mpr ne))
    refine Eq.trans ?_ (lin_eq e).symm
    change lin (d (n i)) (d (n i).swap) ⬝ᵥ z=_
    have t := h i
    unfold pairRow evalCell at t
    simp [dotProduct,z,lin,Fin.sum_univ_succ]
    linear_combination -t
  have e : u=point x 0 := congrFun k 0
  have f : v=point x 1 := congrFun k 1
  rw [e,f]; exact g.1

theorem either_sign (a : AlgebraicIndependent ℚ d) (p : X=A*Bᵀ)
    (h : FourRows X) (K L : Sq 2 ℂ) (k : Kᵀ=K) (j : Lᵀ=L)
    (tr : u+v=(K*L).trace) (det : u*v=(K*L).det)
    (b : A*K+std m ℂ*A*(s • cross)=diagonal d*B)
    (c : B*L+std m ℂ*B*(t • cross)=diagonal d*A) :
    u≠0 ∧ v≠0 ∧ u≠v := by
  obtain ⟨S,hit⟩ := h
  let P := pairRow d u v (s*t) ((K.det-s^2)*(L.det-t^2))
  have e (i : S.val) : ∃ r : Bool, P (signIndex i.val r) := by
    obtain ⟨r,q,w⟩ := hit i
    have z : A (signIndex i.val r) 0 ≠ 0 ∨ A (signIndex i.val r) 1 ≠ 0 := by
      by_contra! y
      apply w
      rw [p,Matrix.mul_apply,Fin.sum_univ_two,y.1,y.2,zero_mul,zero_mul,zero_add]
    rcases row_condition a _ k j tr det b c z with y|y
    · exact ⟨r,y⟩
    · refine ⟨!r,?_⟩
      rw [show signIndex i.val (!r)=(signIndex i.val r).swap by cases r <;> rfl]
      exact y
  choose f v using e
  let T : SignedSelection m 4 := ⟨S,f⟩
  apply forced (s:=s*t) (l:=(K.det-s^2)*(L.det-t^2)) (oriented T) a
  intro q
  have m : indices T q ∈ selected T := (order T q).property
  obtain ⟨i,_,w⟩ := Finset.mem_image.mp m
  rw [← w]
  exact v i

open Polynomial in
theorem spectral {H : Sq 2 ℂ} (tr : u+v=H.trace) (det : u*v=H.det)
    (a : u≠0 ∧ v≠0 ∧ u≠v) : IsUnit H.det ∧ H.charpoly.Separable := by
  have k : H.charpoly=(Polynomial.X-C u)*(Polynomial.X-C v) := by
    rw [charpoly_fin_two,← tr,← det,map_add,map_mul]
    ring
  rw [k,← det]
  refine ⟨isUnit_iff_ne_zero.mpr (mul_ne_zero a.1 a.2.1),?_⟩
  exact separable_X_sub_C.mul separable_X_sub_C (isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr a.2.2)))

end SP03.Series.Gauge.Plane
end

