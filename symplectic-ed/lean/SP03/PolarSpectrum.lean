module
public import SP03.PolarExclude
public import SP03.Projectors

/-! An invariant totally null subspace of a symmetric matrix with simple spectrum is zero. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Polar
open Matrix Gauge.Plane.Pole
variable {m : ℕ} {U X V : Mat m F} {D W P Q : ComplexMat m} {q g : ℚ}

theorem isolate {B C : ComplexMat m} {d : Idx m → ℂ}
    (v : Function.Injective d) (h : diagonal d * B=B*C) (i : Idx m) :
    ∃ T, B*T=diagonal (selector i)*B := by
  have e (s : Finset (Idx m)) : ∃ T : ComplexMat m,
      (∀ j, (B*T) i j=B i j) ∧ ∀ k∈s, k≠i → ∀ j, (B*T) k j=0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp⟩
    | @insert p s hp ih =>
      obtain ⟨T,a,b⟩ := ih
      by_cases u : p=i
      · subst p
        exact ⟨T,a,fun k t f => b k ((Finset.mem_insert.mp t).resolve_left f) f⟩
      let L := (d i-d p)⁻¹ • (C*T-d p • T)
      have r (k j) : (B*L) k j = (d i-d p)⁻¹*((d k-d p)*(B*T) k j) := by
        simp only [L,Matrix.mul_smul,Matrix.mul_sub,← Matrix.mul_assoc B C,← h,
          Matrix.mul_assoc (diagonal d),Matrix.smul_apply,Matrix.sub_apply,diagonal_mul,
          smul_eq_mul,sub_mul]
      refine ⟨L,fun j => ?_,fun k t f j => ?_⟩
      · rw [r,inv_mul_cancel_left₀ (sub_ne_zero.mpr (v.ne (Ne.symm u))),a]
      · rw [r]
        rcases Finset.mem_insert.mp t with rfl|w
        · simp
        · rw [b k w f j,mul_zero,mul_zero]
  obtain ⟨T,a,b⟩ := e Finset.univ
  refine ⟨T,?_⟩
  ext k j
  by_cases t : k=i
  · subst k; simp [a,selector]
  · simp [b k (Finset.mem_univ _) t,selector,t]

theorem null_invariant {G Y C : ComplexMat m} (s : Gᵀ=G) (h : G.charpoly.Separable)
    (z : Yᵀ*Y=0) (v : G*Y=Y*C) : Y=0 := by
  obtain ⟨R,d,u,a,e⟩ := spectral_basis h
  have t := congrArg Matrix.transpose e
  rw [transpose_mul,transpose_mul,s,diagonal_transpose] at t
  have k : (Rᵀ*R)*diagonal d = diagonal d*(Rᵀ*R) := by
    rw [Matrix.mul_assoc,← e,← Matrix.mul_assoc,t,Matrix.mul_assoc]
  let w : Idx m → ℂ := fun i => (Rᵀ*R) i i
  have gr : Rᵀ*R=diagonal w := diagonal_commutant a k
  have nz (i) : w i≠0 := by
    have p := (transpose_unit u).mul ((Matrix.isUnit_iff_isUnit_det _).mpr u)
    rw [gr,Matrix.isUnit_iff_isUnit_det,det_diagonal,isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff] at p
    exact p i (Finset.mem_univ _)
  let B := R⁻¹ * Y
  have y : R*B=Y := Matrix.mul_nonsing_inv_cancel_left _ _ u
  have j : diagonal d*B=B*C := by
    apply ((Matrix.isUnit_iff_isUnit_det _).mpr u).mul_left_cancel
    rw [← Matrix.mul_assoc,← e,Matrix.mul_assoc,y,v,← Matrix.mul_assoc,y]
  suffices o : B=0 by rw [← y,o,Matrix.mul_zero]
  ext i l
  obtain ⟨T,r⟩ := isolate a j i
  have p : (B*T)ᵀ*diagonal w*(B*T)=0 := by
    rw [← gr,← Matrix.mul_assoc _ Rᵀ R,Matrix.mul_assoc _ R,← transpose_mul,← Matrix.mul_assoc R,y,
      transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Yᵀ,z,Matrix.zero_mul,Matrix.mul_zero]
  rw [r] at p
  have f := congrArg (fun M => M l l) p
  simp [Matrix.mul_apply,selector,diagonal_apply] at f
  simpa [nz] using f


theorem exchange {Y : ComplexMat m} (f : Full Y) (z : Yᵀ*D*W=0) :
    ∃ C, D*W=Y*C := by
  obtain ⟨A,B,a⟩ := f
  refine ⟨A*(D*W),?_⟩
  have h := congrArg (fun T => T*(D*W)) a
  rw [Matrix.mul_assoc] at z
  simpa only [Matrix.add_mul,Matrix.mul_assoc,z,Matrix.mul_zero,add_zero,Matrix.one_mul]
    using h.symm

theorem no_exchange (v : SimpleGram D) (f : Full W) (h : Full Wᵀ)
    (z : W*Wᵀ=0) (r : W*Dᵀ*W=0) : W=0 := by
  have t := congrArg Matrix.transpose r
  rw [transpose_mul,transpose_mul,transpose_transpose,← Matrix.mul_assoc,transpose_zero] at t
  obtain ⟨A,a⟩ := exchange f t
  obtain ⟨B,b⟩ := exchange h (D:=Dᵀ) (W:=W) (by rw [transpose_transpose,r])
  have e : Dᵀ*D*Wᵀ=Wᵀ*(B*A) := by
    rw [Matrix.mul_assoc,a,← Matrix.mul_assoc,b,Matrix.mul_assoc]
  have k := null_invariant (G:=Dᵀ*D) (by rw [transpose_mul,transpose_transpose])
    v.2 (Y:=Wᵀ) (by rw [transpose_transpose,z]) e
  exact transpose_eq_zero.mp k

theorem excluded (v : SimpleGram D) (b : part 0 U=D)
    (c : Family U X) (l : low q X) (w : part q X=W) (n : q<0)
    (f : Full W) (z : W*Wᵀ=0) (a : Rigid W) : W=0 := by
  have r := necessary c l w n f z a
  rw [b] at r
  obtain ⟨P,Q,_,t,_⟩ := a
  exact no_exchange v f ⟨Q,P,by rw [transpose_transpose,add_comm,t]⟩ z r

end SP03.Series.Polar
end
