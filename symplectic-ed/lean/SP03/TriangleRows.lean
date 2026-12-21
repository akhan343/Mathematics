module
public import SP03.TriangleFrame

/-! Pairings of columns and the two projections under transposition. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


abbrev slot (i : I) (b : B) := if b=0 then i else i.swap
def w (i : I) (b : B) := if b=0 then (1:ℂ) else Series.Gauge.Plane.Pole.sign i
def dot (X : ComplexMat 3) (b : B) (i j : I) :=
  ∑ a, w a b * X a i * X (slot a b) j
def bal (d : D) (X : ComplexMat 3) (i j : I) :=
  d i * X i j - dot X 0 i j

variable {d : D} {X : ComplexMat 3}
open Series.Gauge.Plane.Pole

theorem iso (h : critical (diagonal d) X) (i j : I) :
    dot X 1 i j = std 3 ℂ i j := by
  have z : ∀ k, (std 3 ℂ * X) k j = sign k * X k.swap j := by
    intro k
    cases k <;> simp [std_blocks,sign,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
  have b : Xᵀ * (std 3 ℂ * X) = std 3 ℂ := (Matrix.mul_assoc _ _ _).symm.trans h.1
  conv_rhs => rw [← b,Matrix.mul_apply]
  unfold dot
  apply Finset.sum_congr rfl
  intro k _
  rw [z,transpose_apply]
  change sign k * X k i * X k.swap j = _
  ring

theorem test (h : critical (diagonal d) X) (i j : I) :
    sign j * bal d X i j + sign i.swap * bal d X j.swap i.swap = 0 := by
  have b (i j : I) : residual (diagonal d) X i j.swap = sign j * bal d X i j := by
    have t (G : ComplexMat 3) : (G * std 3 ℂ) i j.swap = sign j * G i j := by
      cases j <;> simp [std_blocks,sign,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
    rw [residual,t,transpose_sub,diagonal_transpose,Matrix.sub_mul,Matrix.sub_apply,
      diagonal_mul,Matrix.mul_apply]
    simp only [bal,dot,w,slot,ite_true,one_mul,transpose_apply]
  have t := congrArg (fun G : ComplexMat 3 => G j.swap i) (show _ = _ from (polynomial_system.mp h).2)
  rw [← b,← b,Sum.swap_swap]
  exact eq_neg_iff_add_eq_zero.mp t

theorem dot_expand (X : ComplexMat 3) (b : B) (i j : I) (k : E) :
    dot X b i j =
    (∑ u : B, pm ℂ (b*u)*X (ix k u) i*X (ix k (u+b)) j) +
    (∑ u : B, pm ℂ (b*u)*X (ix (l k) u) i*X (ix (l k) (u+b)) j) +
    (∑ u : B, pm ℂ (b*u)*X (ix (r k) u) i*X (ix (r k) (u+b)) j) := by
  let f (a : I) := w a b * X a i * X (slot a b) j
  have e (m : E) : (∑ u : B, pm ℂ (b*u)*X (ix m u) i*X (ix m (u+b)) j) =
      f (.inl m) + f (.inr m) := by
    rw [show (Finset.univ : Finset B)={0,1} by decide, Finset.sum_pair (by decide : (0:B)≠1)]
    rcases bits b with rfl|rfl <;> rfl
  rw [e,e,e]
  change ∑ a,f a=_
  rw [Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_three]
  fin_cases k
  · change _= (f (.inl 0)+f (.inr 0)) + (f (.inl 1)+f (.inr 1)) + (f (.inl 2)+f (.inr 2))
    abel
  · change _= (f (.inl 1)+f (.inr 1)) + (f (.inl 2)+f (.inr 2)) + (f (.inl 0)+f (.inr 0))
    abel
  · change _= (f (.inl 2)+f (.inr 2)) + (f (.inl 0)+f (.inr 0)) + (f (.inl 1)+f (.inr 1))
    abel

theorem sym_eq (h : critical (diagonal d) X) (i u j v) :
    pm ℂ v * bal d X (ix i u) (ix j v) +
    pm ℂ (u+1) * bal d X (ix j (v+1)) (ix i (u+1)) = 0 := by
  simpa only [sw,sign_ix] using test h (ix i u) (ix j v)

theorem tr_ok (h : critical (diagonal d) X) (v : B) :
    critical (diagonal d) (tr X v) := by unfold tr; split; exact h; exact symmetric_test h

variable {R : Type} [Field R]
def across (d y : I → R) (x : Xs R) (e : E) (s t b v : B) :=
  pm R (b*s)*y (ix (l e) s)*band d x e (s+b) (t+(s+b)) v +
  pm R (b*(t+b))*band d x e s ((t+b)+s) (v+1)*y (ix (r e) t) +
  ∑ u : B, pm R (b*u)*band d x (r e) u (s+u) v*band d x (l e) t (u+b+t) (v+1)

def within (d y : I → R) (x : Xs R) (e : E) (s t b v : B) :=
  (if s+b=t then pm R (b*s)*y (ix e s)*y (ix e t) else 0) +
  (∑ u : B, pm R (b*u)*band d x (r e) s (u+s) (v+1)*band d x (r e) t (u+b+t) (v+1)) +
  ∑ u : B, pm R (b*u)*band d x (l e) u (s+u) v*band d x (l e) (u+b) (t+(u+b)) v

theorem bands (a : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (e : E) (u t v : B) :
    tr X v (ix e u) (ix (l e) t) = band d (coord d X) (r e) u (t+u) v ∧
    tr X v (ix (l e) u) (ix e t) = band d (coord d X) (r e) t (u+t) (v+1) ∧
    tr X v (ix (r e) u) (ix e t) = band d (coord d X) (l e) u (t+u) v ∧
    tr X v (ix e u) (ix (r e) t) = band d (coord d X) (l e) t (u+t) (v+1) := by
  obtain ⟨c,f,g,i⟩ := cyc e
  exact ⟨by simpa only [f,i] using upper a h (r e) u t v,
    by simpa only [f,i] using lower a h (r e) t u v,
    by simpa only [c,g] using upper a h (l e) u t v,
    by simpa only [c,g] using lower a h (l e) t u v⟩

theorem across_eq (a : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (e : E) (s t b v : B) :
    dot (tr X v) b (ix (l e) s) (ix (r e) t) = across d (diagOf X) (coord d X) e s t b v := by
  have z (u : B) : (u+b=t) ↔ (u=t+b) := by revert u t b; decide
  rw [dot_expand _ _ _ _ e,across]
  simp only [fun u => (bands a h e u s v).1, fun u => (bands a h e u t v).2.2.2,
    self a h,upper a h,lower a h,z,mul_ite,ite_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,bx]
  abel

theorem within_eq (a : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (e : E) (s t b v : B) :
    dot (tr X v) b (ix e s) (ix e t) = within d (diagOf X) (coord d X) e s t b v := by
  rw [dot_expand _ _ _ _ e,within]
  simp only [fun u t => (bands a h e u t v).2.1, fun u t => (bands a h e u t v).2.2.1,
    self a h,mul_ite,ite_mul,mul_zero,zero_mul]
  simp only [add_left_inj]
  rw [Finset.sum_eq_single s]
  · split <;> simp_all
  · intro u _ n; simp [n]
  · simp

theorem gram_flip (X : ComplexMat 3) (i j : I) : dot X 0 i j=dot X 0 j i := by
  simp only [dot,w,slot,ite_true,one_mul]
  simp only [mul_comm]

end SP03.Triple.Triangle
