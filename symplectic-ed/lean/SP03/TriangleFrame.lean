module
public import SP03.TriangleSolve

/-! Coordinates on the diagonal critical locus in rank three. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


open Series.Gauge.Plane.Pole
abbrev E := Fin 3
abbrev B := ZMod 2
abbrev C := B × B
abbrev Xs (R : Type) := E → C → R
abbrev l (e : E) := e+1
abbrev r (e : E) := e+2
def ix (i : E) (u : B) : I := if u=0 then .inl i else .inr i

theorem bits (a : B) : a=0 ∨ a=1 := by revert a; decide +kernel
theorem cols (a : C) : a=(0,0) ∨ a=(0,1) ∨ a=(1,0) ∨ a=(1,1) := by
  revert a; decide +kernel
theorem sw (i u) : (ix i u).swap = ix i (u+1) := by
  rcases bits u with rfl|rfl <;> simp [ix,show (1:B)+1=0 by decide]
theorem cover (i : I) : ∃ j u, i=ix j u := by
  rcases i with i|i
  · exact ⟨i,0,rfl⟩
  · exact ⟨i,1,rfl⟩
theorem cyc (e : E) : l (l e)=r e ∧ l (r e)=e ∧ r (l e)=e ∧ r (r e)=l e := by
  revert e; decide
theorem diff (e : E) : e ≠ l e ∧ e ≠ r e ∧ l e ≠ r e := by revert e; decide

variable {R : Type} [Field R]
def pm (R : Type) [Field R] (t : B) : R := if t=0 then 1 else -1

@[simp] theorem pm0 : pm R 0 = 1 := rfl
@[simp] theorem pm1 : pm R 1 = -1 := rfl
theorem sign_ix (i u) : sign (ix i u) = pm ℂ u := by unfold ix pm; split <;> rfl

def coeff (d : I → R) (e : E) (a : C) (u : B) : R :=
  if u=0 then pm R a.1 * (d (ix (r e) (a.1+1))-pm R a.2*d (ix (l e) 1))
  else pm R a.2*d (ix (l e) 0) - d (ix (r e) a.1)

variable {d : D} {X : ComplexMat 3}

theorem symmetric_test (h : critical (diagonal d) X) :
    critical (diagonal d) Xᵀ := diagonal_transpose d ▸ Series.transpose_branch h

theorem orthogonal (h : critical (diagonal d) X) : Orth (diagonal d) X := by
  obtain ⟨f⟩ := Series.complex_model
  apply (orth_map f.symm.toRingHom _ _).mp
  exact orth (balance_critical ((Series.transport f.symm _ _).mp h))

theorem coeff_ne (a : AlgebraicIndependent ℚ d) (e : E) (c : C) :
    coeff d e c 0 ≠ 0 := by
  have h : ix (r e) (c.1+1) ≠ ix (l e) 1 := by
    have z := (diff e).2.2.symm
    simp [ix]
    split <;> simp [z]
  have k : pm ℂ c.1 ≠ 0 := by unfold pm; split <;> simp
  simp only [coeff,ite_true,mul_ne_zero_iff]
  refine ⟨k,sub_ne_zero.mpr fun v => h ((Series.Gauge.Plane.distinct_data a).2.1 ?_)⟩
  dsimp only
  rw [v]
  unfold pm
  split <;> simp

def coord (d : D) (X : ComplexMat 3) (e : E) (c : C) : ℂ :=
  (X (ix (l e) 0) (ix (r e) c.1) + pm ℂ c.2*X (ix (r e) c.1) (ix (l e) 0)) /
    (2*coeff d e c 0)

theorem component (a : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (e : E) (c : C) (u : B) :
    2 * coeff d e c u * coord d X e c =
      X (ix (l e) u) (ix (r e) (c.1+u)) +
      pm ℂ c.2 * X (ix (r e) (c.1+u)) (ix (l e) u) := by
  have n := mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) (coeff_ne a e c)
  rcases bits u with rfl|rfl
  · rw [coord,mul_div_cancel₀ _ n,add_zero]
  have s := relation (orthogonal h) (ix (l e) 0) (ix (r e) c.1)
  have t := relation (orthogonal (symmetric_test h)) (ix (l e) 0) (ix (r e) c.1)
  simp only [sw,zero_add,sign_ix,pm0,one_mul,transpose_apply] at s t
  rw [coord,← mul_div_assoc,div_eq_iff n]
  simp only [coeff,one_ne_zero,ite_false,ite_true]
  rcases bits c.1 with z|z <;> rcases bits c.2 with q|q <;>
    simp only [z,q,pm1,pm0] at s t ⊢ <;>
    first | linear_combination 2*s + 2*t | linear_combination 2*s-2*t |
            linear_combination -2*s+2*t | linear_combination -2*s-2*t

def band (d : I → R) (x : Xs R) (e : E) (u h v : B) : R :=
  coeff d e (h,0) u * x e (h,0) + pm R v * coeff d e (h,1) u * x e (h,1)

def tr (X : ComplexMat 3) (v : B) := if v=0 then X else Xᵀ

theorem entry (a : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (e : E) (u b v : B) :
    tr X v (ix (l e) u) (ix (r e) (b+u)) = band d (coord d X) e u b v := by
  have s := component a h e (b,0) u
  have t := component a h e (b,1) u
  simp only [pm1,pm0] at s t
  rcases bits v with rfl|rfl <;> simp [tr,band]
  · linear_combination -s/2 - t/2
  · linear_combination -s/2 + t/2

theorem bx (h u : B) : (h+u)+u=h := by revert h u; decide
theorem upper (a : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (e : E) (u b v : B) :
    tr X v (ix (l e) u) (ix (r e) b) = band d (coord d X) e u (b+u) v := by
  simpa only [bx] using entry a h e u (b+u) v
theorem lower (a : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (e : E) (u b v : B) :
    tr X v (ix (r e) b) (ix (l e) u) = band d (coord d X) e u (b+u) (v+1) := by
  rw [← upper a h]
  rcases bits v with rfl|rfl <;> rfl

def diagOf (X : ComplexMat 3) : D := fun i => X i i

theorem self (a : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (i : E) (u b v : B) :
    tr X v (ix i u) (ix i b) = if u=b then diagOf X (ix i u) else 0 := by
  have c : critical (diagonal d) (tr X v) := by
    unfold tr; split; exact h; exact symmetric_test h
  split
  · subst b; unfold tr; split <;> rfl
  next n =>
    have t : b=u+1 := by revert n; clear c; revert u b; decide
    rw [t,← sw]
    exact zero_mate a (orthogonal c) (orthogonal (symmetric_test c)) _

theorem of_bands (P : I → I → Prop)
    (f : ∀ i u b, P (ix i u) (ix i b))
    (g : ∀ e u b, P (ix (l e) u) (ix (r e) b))
    (k : ∀ e u b, P (ix (r e) b) (ix (l e) u)) :
    ∀ i j, P i j := by
  intro i j
  obtain ⟨i,u,rfl⟩ := cover i
  obtain ⟨j,b,rfl⟩ := cover j
  have s : ∀ i j : E, i=j ∨ (∃ e, i=l e ∧ j=r e) ∨ (∃ e,i=r e ∧ j=l e) := by decide
  rcases s i j with rfl|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
  · apply f
  · apply g
  · apply k

theorem recover (a : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    {Y} (k : critical (diagonal d) Y)
    (e : diagOf X=diagOf Y) (w : coord d X=coord d Y) : X=Y := by
  apply Matrix.ext
  change ∀ i j,tr X 0 i j=tr Y 0 i j
  apply of_bands
  · intro i u b; rw [self a h,self a k,e]
  · intro i u b; rw [upper a h,upper a k,w]
  · intro i u b; rw [lower a h,lower a k,w]

end SP03.Triple.Triangle
