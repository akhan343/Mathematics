module
public import SP03.OddSupport

/-! Moving the isolated pair to the unused index in the sparse no-pole argument. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open Series.Gauge.Plane.Pole Matching
namespace Recursion
variable {n : ℕ}

open Series
variable {m : ℕ} {D Y : ComplexMat m}

theorem move_side (e : Fin m ≃ Fin m) (c : side D Y) : side (place e D) (place e Y) := by
  have t (A : ComplexMat m) : place e Aᵀ=(place e A)ᵀ := rfl
  rw [central_side_eq] at c ⊢
  obtain ⟨r,v⟩ := c
  unfold skew residual at v ⊢
  exact ⟨by simpa only [map_mul,t,place_std,map_zero] using congrArg (place e) r,
    by simpa only [t,map_mul,map_neg,map_sub,place_std] using congrArg (place e) v⟩

theorem move_orth (e : Fin m ≃ Fin m) (c : Orth D Y) : Orth (place e D) (place e Y) := by
  have t (A : ComplexMat m) : place e Aᵀ=(place e A)ᵀ := rfl
  unfold Orth Balance at c ⊢
  simpa only [t,map_mul,map_sub,place_std] using congrArg (place e) c

theorem move_clear (e : Fin m ≃ Fin m) {S T : Set (Entry m)} (v : ClearAt T (place e D))
    (zR : ∀ i j, (i,j) ∈ T → ((both e).symm i,(both e).symm j) ∈ S) : ClearAt S D := by
  intro Y c u w r
  apply (place e).injective
  rw [map_zero]
  have tr (A : ComplexMat m) : place e Aᵀ=(place e A)ᵀ := rfl
  have zero (i j : Idx m) (z : (i,j) ∈ T) : place e Y i j=0 := by
    have k := place_apply e Y ((both e).symm i) ((both e).symm j)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at k
    exact k.trans (r _ _ (zR i j z))
  have b := move_side e c.2
  have g := move_orth e w
  rw [tr,tr] at b g
  have f := move_side e c.1
  rw [map_zero] at b f
  exact v (place e Y) ⟨f,b⟩ (move_orth e u) g zero

theorem clear {d : Idx (1+n) → ℂ} (a : AlgebraicIndependent ℚ d) :
    ClearAt (support n) (diagonal d) := by
  let e := perm n
  have v : ClearAt (positions (1+n)) (place e (diagonal d)) := by
    have t : place e (diagonal d)=diagonal (d ∘ (both e).symm) := by
      ext i j
      obtain ⟨i,rfl⟩ := (both e).surjective i
      obtain ⟨j,rfl⟩ := (both e).surjective j
      simp [place_apply,diagonal_apply]
    rw [t]; exact sparse_clear (a.comp (both e).symm (both e).symm.injective)
  exact move_clear e v retained

theorem facts {w : Weights n} (a : AlgebraicIndependent ℚ w) :
    Finite (Roots (datum w)) ∧ Module.Finite ℂ (AlgebraAt (datum w)) ∧
      finrank ℂ (AlgebraAt (datum w))=edDegree (1+n) := by
  obtain ⟨d,h,_,_⟩ := independent_on_open (P:=fun _ : Idx (1+n) → ℂ => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  have z : ∀ i j, (i,j)∉support n → diagonal d i j=0 := by
    intro i j q
    exact diagonal_apply_ne _ (fun g => q (g ▸ diag _))
  have s := sample a
  refine ⟨?_,coordinate_specialization s (clear h) z⟩
  let := sample_finite s (sample_integral s (sample_clear s (clear h) z))
  let f (i : Roots (datum w)) : {X // critical (datum w) X} := ⟨_,Triple.Asym.zero_iff.mpr i.property⟩
  exact Finite.of_injective f fun _ _ e =>
    Subtype.ext (congrArg (fun x : {X // critical (datum w) X} => x.val) e)

end Recursion

end SP03.Odd
