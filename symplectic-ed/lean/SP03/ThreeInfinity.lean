module
public import SP03.ThreeCritical

/-! At infinity the constant symplectic equation and its homogeneous specialization have the same obstruction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}


theorem balance_critical (h : critical U Z) : Balance ((U-Z)ᵀ*Z) :=
  (bal_skew _).mp (polynomial_system.mp h).2

theorem orth_critical (h : critical U Z)
    (b : low 0 U) (l : low q Z) : Orth (Series.part 0 U) (Series.part q Z) := by
  have k := lead_bal (orth (balance_critical h)) ((b.tr.left l).sub (l.tr.right b))
  rwa [part_sub,left_part b.tr l,right_part l.tr b,part_transpose,part_transpose] at k

theorem infinity_critical (h : critical U Z)
    (b : low 0 U) (l : low q Z) (n : q < 0) :
    SP03.Series.side 0 (Series.part q Z) := by
  have k := lead_bal (balance_critical h) (((b.mono n.le).sub l).tr.mul l)
  rw [part_mul ((b.mono n.le).sub l).tr l,part_transpose,part_sub,low_iff.mp b _ n] at k
  have r := congrArg (Series.part (q+q)) (show Zᵀ*std m F*Z = std m F from h.1)
  rw [part_mul (l.tr.right jlow) l,right_part l.tr jlow,jpart,part_transpose,
    low_iff.mp jlow _ (add_neg n n)] at r
  rw [central_side_eq]
  exact ⟨r,(bal_skew _).mpr k⟩

variable {d : Idx m → ℂ}

theorem critical_obstruction (a : AlgebraicIndependent ℚ d)
    (h : critical U Z) (b : over (diagonal d) U) (e : ¬low 0 Z) :
    ∃ Y : ComplexMat m, Direction d Y := by
  obtain ⟨f⟩ := complex_model
  have c' := (Series.transport f _ _).mp h
  have v : Z≠0 := by rintro rfl; exact e (fun _ _ _ _ => rfl)
  obtain ⟨q,l,n⟩ := leading v
  have k : q<0 := lt_of_not_ge fun u => e (l.mono u)
  have s : critical Uᵀ Zᵀ := transpose_branch h
  have t := orth_critical h b.1 l
  have r := orth_critical s b.1.tr l.tr
  rw [b.2] at t
  rw [part_transpose,part_transpose,b.2,diagonal_transpose] at r
  have y := critical_zero_diagonal a c' l k.ne b
  have c : central 0 (Series.part q Z) := by
    refine ⟨infinity_critical h b.1 l k,?_⟩
    rw [transpose_zero,← part_transpose]
    exact infinity_critical s b.1.tr l.tr k
  exact ⟨_,n,c,t,r,y,zero_mate a t r,two_rows a t r y n⟩

theorem ed_no_escape_three {d : Idx 3 → ℂ} {U Z : Mat 3 F}
    (a : AlgebraicIndependent ℚ d) (h : critical U Z) (b : over (diagonal d) U) :
    low 0 Z := by
  by_contra e
  obtain ⟨Y,g⟩ := critical_obstruction a h b e
  exact no_direction_three a g

end Pole

end SP03.Series.Gauge.Plane
end

