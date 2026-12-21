module
public import SP03.PlaneMinor

/-! At a pole in limiting rank two both ordinary-transpose Gram matrices must vanish. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}


variable {Y G : ComplexMat m} {d : Idx m → ℂ}

theorem no_gram (a : AlgebraicIndependent ℚ d) (g : Direction d Y)
    (r : Y.rank≤2) (h : G=Y*Yᵀ) : G=0 := by
  have z := row_zero a g r h
  ext i j
  change G i j=0
  by_contra t
  have v (k : Idx m) : G k i=0 ∨ G k j=0 := by
    have u := mixed r h (L:=G) (Or.inr rfl) i j k k
    rw [z i,z j,z k,row_sym h j i,row_sym h j k,row_sym h i k] at u
    have p : 2 * G i j * (G k i * G k j)=0 := by linear_combination u
    exact mul_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (mul_ne_zero two_ne_zero t))
  have repr (k l : Idx m) :
      G i j * Y k l=Y j l * G k i + Y i l * G k j := by
    have u := mixed r h (L:=Y) (Or.inl rfl) i j k l
    rw [z i,z j,row_sym h j i] at u
    apply mul_left_cancel₀ t
    linear_combination -u
  have w (l : Idx m) : Y i l * Y j l=0 := by
    by_contra p
    obtain ⟨x,y⟩ := mul_ne_zero_iff.mp p
    have f (k : Idx m) (n : Y k l=0) (u : Idx m) : Y k u=0 := by
      obtain b := repr k l
      rw [n,mul_zero] at b
      obtain ⟨s,o⟩ : G k i=0 ∧ G k j=0 := by
        rcases v k with c|c
        · exact ⟨c,by simpa [c,x] using b.symm⟩
        · exact ⟨by simpa [c,y] using b.symm,c⟩
      simpa [s,o,t] using repr k u
    exact (reverse_hit a g.right g.left x).elim
      (fun n => n (f l (g.diag _) i)) (fun n => n (f l.swap (by simpa using g.mate l.swap) i.swap))
  exact t (by rw [h,Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => w k)

theorem Direction.flip (g : Direction d Y) : Direction d Yᵀ := by
  have z : Yᵀ ≠ 0 := fun p => g.nz (by simpa using congrArg Matrix.transpose p)
  refine ⟨z,⟨by simpa using g.origin.2,by simpa using g.origin.1⟩,g.left,
    by simpa using g.right,g.diag,fun i => ?_,by rw [rank_transpose]; exact g.lower⟩
  simpa using g.mate i.swap

theorem null_direction (a : AlgebraicIndependent ℚ d)
    (h : central (f.mapMatrix U) (f.mapMatrix Z)) (b : over (diagonal d) U)
    (r : (f.mapMatrix Z).rank≤2) (e : ¬low 0 Z) :
    ∃ q : ℚ, q < 0 ∧ low q Z ∧
      let Y := Series.part q Z
      Direction d Y ∧ Y.rank=2 ∧ Y*Yᵀ=0 ∧ Yᵀ*Y=0 := by
  obtain ⟨q,u,l,g,v⟩ := obstruction a h b e
  have k := v.trans r
  refine ⟨q,u,l,g,le_antisymm k g.lower,no_gram a g k rfl,?_⟩
  simpa using no_gram a g.flip (by rw [rank_transpose]; exact k) rfl

end Pole

end SP03.Series.Gauge.Plane
end

