module
public import SP03.FirstOrder

/-! Distinct lifts of the same central point have distinct compressed
first derivatives. In particular no later fractional exponent occurs. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {U Z V H P Q : ComplexMat m} {X Y A B : Mat m F} {q : ℚ}

theorem late_tangent (a : ConeStep H A 1) (b : ConeStep H B 1)
    (h : Cut H P) (g : Cut (sharp H) Q) (l : 1 < q) (d : low q (A-B))
    (r : Infinitesimal H (part q (A-B))) :
    let R := compress P Q (part q (A-B))
    let T := compress P Q (part 1 A)
    sharp R*T + sharp T*R = 0 := by
  obtain ⟨la,ta⟩ := a.restrict h
  obtain ⟨lb,tb⟩ := b.restrict h
  have same := low_iff.mp d 1 l
  rw [part_sub,sub_eq_zero] at same
  have e : sharp ((A-B)*datum P)*(A*datum P)+sharp (B*datum P)*((A-B)*datum P)=0 := by
    have k : sharp (A*datum P)*(A*datum P)=sharp (B*datum P)*(B*datum P) := by
      rw [sharp_mul,sharp_mul,Matrix.mul_assoc,← Matrix.mul_assoc (sharp A),a.left,
        Matrix.mul_assoc (sharp (datum P)) (sharp B),← Matrix.mul_assoc (sharp B),b.left]
    rw [Matrix.sub_mul,sharp_sub,Matrix.sub_mul,Matrix.mul_sub,k]
    abel
  have f := d.right (datum_low P)
  have t := congrArg (part (q+1)) e
  rw [part_add,part_mul f.adj la,add_comm q,part_mul lb.adj f,part_adj f,part_adj lb,
    ta,tb,← same,right_part d (datum_low _),part_data,sharp_mul,sharp_mul,h.self,part_zero] at t
  dsimp only
  rw [compressed_product h g (r.vanish h).1 (a.inf.vanish h).2,
    compressed_product h g (a.inf.vanish h).1 (r.vanish h).2]
  simpa only [Matrix.mul_assoc] using t

theorem late_zero (a : ConeStep H A 1) (b : ConeStep H B 1)
    (h : Cut H P) (g : Cut (sharp H) Q) (l : 1 < q) (d : low q (A-B))
    (r : Infinitesimal H (part q (A-B))) (n : Normal H V)
    (s : sharp (compress P Q (part 1 A))*compress P Q V =
      sharp (compress P Q V)*compress P Q (part 1 A)) :
    (sharp (part q (A-B))*V).trace=0 := by
  have k := a.reverse_quad h g
  rw [ite_eq_left rfl] at k
  have z : Q*compress P Q V = compress P Q V := by
    rw [compress,← Matrix.mul_assoc,← Matrix.mul_assoc,g.sq]
  rw [← compressed_trace h g r n]
  exact tangent_price k z s (late_tangent a b h g l d r)

theorem step_at (a : AlgebraicIndependent ℚ (flat U)) (x : Above U Z) :
    ConeStep (flipJ Z) (flipJ (scale x.val)) 1 := by
  have k := step_of_critical a x.property.1 (first_order a x.property.1) zero_lt_one le_rfl
  rwa [x.property.2] at k

def transverse (P Q : ComplexMat m) (x : Above U Z) :=
  compress P Q (part 1 (flipJ (scale x.val)))

theorem transverse_normal (a : AlgebraicIndependent ℚ (flat U))
    (h : Cut (flipJ Z) P) (g : Cut (sharp (flipJ Z)) Q) (x : Above U Z) :
    sharp (transverse P Q x) * compress P Q (U-Z) =
      sharp (compress P Q (U-Z)) * transverse P Q x := by
  have w : over Z (scale x.val) := ⟨integral_scale a x.property.1,x.property.2⟩
  have c := central_at a x.property.1
  rw [x.property.2] at c
  exact (step_at a x).residual h g (w.input0 U) (central_normal c) (branch_residual x.property.1)

theorem difference_one (a : AlgebraicIndependent ℚ (flat U))
    (h : Cut (flipJ Z) P) (g : Cut (sharp (flipJ Z)) Q)
    (x y : Above U Z) (ne : x ≠ y) :
    (sharp (transverse P Q x - transverse P Q y)*compress P Q (U-Z)).trace ≠ 0 := by
  obtain ⟨q,_,d,k⟩ := first_difference a x y ne
  have w : over Z (scale x.val) := ⟨integral_scale a x.property.1,x.property.2⟩
  have v : over Z (scale y.val) := ⟨integral_scale a y.property.1,y.property.2⟩
  have f := step_at a x
  have t := step_at a y
  have c := central_at a x.property.1
  rw [x.property.2] at c
  have n := central_normal c
  let A := flipJ (scale x.val)
  let B := flipJ (scale y.val)
  have e : A-B = flipJ (scale x.val-scale y.val) := by
    simp only [A,B,flipJ,Matrix.mul_sub,Matrix.sub_mul]
  have z : low q (A-B) := by rw [e]; exact d.flip
  have r : Infinitesimal (flipJ Z) (part q (A-B)) := by
    rw [e,part_flip d]
    obtain ⟨i,j⟩ := leading_tangent w v x.property.1.1 y.property.1.1 d
    exact ⟨i,j⟩
  have u : (sharp (part q (A-B))*(U-Z)).trace ≠ 0 := by
    rw [e,part_flip d,price_trace,neg_ne_zero]
    exact k
  obtain l|l|l := lt_trichotomy q 1
  · have i := low_iff.mp f.order q l
    have j := low_iff.mp t.order q l
    rw [part_sub,sub_eq_zero] at i j
    exact (u (by rw [part_sub,show part q A=part q B from i.trans j.symm,sub_self,
      sharp_zero,zero_mul,trace_zero])).elim
  · subst q
    rw [← compressed_trace h g r n,part_sub,compress,Matrix.mul_sub,Matrix.sub_mul] at u
    exact u
  · exact (u (late_zero f t h g l z r n (transverse_normal a h g x))).elim

theorem transverse_injective (a : AlgebraicIndependent ℚ (flat U))
    (h : Cut (flipJ Z) P) (g : Cut (sharp (flipJ Z)) Q) :
    Function.Injective (transverse (U:=U) (Z:=Z) P Q) := by
  intro x y e
  by_contra ne
  apply difference_one a h g x y ne
  rw [e,sub_self,sharp_zero,zero_mul,trace_zero]

end SP03.Series
end
