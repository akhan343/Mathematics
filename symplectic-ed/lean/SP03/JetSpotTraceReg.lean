module
public import SP03.JetSpotTraceTerms

/-! Block compatibility of the tilt and its first derivative. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 300000

open JetFrame.TraceFlow
variable {s : Place} {P T V : M ℂ} {D E' W : M K} {q : B ℂ} {v : B K}

namespace Fits
variable {x y z x₁ y₁ : B ℂ} {X Y Z X₁ Y₁ : B K}

theorem at_l (h : Fits s P D) (S : Match s x X) (z : Match s y Y) :
    Fits s (normTilt P x y 0 0) (normTilt D X Y 0 0) := by
  have U := (Match.k.mul (h 0 1)).neg
  have a : Match s (0:B ℂ) (0:B K) := Match.zero
  have O := (((h 2 2).add ((h 1 1).sub (z.mul a)).tr).add (S.mul (h 1 2))).half
  have B₀ := (Match.k.mul (h 0 2)).neg
  have C := (Match.k.mul (h 0 3)).neg
  have r := At.zero s
  have L := ((((h 2 3).add Match.one).add (S.mul (h 1 3))).scale r).sub ((S.mul z).add (S.mul z))
  have Q := (((h 1 3).scale r).sub (z.add z)).sub (z.mul ((h 2 3).add (S.mul (h 1 3))))
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [normTilt,of_apply]
  · exact Match.zero
  · exact Match.zero
  · exact Match.zero
  · exact Match.zero
  · exact (z.mul U.tr).neg.sub (B₀.tr.scale r)
  · exact Match.zero
  · exact Match.zero
  · exact Match.zero
  · exact (((S.mul z).sub (Match.one.scale r)).mul U.tr).add ((S.mul B₀.tr).scale r)
  · exact ((O.mul U).scale r).neg
  · exact ((O.mul B₀).scale r).neg
  · exact ((O.mul C).scale r).neg
  · exact Match.zero
  · have y₄ := Match.k.mul (((Match.one.sub (O.tr.mul (h 1 1))).scale r).add L.tr)
    exact y₄
  · have y₄ := Match.k.mul (Q.tr.sub ((O.tr.mul (h 1 2)).scale r))
    exact y₄
  · exact Match.zero


theorem at_k (h : Fits s P D) (t : Fits s T E') (S : Match s x X) (b : Match s y Y)
    (a : Match s z Z) (S₁ : Match s x₁ X₁) (z₁ : Match s y₁ Y₁) :
    Fits s (slopeTilt P T x y z x₁ y₁) (slopeTilt D E' X Y Z X₁ Y₁) := by
  have z' := b
  have O := (((h 2 2).add ((h 1 1).sub (z'.mul a)).tr).add (S.mul (h 1 2))).half
  have U := (Match.k.mul (h 0 1)).neg
  have U₁ := (Match.k.mul (t 0 1)).neg
  have B₀ := (Match.k.mul (h 0 2)).neg
  have C := (Match.k.mul (h 0 3)).neg
  have H := (S₁.mul z').add (S.mul z₁)
  have L := (((h 2 3).add Match.one).add (S.mul (h 1 3))).sub (H.add H)
  have Q := ((h 1 3).sub (z₁.add z₁)).sub ((z₁.mul ((h 2 3).add (S.mul (h 1 3)))).add
    (z'.mul ((t 2 3).add ((S₁.mul (h 1 3)).add (S.mul (t 1 3))))))
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [slopeTilt,of_apply]
  · exact Match.zero
  · exact Match.zero
  · exact Match.zero
  · exact Match.zero
  · exact ((z₁.mul U.tr).add (z'.mul U₁.tr)).neg.sub B₀.tr
  · exact Match.zero
  · exact Match.zero
  · exact Match.zero
  · exact (((H.sub Match.one).mul U.tr).add ((S.mul z').mul U₁.tr)).add (S.mul B₀.tr)
  · exact (O.mul U).neg
  · exact (O.mul B₀).neg
  · exact (O.mul C).neg
  · exact Match.zero
  · have y₄ := Match.k.mul ((Match.one.sub (O.tr.mul (h 1 1))).add L.tr)
    exact y₄
  · have y₄ := Match.k.mul (Q.tr.sub (O.tr.mul (h 1 2)))
    exact y₄
  · exact Match.zero


theorem t_l (h : Fits s P D) (m : Match s q v)
    (d : (D 1 1).det≠0) (e : (spinDir D v 1 1).trace≠0) :
    Fits s (traceL P q) (traceL D v) :=
  h.at_l (h.t_s d) (h.t_z (h.spin_dir m) d e)

theorem t_k (h : Fits s P D) (m : Match s q v) (r : Fits s V W)
    (d : (D 1 1).det≠0) (e : (spinDir D v 1 1).trace≠0) :
    Fits s (traceK P q V) (traceK D v W) := by
  have t := h.spin_dir m
  exact h.at_k t (h.t_s d) (h.t_z t d e) (h.t_a t r e) (h.t_s' t r d e) (h.t_z' t r d e)

#print axioms t_k
end Fits

end SP03.Series.JetSpot
end
