module
public import SP03.JetSpotMarkMap
public import SP03.JetSpotEval
public import SP03.JetSpotMarkSample

/-! The marked cubic obstruction survives at an independent diagonal. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

variable {s : Place} {P T A B₁ C L : M ℂ} {D E J H W N : M K} {q : B ℂ} {v : B K}

theorem Fits.mark_second (h : Fits s P D) (t : Fits s T E)
    (a : Fits s A J) (b : Fits s B₁ H) (c : Fits s C W)
    (hd : (D 1 1).det≠0) (ht : (D 1 1).trace≠0) :
    Fits s (markSecond P T A B₁ C) (markSecond D E J H W) := by
  have m := (At.one s).half
  have p := h.plan hd ht
  have l := (p.dlin (h.deriv t hd ht)).add p.quadratic
  have r := (l.sub ((c.mul h).scale m)).sub (((a.mul a).mul h).scale m)
  exact (r.sub ((a.mul h).mul b)).sub (((h.mul b).mul b).scale m)

theorem Fits.mark_third (h : Fits s P D) (t : Fits s T E)
    (a : Fits s A J) (b : Fits s B₁ H) (l : Fits s L N)
    (hd : (D 1 1).det≠0) (ht : (D 1 1).trace≠0) :
    Fits s (markThird P T A B₁ L) (markThird D E J H N) := by
  have m := (At.one s).half
  have z : At s (1/4) (1/4) := by
    have j : At s 4 4 := by simpa using At.nat s 4
    exact (At.one s).div j (by decide +kernel)
  have x := (h.plan hd ht).dquad (h.deriv t hd ht)
  have r := (x.add (a.mul l)).add (l.mul b)
  have y := ((((a.mul a).mul a).mul h).add (((h.mul b).mul b).mul b)).scale z
  exact (r.add y).add (((((a.mul a).mul h).mul b).add (((a.mul h).mul b).mul b)).scale m)

theorem Fits.gap (h : Fits s P D) (e : Match s q v) (hd : (D 1 1).det≠0)
    (ht : (D 1 1).trace≠0) (n : spinSlope D v≠0) : At s (markGap P q) (markGap D v) := by
  have p := (h.plan hd ht).linear
  have f := (e.mul (p 2 0)).neg
  have r := Fits.markC (((p 3 2).neg.add f.tr).mul Match.k)
  have j := (At.two s).inv (by decide +kernel)
  have l : Fits s (markLeft P q) (markLeft D v) :=
    Fits.spinA ((p 3 3).sub (((p 3 1).mul e).mul (h 2 3))).tr
      (((h 0 1).mul f).scale j) ((p 3 1).mul e).tr
      (((p 1 0).add ((h 1 1).mul f)).scale j)
  have b := Fits.spinB f Match.zero
  have g := ((p.neg.sub (l.mul h)).sub (h.mul b)).sub (r.mul Fits.markW)
  have u := h.mark_second g l b r hd ht
  have k : At s (markAngle P q) (markAngle D v) :=
    ((u 3 2).add (e.mul ((u 2 0).sub ((h 2 3).mul (u 3 0))))).trace.neg.div
      (h.spin_at e hd ht).2 n
  have t := g.add ((h.spin_dir e).scale k)
  have a := l.add ((h.spin_left e).scale k)
  have w := Fits.spinB f (Match.k.scale k)
  have m := h.mark_third t a w (h.mark_second t a w r hd ht) hd ht
  exact (m 3 0 0 1).sub (m 3 0 1 0)

variable {d : Idx 4 → ℂ}

theorem mark_units (a : AlgebraicIndependent ℚ d) :
    (fx d 0).det ≠ 0 ∧ (px d 0 1 1).det ≠ 0 ∧ (px d 0 1 1).trace ≠ 0 ∧
    spinSlope (px d 0) (qx d 0) ≠ 0 ∧ markGap (px d 0) (qx d 0) ≠ 0 := by
  obtain ⟨s,k⟩ := choose_place a sample
  obtain ⟨i,w⟩ : ∃ i, Evaluates s d i := by
    rcases imaginary s with e|e
    · exact ⟨4,k,e,.inl rfl⟩
    exact ⟨13,k,e,.inr rfl⟩
  obtain ⟨l,j,n⟩ := check_mark i w.sign
  obtain ⟨f,c,e,_⟩ := eval_grid w l (At.zero s)
  obtain ⟨_,b,g,h⟩ := l
  exact ⟨f.det.ne b,(c 1 1).det.ne g,(c 1 1).trace.ne h, (c.spin_at e g h).2.ne j,
    (c.gap e g h j).ne n⟩

#print axioms mark_units

end SP03.Series.JetSpot
end
