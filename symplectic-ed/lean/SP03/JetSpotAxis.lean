module
public import SP03.JetSpotMatrix

/-! The obstruction in the last two missing coordinates of the velocity map. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

def axis {R : Type} [Field R] (P : M R) (q : B R) : R :=
  let E := (canonical P).linear
  (E 3 2 + q * E 2 0).trace

variable {s : Place} {P : M ℂ} {D : M K}

def Fits (s : Place) (P : M ℂ) (D : M K) := ∀ i j, Match s (P i j) (D i j)

theorem Fits.axis_at {q : B ℂ} {v : B K}
    (h : Fits s P D) (e : Match s q v) (hd : (D 1 1).det≠0) (ht : (D 1 1).trace≠0) :
    At s (axis P q) (axis D v) := by
  have t := (h 1 1).left (h 2 1) hd ht
  have z := (h 1 1).right (h 1 2) hd ht
  have a := (h 2 1).add (t.mul (h 1 1))
  have n := ((h 1 1).sub (z.mul a)).tr
  have o := (((h 2 2).add n).add (t.mul (h 1 2))).half
  have p := (((h 2 3).add Match.one).sub (t.mul z)).add (t.mul ((h 1 3).sub z))
  have r := ((h 1 3).sub z).sub (z.mul p)
  have u := (Match.k.mul (h 0 1)).neg
  have w := (Match.k.mul (h 0 2)).neg
  have d := (((t.mul z).sub Match.one).mul u.tr).add (t.mul w.tr)
  have l := Match.k.mul (r.tr.sub (o.tr.mul (((h 1 2).add (z.mul n)).sub (z.mul n))))
  exact (l.add (e.mul d)).trace

theorem fit_reduced {A B : Four} {U V : Tall} {S : JetFrame.B ℂ} {i : ℂ}
    {a b : Matrix (Fin 4) (Fin 4) K} {u v : Matrix (Fin 4) (Fin 2) K}
    {w : JetFrame.B K} {j : K}
    (e : At s i j) (p : Match s A a) (r : Match s B b)
    (x : Match s U u) (y : Match s V v) (f : Match s S w) :
    Fits s (reduced i A B U V S) (reduced j a b u v w) := by
  have g := (x.tr.mul p).mul x
  have t := (x.tr.mul r).mul x
  have h := (x.tr.mul p).mul y
  have j' := (x.tr.mul r).mul y
  have l := (y.tr.mul p).mul y
  have z := (y.tr.mul r).mul y
  intro b c
  fin_cases b <;> fin_cases c
  · exact Match.zero
  · exact (j'.tr.sub ((h.tr.mul f).mul t)).scale e.neg.half
  · exact (l.sub ((h.tr.mul f).mul h)).neg
  · exact (z.sub ((h.tr.mul f).mul j')).scale e.neg.half
  · exact (Match.one.add Match.one).neg
  · exact (f.mul t).scale e
  · exact (f.mul h).scale (At.two s)
  · exact (f.mul j').scale e
  · exact Match.zero
  · exact g.scale (At.one s).neg.half
  · exact Match.zero
  · exact h.scale (At.one s).neg.half
  · exact Match.zero
  · exact Match.zero
  · exact Match.zero
  exact Match.one

#print axioms Fits.axis_at
#print axioms fit_reduced

end SP03.Series.JetSpot
end
