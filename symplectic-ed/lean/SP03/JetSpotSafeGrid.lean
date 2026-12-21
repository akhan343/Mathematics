module
public import SP03.JetSpotSafeMatrix
public import SP03.JetSpotAxis

/-! Propagation of unit denominators through the adapted block and its velocity. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

variable {s : Place} {t : K}

theorem SafeGrid.angle {P : ℂ → M ℂ} {q : ℂ → B ℂ}
    (h : SafeGrid s t P) (e : SafeM s t q)
    (d : ∀ x, Disc s t x → UnitAt s ((P x 1 1).det * (P x 1 1).trace)) :
    Safe s t (fun x => axis (P x) (q x)) := by
  have t := (h 1 1).left (h 2 1) d
  have z := (h 1 1).right (h 1 2) d
  have a := (h 2 1).add (t.mul (h 1 1))
  have n := ((h 1 1).sub (z.mul a)).tr
  have o := (((h 2 2).add n).add (t.mul (h 1 2))).half
  have p := (((h 2 3).add (SafeM.const 1)).sub (t.mul z)).add (t.mul ((h 1 3).sub z))
  have r := ((h 1 3).sub z).sub (z.mul p)
  have u := ((SafeM.const JetFrame.k).mul (h 0 1)).neg
  have w := ((SafeM.const JetFrame.k).mul (h 0 2)).neg
  have d := (((t.mul z).sub (SafeM.const 1)).mul u.tr).add (t.mul w.tr)
  have l := (SafeM.const JetFrame.k).mul (r.tr.sub (o.tr.mul (((h 1 2).add (z.mul n)).sub (z.mul n))))
  exact (l.add (e.mul d)).trace


theorem safe_reduced {A B : Four} {U V : ℂ → Tall} {S : ℂ → JetFrame.B ℂ} (i : ℂ)
    (x : SafeM s t U) (y : SafeM s t V) (f : SafeM s t S) :
    SafeGrid s t (fun z => reduced i A B (U z) (V z) (S z)) := by
  have p : SafeM s t (fun _ => A) := SafeM.const _
  have r : SafeM s t (fun _ => B) := SafeM.const _
  have g := (x.tr.mul p).mul x
  have t := (x.tr.mul r).mul x
  have h := (x.tr.mul p).mul y
  have j' := (x.tr.mul r).mul y
  have l := (y.tr.mul p).mul y
  have z := (y.tr.mul r).mul y
  intro b c
  fin_cases b <;> fin_cases c
  · exact SafeM.const 0
  · exact (j'.tr.sub ((h.tr.mul f).mul t)).scale (Safe.const _)
  · exact (l.sub ((h.tr.mul f).mul h)).neg
  · exact (z.sub ((h.tr.mul f).mul j')).scale (Safe.const _)
  · exact ((SafeM.const 1).add (SafeM.const 1)).neg
  · exact (f.mul t).scale (Safe.const _)
  · exact (f.mul h).scale (Safe.const _)
  · exact (f.mul j').scale (Safe.const _)
  · exact SafeM.const 0
  · exact g.scale (Safe.const _)
  · exact SafeM.const 0
  · exact h.scale (Safe.const _)
  · exact SafeM.const 0
  · exact SafeM.const 0
  · exact SafeM.const 0
  exact (SafeM.const 1)


#print axioms SafeGrid.angle
#print axioms safe_reduced

end SP03.Series.JetSpot
end
