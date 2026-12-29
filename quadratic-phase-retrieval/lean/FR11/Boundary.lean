module
public import FR11.Closed
public import FR11.BaseArea

/-!
# A four-dimensional integration obstruction

The cube has coordinates s, r, t, u. At s = 1 the phase direction
collapses. At the two r-faces the angular derivatives are dependent.
Consequently the trace three-form must have zero integral at s = 0.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped ContDiff Matrix.Norms.Operator
namespace FR11.Cart

theorem period_ev (i : Fin 4) {f : P → ℝ} (hf : ∀ p, f (p + e i) = f p) :
    ev i 1 f = ev i 0 f := by
  funext p
  have he : Function.update p i 1 = Function.update p i 0 + e i := by
    funext j
    by_cases h : j = i
    · simp [e,h]
    · simp [e, h, Pi.single_eq_of_ne]
  rw [ev, ev, he, hf]

def vol (f : P → ℝ) := avg 1 (avg 3 (avg 2 (avg 0 f)))

theorem vol_sub {f g : P → ℝ} (hf : Continuous f) (hg : Continuous g) :
    vol (f-g) = vol f - vol g := by
  unfold vol
  have f0 := avg_cont 0 hf
  have g0 := avg_cont 0 hg
  have f2 := avg_cont 2 f0
  have g2 := avg_cont 2 g0
  rw [avg_sub 0 hf hg, avg_sub 2 f0 g0, avg_sub 3 f2 g2,
    avg_sub 1 (avg_cont 3 f2) (avg_cont 3 g2)]

theorem vol_add {f g : P → ℝ} (hf : Continuous f) (hg : Continuous g) :
    vol (f+g) = vol f + vol g := by
  unfold vol
  have f0 := avg_cont 0 hf
  have g0 := avg_cont 0 hg
  have f2 := avg_cont 2 f0
  have g2 := avg_cont 2 g0
  rw [avg_add 0 hf hg, avg_add 2 f0 g0, avg_add 3 f2 g2,
    avg_add 1 (avg_cont 3 f2) (avg_cont 3 g2)]

@[simp] theorem avg0 (i : Fin 4) : avg i 0 = 0 :=
  avg_const i (fun _ _ => rfl)

theorem vol_zero (i : Fin 4) {f : P → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ev i 1 f = ev i 0 f) : vol (pd i f) = 0 := by
  have hd := (smooth_pd i hf).continuous
  have hz : avg i (pd i f) = 0 := by rw [avg_pd i hf, he, sub_self]
  unfold vol
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · rw [hz, avg0, avg0, avg0]
  · rw [avg_comm 1 3 (avg_cont 2 (avg_cont 0 hd)), avg_comm 1 2 (avg_cont 0 hd),
      avg_comm 1 0 hd, hz, avg0, avg0, avg0]
  · rw [avg_comm 2 0 hd, hz, avg0, avg0, avg0]
  · rw [avg_comm 3 2 (avg_cont 0 hd), avg_comm 3 0 hd, hz, avg0, avg0, avg0]

namespace Frame

variable (g : Frame)

theorem perC (i j k l : Fin 4) (h : i = 2 ∨ i = 3) :
    ev i 1 (g.C j k l) = ev i 0 (g.C j k l) := by
  apply period_ev
  intro p
  simp only [C, g.perA _ i h]

theorem end_face : ev 0 1 (g.C 1 2 3) = 0 := by
  funext p
  let q := Function.update p 0 1
  have h : g.A 2 q = 0 := by
    rw [A]
    have h2 : pd 2 g.U q = 0 := g.top q (by simp [q])
    rw [h2, mul_zero]
  change T _ (g.A 2 q) _ = 0
  simp only [T, br, h, zero_mul, mul_zero, sub_zero, trace_zero]

theorem side_faces : ev 1 1 (g.C 0 2 3) = ev 1 0 (g.C 0 2 3) := by
  funext p
  let q := Function.update p 1 1
  let r := Function.update p 1 0
  have h : g.A 3 q = g.A 2 q := by
    have h2 : pd 3 g.U q = pd 2 g.U q := g.right q (by simp [q])
    rw [A, A, h2]
  have h' : g.A 3 r = 0 := by
    have h2 : pd 3 g.U r = 0 := g.left r (by simp [r])
    rw [A, h2, mul_zero]
  change T (g.A 0 q) (g.A 2 q) (g.A 3 q) = T (g.A 0 r) (g.A 2 r) (g.A 3 r)
  simp [T, br, h, h']

theorem boundary_zero :
    avg 1 (avg 3 (avg 2 (ev 0 0 (g.C 1 2 3)))) = 0 := by
  have hc := congrArg vol (g.closed 0 1 2 3)
  have h0 := (smooth_pd 0 (g.smC 1 2 3)).continuous
  have h1 := (smooth_pd 1 (g.smC 0 2 3)).continuous
  have h2 := (smooth_pd 2 (g.smC 0 1 3)).continuous
  have h3 := (smooth_pd 3 (g.smC 0 1 2)).continuous
  rw [vol_sub ((h0.sub h1).add h2) h3, vol_add (h0.sub h1) h2, vol_sub h0 h1,
    vol_zero 1 (g.smC 0 2 3) g.side_faces,
    vol_zero 2 (g.smC 0 1 3) (g.perC _ _ _ _ (.inl rfl)),
    vol_zero 3 (g.smC 0 1 2) (g.perC _ _ _ _ (.inr rfl)),
    sub_zero, add_zero, sub_zero] at hc
  have hc' : Continuous (ev 0 0 (g.C 1 2 3)) := ev_cont 0 0 (g.smC 1 2 3).continuous
  have hz : Continuous (0 : P → ℝ) := continuous_const
  unfold vol at hc
  rw [avg_pd 0 (g.smC 1 2 3), g.end_face, avg_sub 2 hz hc', avg0,
    avg_sub 3 hz (avg_cont 2 hc'), avg0, avg_sub 1 hz (avg_cont 3 (avg_cont 2 hc')),
    avg0, avg0, avg0, avg0, avg0, zero_sub, neg_eq_zero] at hc
  exact hc

end Frame
end FR11.Cart

