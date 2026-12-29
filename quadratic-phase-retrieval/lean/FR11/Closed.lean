module
public import FR11.Maurer

/-!
The closedness calculation for the trace three-form. All cancellations
are algebraic consequences of the product rule and cyclicity of trace.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped ContDiff Matrix.Norms.Operator

namespace FR11.Cart

def br (X Y : Mat) : Mat := X * Y - Y * X
def T (X Y Z : Mat) := trace (X * br Y Z)

theorem T_cyc (X Y Z : Mat) : T X Y Z = T Y Z X := by
  unfold T br
  simp only [mul_sub, trace_sub]
  rw [trace_mul_comm X (Y*Z), trace_mul_cycle' X Z Y, mul_assoc]

theorem T_anti (X Y Z : Mat) : T X Y Z = -T X Z Y := by
  simp only [T, br, mul_sub, trace_sub]
  ring

theorem T_sub (X Y Z W : Mat) : T X Z W - T Y Z W = T (X-Y) Z W := by
  simp only [T, sub_mul, trace_sub]

private theorem br_trace (X Y Z : Mat) : trace (br X Y * Z) = trace (Y * br Z X) := by
  unfold br
  simp only [mul_sub, sub_mul, trace_sub, mul_assoc]
  rw [trace_mul_comm X (Y * Z), mul_assoc]

theorem T_jacobi (X Y Z W : Mat) :
    T (br Y X) Z W + T (br Z X) W Y + T (br W X) Y Z = 0 := by
  unfold T
  rw [br_trace, br_trace, br_trace, ← trace_add, ← trace_add, ← mul_add, ← mul_add]
  have h : br (br Z W) Y + br (br W Y) Z + br (br Y Z) W = 0 := by
    unfold br
    noncomm_ring
  rw [h, mul_zero, trace_zero]

theorem T_pair (X Y Z W : Mat) : T (br X Y) Z W = T (br Z W) X Y :=
  trace_mul_comm _ _

variable {a b c : P → Mat}

theorem smT (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun p => T (a p) (b p) (c p)) :=
  smooth_tr (ha.mul ((hb.mul hc).sub (hc.mul hb)))

theorem pd_T (i : Fin 4) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (p : P) :
    pd i (fun q => T (a q) (b q) (c q)) p =
    T (pd i a p) (b p) (c p) + T (pd i b p) (c p) (a p) + T (pd i c p) (a p) (b p) := by
  have hd := (hb.mul hc).sub (hc.mul hb)
  rw [← T_cyc (a p) (pd i b p) (c p), T_cyc (pd i c p) (a p) (b p)]
  unfold T br
  rw [pd_trace i (ha.mul hd), pd_mul i ha hd]
  erw [pd_sub i (hb.mul hc) (hc.mul hb),
    pd_mul i hb hc, pd_mul i hc hb]
  simp only [mul_add, mul_sub, trace_add, trace_sub]
  ring

namespace Frame
variable (g : Frame)

def C (i j k : Fin 4) (p : P) := T (g.A i p) (g.A j p) (g.A k p)

theorem smC (i j k : Fin 4) : ContDiff ℝ ∞ (g.C i j k) :=
  smT (g.smA i) (g.smA j) (g.smA k)

theorem pdC (i j k l : Fin 4) (p : P) :
    pd i (g.C j k l) p =
    T (pd i (g.A j) p) (g.A k p) (g.A l p) +
    T (pd i (g.A k) p) (g.A l p) (g.A j p) +
    T (pd i (g.A l) p) (g.A j p) (g.A k p) :=
  pd_T i (g.smA j) (g.smA k) (g.smA l) p

set_option maxHeartbeats 1000000 in
theorem closed (i j k l : Fin 4) :
    pd i (g.C j k l) - pd j (g.C i k l) + pd k (g.C i j l) - pd l (g.C i j k) = 0 := by
  funext p
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, pdC]
  have pair (a b c d : Fin 4) :
      T (pd a (g.A b) p) (g.A c p) (g.A d p) -
      T (pd b (g.A a) p) (g.A c p) (g.A d p) =
      T (br (g.A b p) (g.A a p)) (g.A c p) (g.A d p) := by
    rw [T_sub, g.mc]
    rfl
  have h1 := pair i j k l
  have h2 := pair i k l j
  have h3 := pair i l j k
  have h4 := pair k j l i
  have h5 := pair l j i k
  have h6 := pair k l i j
  have flip (a b c d : Mat) : T (br a b) c d = T (br b a) d c := by
    unfold T br
    rw [← neg_sub (b*a) (a*b), ← neg_sub (d*c) (c*d), neg_mul_neg]
  rw [T_pair] at h4 h5 h6
  rw [flip] at h5 h6
  rw [T_anti (pd k (g.A i) p) (g.A j p) (g.A l p),
    T_anti (pd l (g.A j) p) (g.A k p) (g.A i p)]
  linarith only [h1, h2, h3, h4, h5, h6, T_jacobi (g.A i p) (g.A j p) (g.A k p) (g.A l p)]

end Frame
end FR11.Cart

