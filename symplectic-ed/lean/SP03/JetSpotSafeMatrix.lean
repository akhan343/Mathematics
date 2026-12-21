module
public import SP03.JetSpotSafe

/-! Safe matrix operations for a two-place rational calculation. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

variable {s : Place} {t : K} {α β γ : Type}

def SafeM (s : Place) (t : K) (A : ℂ → Matrix α β ℂ) :=
  ∀ i j, Safe s t (fun x => A x i j)
def SafeGrid (s : Place) (t : K) (P : ℂ → M ℂ) :=
  ∀ i j, SafeM s t (fun x => P x i j)

namespace SafeM
variable {A B : ℂ → Matrix α β ℂ}
theorem const (A : Matrix α β ℂ) : SafeM s t (fun _ => A) := fun _ _ => Safe.const _

theorem tr (h : SafeM s t A) : SafeM s t (fun x => (A x)ᵀ) := fun i j => h j i

theorem add (h : SafeM s t A) (b : SafeM s t B) :
    SafeM s t (fun x => A x + B x) := fun i j => (h i j).add (b i j)

theorem neg (h : SafeM s t A) :
    SafeM s t (fun x => -A x) := fun i j => (h i j).neg

theorem sub (h : SafeM s t A) (b : SafeM s t B) :
    SafeM s t (fun x => A x - B x) := fun i j => (h i j).sub (b i j)

theorem scale {f : ℂ → ℂ} (h : SafeM s t A) (l : Safe s t f) :
    SafeM s t (fun x => f x • A x) := fun i j => l.mul (h i j)

theorem mul [Fintype β] {C : ℂ → Matrix β γ ℂ} (h : SafeM s t A) (l : SafeM s t C) :
    SafeM s t (fun x => A x * C x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Safe.sum (f:=fun x k => A x i k * C x k j) fun k => (h i k).mul (l k j)

variable {L R : ℂ → JetFrame.B ℂ}
theorem trace (h : SafeM s t L) : Safe s t (fun x => (L x).trace) := by
  simp only [trace_fin_two]
  exact (h 0 0).add (h 1 1)

theorem det (h : SafeM s t L) : Safe s t (fun x => (L x).det) := by
  simp only [det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

theorem inv (h : SafeM s t L) (d : ∀ x, Disc s t x → UnitAt s (L x).det) :
    SafeM s t (fun x => (L x)⁻¹) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,adjugate_fin_two]
  refine scale ?_ (h.det.inv d)
  intro i j
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · exact (h 0 1).neg
  · exact (h 1 0).neg
  exact h 0 0

theorem num (h : SafeM s t L) (k : SafeM s t R) :
    SafeM s t (fun x => Jet.lyapNum (L x) (R x)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Jet.lyapNum] <;>
    repeat first | exact h _ _ | exact k _ _ | apply Safe.mul |
      apply Safe.add | apply Safe.sub

theorem left (h : SafeM s t L) (r : SafeM s t R)
    (d : ∀ x, Disc s t x → UnitAt s ((L x).det * (L x).trace)) :
    SafeM s t (fun x => Jet.lyapLeft (L x) (R x)) :=
  (h.num r).scale ((h.det.mul h.trace).inv d)

theorem right (h : SafeM s t L) (r : SafeM s t R)
    (d : ∀ x, Disc s t x → UnitAt s ((L x).det * (L x).trace)) :
    SafeM s t (fun x => Jet.lyapRight (L x) (R x)) :=
  h.tr.left r.tr (by simpa)

theorem half (h : SafeM s t L) :
    SafeM s t (fun x => halfNeg (L x)) := h.neg.scale (Safe.const _)
end SafeM

#print axioms SafeM.inv

end SP03.Series.JetSpot
end
