module
public import SP03.TrioCell

/-! Three independent coordinate pairs and the orientation test. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {o : Fin 3 → Bool}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}


abbrev Triple (R : Type) := Fin 3 → R
def pick (o : Triple Bool) (i : Fin 3) := signIndex i (o i)
def north (d : Idx 3 → ℂ) (o : Triple Bool) (i : Fin 3) := d (pick o i)
def south (d : Idx 3 → ℂ) (o : Triple Bool) (i : Fin 3) := d (pick o i).swap
def Free (a b : Triple ℂ) := AlgebraicIndependent ℚ (Sum.elim a b : Idx 3 → ℂ)

theorem free_orient (h : AlgebraicIndependent ℚ d) (o : Triple Bool) :
    Free (north d o) (south d o) := by
  apply Matching.dense_data h
  intro δ z
  have k (i : Fin 3) := And.intro (z (.inl i)) (z (.inr i))
  rintro (i|i) <;> have u := k i <;> cases q : o i <;>
    simp [north,south,pick,signIndex,q] at u <;> tauto

def eps (e : Triple Bool) (i : Fin 3) : ℂ := if e i then 1 else -1

theorem free_sign {a b : Triple ℂ} (h : Free a b) (e : Triple Bool) :
    Free (fun i => eps e i*a i) (fun i => eps e i*b i) := by
  unfold Free at *
  apply Matching.dense_data h
  intro δ z i
  have w := z i
  rcases i with i|i <;> cases q : e i <;> simpa [eps,q] using w

variable {R : Type} [CommRing R]
def testMatrix (a b : Triple R) : Sq 3 R :=
  of fun i => ![1, a i*b i, a i^2-b i^2]

abbrev Pol := MvPolynomial (Idx 3) ℚ
def varsL : Triple Pol := fun i => MvPolynomial.X (.inl i)
def varsR : Triple Pol := fun i => MvPolynomial.X (.inr i)
def interp (a b : Triple ℂ) := (MvPolynomial.aeval (R:=ℚ) (Sum.elim a b : Idx 3 → ℂ)).toRingHom
@[simp] theorem interp_L (a b : Triple ℂ) (i : Fin 3) : interp a b (varsL i)=a i := by
  simp [interp,varsL]
@[simp] theorem interp_R (a b : Triple ℂ) (i : Fin 3) : interp a b (varsR i)=b i := by
  simp [interp,varsR]

variable {A B : Triple ℂ}

theorem transfer (h : Free A B) (f : Triple ℂ → Triple ℂ → ℂ) (P : Pol)
    (g : ∀ x y, interp x y P=f x y) (x y : Triple ℂ) (z : f x y≠0) : f A B≠0 := by
  intro e
  rw [← g] at e z
  have t : P=0 := h (e.trans (map_zero (interp A B)).symm)
  exact z (by rw [t,map_zero])

theorem test_nonsingular (h : Free A B) : (testMatrix A B).det≠0 := by
  apply transfer h (fun a b => (testMatrix a b).det) (testMatrix varsL varsR).det _
    ![0,1,2] ![1,1,1]
  · norm_num [testMatrix,det_fin_three]
  intro a b
  rw [RingHom.map_det]
  congr 1
  ext i j
  fin_cases j <;> simp [testMatrix]

end Trio

end SP03.Series.Gauge.Plane
end

