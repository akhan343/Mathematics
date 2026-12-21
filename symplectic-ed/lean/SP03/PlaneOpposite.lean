module
public import SP03.PlaneTransfer

/-! Two distinct neighbors exclude opposite eigenvalues for their row pairs. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {Y : ComplexMat m} {d : Idx m → ℂ} {i j k : Fin m}
open Pencil

def leftC {R : Type} [CommRing R] (a b c e : R) :=
  a*(a^2-b^2-c^2-e^2)+2*b*c*e
def rightC {R : Type} [CommRing R] (a b c e : R) :=
  -b*(a^2-b^2+c^2+e^2)+2*a*c*e

def coeffL (d : Idx m → ℂ) (i j : Fin m) :=
  leftC (d (.inl i)) (d (.inr i)) (d (.inl j)) (d (.inr j))
def coeffR (d : Idx m → ℂ) (i j : Fin m) :=
  rightC (d (.inl i)) (d (.inr i)) (d (.inl j)) (d (.inr j))

theorem minor_ne (a : AlgebraicIndependent ℚ d) (u : i≠j) (v : i≠k) (w : j≠k) :
    coeffL d i j * coeffR d i k - coeffL d i k * coeffR d i j ≠ 0 := by
  open MvPolynomial in
    let t (h : Fin m) := X (Sum.inl h : Idx m) (R:=ℚ)
    let s (h : Fin m) := X (Sum.inr h : Idx m) (R:=ℚ)
    let L (h : Fin m) := leftC (t i) (s i) (t h) (s h)
    let R (h : Fin m) := rightC (t i) (s i) (t h) (s h)
    intro e
    have q : L j * R k - L k * R j = 0 :=
      a (by simpa [coeffL,coeffR,L,R,t,s,leftC,rightC] using e)
    let b : Idx m → ℚ := Sum.elim (fun h => if h=j then 0 else 1)
      (fun h => if h=k then 1 else 0)
    have p := congrArg (MvPolynomial.eval b) q
    norm_num [L,R,leftC,rightC,s,t,b,u,v,w,w.symm] at p

def Aligned (Y : ComplexMat m) (i : Fin m) (α : ℂ) :=
  ∀ l, Y (.inr i) l=α*Y (.inl i) l

theorem block_equation (g : Direction d Y) {α : ℂ} (e : α*α= -1)
    (h : Aligned Y i α) (t : Aligned Y j (-α)) :
    coeffL d i j * Y (.inl j) (.inl i) + coeffR d i j * (α * Y (.inl j) (.inr i))=0 := by
  have k := relation g.right (.inl i) (.inl j)
  have l := relation g.right (.inl i) (.inr j)
  have p := relation g.left (.inl i) (.inl j)
  unfold Aligned at h t
  simp only [sign,Sum.elim_inl,Sum.elim_inr,Sum.swap_inl,Sum.swap_inr,transpose_apply,
    one_mul,neg_mul,h,t] at k l p
  let a := d (.inl i)
  let b := d (.inr i)
  let c := d (.inl j)
  let z := d (.inr j)
  have q : b*Y (.inl i) (.inl j) + a*(α*Y (.inl i) (.inr j)) -
      z*Y (.inl j) (.inl i)+c*(α*Y (.inl j) (.inr i))=0 := by
    dsimp [a,b,c,z]
    linear_combination -α*l + (d (.inr i)*Y (.inl i) (.inl j)-d (.inr j)*Y (.inl j) (.inl i))*e
  unfold coeffL coeffR leftC rightC
  dsimp [a,b,c,z] at q
  linear_combination (d (.inl i)^2-d (.inr i)^2)*p +
    (d (.inl i)*d (.inl j)-d (.inr i)*d (.inr j))*k +
    (d (.inl i)*d (.inr j)-d (.inr i)*d (.inl j))*q

end Pole

end SP03.Series.Gauge.Plane
end

