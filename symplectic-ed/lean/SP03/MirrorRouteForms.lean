module
public import SP03.JointBridgeForms

/-! Linear and quadratic forms in the mirror-fixed part of the diagonal cone. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut.Verify.Mirror

open Matrix PrimeLift PrimeFiber Compress
variable {K : Type} [CommRing K] [CharP K p] {Y : Mat 4 K}

/-- The mirror-fixed sector in block coordinates. -/
def Sector {R : Type} [Zero R] (X : Mat 4 R) :=
  ∀ i j, i.isLeft ≠ j.isLeft → X i j = 0

abbrev positions := Symmetric.positions

def linearRow (k : ℕ) : Row :=
  if k<128 then lin (decide (64 ≤ k)) (entry (k/8%8)) (entry (k%8))
  else if k<136 then [(index (entry (k%8)) (entry (k%8)),1)]
  else
    let i := entry ((k-136)/8)
    let j := entry ((k-136)%8)
    if i.isLeft = j.isLeft then [] else [(index i j,1)]

theorem linear_zero (h : Cone positions (liftZ witness K) Y) (y : Sector Y) (k : ℕ) :
    val (read Y) (linearRow k)=0 := by
  rw [lift_diag] at h
  rw [linearRow]
  split
  · apply lin_zero
    cases decide (64 ≤ k) with
    | false => exact h.right
    | true => simpa only [flipM,ite_true,diagonal_transpose] using h.left
  split
  · let i := entry (k%8)
    have e : read Y (index i i)=0 := (pixel Y false i i).trans (h.marked _ _ rfl)
    simp only [val,Nat.cast_one,one_mul,add_zero]
    exact e
  let i := entry ((k-136)/8)
  let j := entry ((k-136)%8)
  have a (i j : I) : read Y (index i j) = Y i j := pixel Y false i j
  change val (read Y) (if i.isLeft = j.isLeft then [] else [(index i j,1)]) = 0
  split
  · exact rfl
  · next d =>
    simp only [val,Nat.cast_one,one_mul,add_zero,a]
    exact y i j d

def generators (ids : List ℕ) := ids.map (fun i => encode (linearRow i))
def lineTest (B : ℕ → Row) (f : ℕ → ℕ) (ids : List ℕ) (u : ℕ → ℕ) :=
  (List.range 64).all fun k => test 64 (plus (encode (diff B f k)) (combine (generators ids) (u k)))

theorem reconstructed (B : ℕ → Row) (f : ℕ → ℕ) (ids : List ℕ) (u : ℕ → ℕ)
    (e : lineTest B f ids u=true) (h : Cone positions (liftZ witness K) Y) (y : Sector Y)
    (k : ℕ) (hk : k<64) : val (fun i => read Y (f i)) (B k)=read Y k := by
  have g : ∀ w ∈ generators ids, Good (read Y) w := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact good_row _ _ (linear_zero h y _)
  have t := checked g (diff B f k) 64 (u k) (List.all_eq_true.mp e k (List.mem_range.mpr hk))
  rw [diff,val,val_map,neg_p,neg_one_mul,neg_add_eq_zero] at t
  exact t.symm

end SP03.Series.Gauge.Plane.Pole.Cut.Verify.Mirror
