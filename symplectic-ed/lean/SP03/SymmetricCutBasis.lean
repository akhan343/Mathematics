module
public import SP03.MarkBatch

/-! The two marked tangent vectors now vary an entry together with its transpose. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open Matrix

abbrev vertex : I := .inl 3
abbrev first : I := .inl 0
abbrev second : I := .inl 1
def diagonalSet : Set (Entry 4) := {ij | ij.1 = ij.2}
variable {K : Type} [CommRing K] {Y : Mat 4 K}

def marks (Y : Mat 4 K) :=
  Y vertex first + Y first vertex = 0 ∧ Y vertex second + Y second vertex = 0

def lgen (k : ℕ) : Row :=
  if k < 136 then Verify.lgen k
  else if k = 136 then [(24,1),(3,1)] else [(25,1),(11,1)]

variable [CharP K p]
theorem lgen_zero (h : Cone diagonalSet (liftZ witness K) Y) (m : marks Y) (k : ℕ) :
    val (read Y) (lgen k) = 0 := by
  rw [lgen]
  split
  · rw [lift_diag] at h
    rw [Verify.lgen]
    split
    · apply lin_zero
      cases decide (64 ≤ k) with
      | false => exact h.right
      | true => simpa only [flipM,ite_true,diagonal_transpose] using h.left
    simp only [val,Nat.cast_one,one_mul,add_zero]
    exact (pixel Y false (entry (k%8)) (entry (k%8))).trans (h.marked _ _ rfl)
  split
  · simp only [val,Nat.cast_one,one_mul,add_zero]
    exact m.1
  · simp only [val,Nat.cast_one,one_mul,add_zero]
    exact m.2

def lines (ids : List ℕ) := ids.map (fun i => encode (lgen i))
def basisTest (B : ℕ → Row) (f : ℕ → ℕ) (ids : List ℕ) (u : ℕ → ℕ) :=
  (List.range 64).all fun k => test 64 (plus (encode (diff B f k)) (combine (lines ids) (u k)))

theorem reconstruct (B : ℕ → Row) (f : ℕ → ℕ) (ids : List ℕ) (u : ℕ → ℕ)
    (e : basisTest B f ids u=true) (h : Cone diagonalSet (liftZ witness K) Y) (m : marks Y)
    (k : ℕ) (hk : k<64) : val (fun i => read Y (f i)) (B k)=read Y k := by
  have g : ∀ w ∈ lines ids, Good (read Y) w := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact good_row _ _ (lgen_zero h m _)
  have t := checked g (diff B f k) 64 (u k) (List.all_eq_true.mp e k (List.mem_range.mpr hk))
  rw [diff,val,val_map,neg_p,neg_one_mul,neg_add_eq_zero] at t
  exact t.symm

end SP03.Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
