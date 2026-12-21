module
public import SP03.MarkBatch

/-! Linear and quadratic forms in the symmetric part of the diagonal cone. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut.Verify.Symmetric

open Matrix PrimeLift PrimeFiber Compress
variable {K : Type} [CommRing K] [CharP K p] {Y : Mat 4 K}

/-- No off-diagonal marks. -/
def positions : Set (Entry 4) := {e | e.1=e.2}

def linearRow (k : ℕ) : Row :=
  if k<128 then lin (decide (64 ≤ k)) (entry (k/8%8)) (entry (k%8))
  else if k<136 then [(index (entry (k%8)) (entry (k%8)),1)]
  else
    let i := entry ((k-136)/8)
    let j := entry ((k-136)%8)
    [(index i j,1),(index j i,1008)]

theorem linear_zero (h : Cone positions (liftZ witness K) Y) (y : Yᵀ = Y) (k : ℕ) :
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
  simp only [val,Nat.cast_one,one_mul,add_zero,neg_p,neg_one_mul,a]
  exact sub_eq_zero.mp (show (Y i j + -Y j i) - 0 = 0 by
    rw [sub_zero,← sub_eq_add_neg,sub_eq_zero]; exact (congrArg (fun Z => Z i j) y).symm)

def generators (ids : List ℕ) := ids.map (fun i => encode (linearRow i))
def lineTest (B : ℕ → Row) (f : ℕ → ℕ) (ids : List ℕ) (u : ℕ → ℕ) :=
  (List.range 64).all fun k => test 64 (plus (encode (diff B f k)) (combine (generators ids) (u k)))

theorem reconstructed (B : ℕ → Row) (f : ℕ → ℕ) (ids : List ℕ) (u : ℕ → ℕ)
    (e : lineTest B f ids u=true) (h : Cone positions (liftZ witness K) Y) (y : Yᵀ=Y)
    (k : ℕ) (hk : k<64) : val (fun i => read Y (f i)) (B k)=read Y k := by
  have g : ∀ w ∈ generators ids, Good (read Y) w := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact good_row _ _ (linear_zero h y _)
  have t := checked g (diff B f k) 64 (u k) (List.all_eq_true.mp e k (List.mem_range.mpr hk))
  rw [diff,val,val_map,neg_p,neg_one_mul,neg_add_eq_zero] at t
  exact t.symm

variable {v : ℕ → K}
theorem equations (h : Cone positions (liftZ witness K) Y)
    (B : ℕ → Row) (b : ∀ k, k<64 → val v (B k)=read Y k) (id : ℕ) :
    value v (qgen B id)=0 := by
  have e (t : Bool) (i j : I) : val v (B (pos t i j))=flipM Y t i j :=
    (b _ (small t i j)).trans (pixel _ t i j)
  have f (t : Bool) : quadratic (flipM Y t)=0 := by
    cases t
    · exact h.square
    · exact h.dual
  let i := entry (id/8%8)
  let j := entry (id%8)
  let t := decide (64 ≤ id)
  let A := flipM Y t
  have u := congrArg (fun M => M i j) (f t)
  change (Aᵀ * J₀ 4 K * A - (Aᵀ * A * J₀ 4 K + (Aᵀ * A * J₀ 4 K)ᵀ)) i j=0 at u
  rw [Matrix.mul_assoc,Matrix.sub_apply,Matrix.add_apply,Matrix.transpose_apply,Jright,Jright,
      Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply] at u
  rw [qgen,expand,← u]
  simp only [factors,append,product,e,val_coeff,Nat.cast_one,mul_one,Matrix.transpose_apply,
    Jleft,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold A t i j
  ring

end SP03.Series.Gauge.Plane.Pole.Cut.Verify.Symmetric
