module
public import SP03.MarkLinear

/-! Validation of a linear parametrization, including reconstruction of every entry. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut.Verify


open Matrix PrimeLift PrimeFiber
variable {K : Type} [CommRing K] [CharP K p] {Y : Mat 4 K}

def lgen (k : ℕ) : Row :=
  if k < 128 then lin (decide (64 ≤ k)) (entry (k/8%8)) (entry (k%8))
  else if k<136 then [(index (entry (k%8)) (entry (k%8)),1)]
  else if k=136 then [(24,1)] else [(25,1)]

omit [CharP K p] in
theorem lift_diag : liftZ witness K = diagonal (fun i => (diag i:K)) := by
  have e : (Sum.elim ![1,5,12,70] ![23,68,83,37] : I → ℤ) = fun i => (diag i:ℤ) := by
    decide +kernel
  ext i j
  simp [liftZ,witness,e,diagonal_apply]

theorem lgen_zero (h : Cone support (liftZ witness K) Y) (k : ℕ) :
    val (read Y) (lgen k)=0 := by
  rw [lift_diag] at h
  rw [lgen]
  split
  · apply lin_zero
    cases decide (64 ≤ k) with
    | false => exact h.right
    | true => simpa only [flipM,ite_true,diagonal_transpose] using h.left
  split
  · let i := entry (k%8)
    have e : read Y (index i i)=0 := (pixel Y false i i).trans (h.marked _ _ (kept _))
    simp only [val,Nat.cast_one,one_mul,add_zero]
    exact e
  split
  · simp only [val,Nat.cast_one,one_mul,add_zero]
    exact h.marked (.inl 3) (.inl 0) (by decide +kernel)
  · simp only [val,Nat.cast_one,one_mul,add_zero]
    exact h.marked (.inl 3) (.inl 1) (by decide +kernel)

def lines (ids : List ℕ) := ids.map (fun i => encode (lgen i))
def diff (B : ℕ → Row) (f : ℕ → ℕ) (k : ℕ) : Row :=
  (k,1008)::(B k).map (fun t => (f t.1,t.2))
def basisTest (B : ℕ → Row) (f : ℕ → ℕ) (ids : List ℕ) (u : ℕ → ℕ) :=
  (List.range 64).all fun k => test 64 (plus (encode (diff B f k)) (combine (lines ids) (u k)))

theorem reconstruct (B : ℕ → Row) (f : ℕ → ℕ) (ids : List ℕ) (u : ℕ → ℕ)
    (e : basisTest B f ids u=true) (h : Cone support (liftZ witness K) Y)
    (k : ℕ) (hk : k<64) : val (fun i => read Y (f i)) (B k)=read Y k := by
  have g : ∀ w ∈ lines ids, Good (read Y) w := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact good_row _ _ (lgen_zero h _)
  have t := checked g (diff B f k) 64 (u k) (List.all_eq_true.mp e k (List.mem_range.mpr hk))
  rw [diff,val,val_map,neg_p,neg_one_mul,neg_add_eq_zero] at t
  exact t.symm

end SP03.Series.Gauge.Plane.Pole.Cut.Verify
