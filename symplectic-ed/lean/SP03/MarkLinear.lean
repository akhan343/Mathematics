module
public import SP03.MarkSum

/-! Linear rows for the ten-coordinate boundary test, with ordinary transpose. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut.Verify


open Matrix PrimeLift PrimeFiber Compress
abbrev I := Idx 4
def id8 : I → ℕ := Sum.elim Fin.val fun i => 4+i.val
def index (i j : I) := 8*id8 i+id8 j
def entry (k : ℕ) : I := if k<4 then Sum.inl (Fin.ofNat 4 k) else Sum.inr (Fin.ofNat 4 k)
def pos (t : Bool) (i j : I) := if t then index j i else index i j
def diag : I → ℕ := Sum.elim ![1,5,12,70] ![23,68,83,37]
def coeff (i : I) (a : ℕ) := if i.isLeft then a else (1008*a)%p

variable {K : Type} [CommRing K] [CharP K p] {Y : Mat 4 K}
def read (Y : Mat 4 K) (k : ℕ) := Y (entry (k / 8)) (entry (k % 8))
def flipM (Y : Mat 4 K) (t : Bool) : Mat 4 K := if t then Yᵀ else Y
def sgn (i : I) : K := if i.isLeft then 1 else -1

theorem pixels (i j : I) : entry (index i j/8)=i ∧ entry (index i j%8)=j := by
  revert i j
  decide +kernel

omit [CommRing K] [CharP K p] in
theorem pixel (Y : Mat 4 K) (t : Bool) (i j : I) :
    read Y (pos t i j) = flipM Y t i j := by
  cases t <;> simp [read,pos,flipM,(pixels i j).1,(pixels i j).2,(pixels j i).1,(pixels j i).2]

theorem reduce (a : ℕ) : ((a%p:ℕ):K)=(a:K) := by
  have h := congrArg (fun n : ℕ => (n:K)) (Nat.mod_add_div a p)
  simpa only [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero K p,zero_mul,add_zero] using h

theorem val_coeff (i : I) (a : ℕ) : (coeff i a : K) = sgn i * (a:K) := by
  unfold coeff sgn
  split
  · simp
  · rw [reduce,Nat.cast_mul,neg_p]

omit [CharP K p] in
theorem Jright (A : Mat 4 K) (i j : I) :
    (A * J₀ 4 K) i j = -sgn j * A i j.swap := by
  cases j <;> simp [J₀,J,sgn,Matrix.mul_apply,Matrix.one_apply]

def half (t : Bool) (i j : I) : Row :=
  [(pos t j.swap i, coeff j (diag j.swap)), (pos t i j.swap, coeff j ((1008*diag i)%p))]
def lin (t : Bool) (i j : I) := half t i j ++ half t j i

theorem half_row (Y : Mat 4 K) (t : Bool) (i j : I) :
    val (read Y) (half t i j)=
    ((diagonal (fun i => (diag i:K)) * flipM Y t - (flipM Y t)ᵀ * diagonal (fun i => (diag i:K))) *
      J₀ 4 K) i j := by
  rw [Jright]
  simp only [val,half,pixel,val_coeff,reduce (K:=K),Nat.cast_mul,neg_p,
    Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.transpose_apply]
  ring

theorem lin_zero (Y : Mat 4 K) (t : Bool) (i j : I)
    (h : linear (diagonal (fun i => (diag i:K))) (flipM Y t)=0) :
    val (read Y) (lin t i j)=0 := by
  rw [lin,val_append,half_row,half_row]
  let U := diagonal (fun i => (diag i:K))
  let A := U * flipM Y t - (flipM Y t)ᵀ * U
  have g : A * J₀ 4 K - J₀ 4 K * Aᵀ=0 := by simpa only [linear,diagonal_transpose] using h
  have e : (J₀ 4 K)ᵀ= -J₀ 4 K := by simp [J₀]
  rw [sub_eq_add_neg] at g
  have y := congrArg (fun C => C i j) g
  change (A*J₀ 4 K) i j + (A*J₀ 4 K)ᵀ i j = 0
  rw [transpose_mul,e,neg_mul]
  simpa [add_comm] using y

end SP03.Series.Gauge.Plane.Pole.Cut.Verify
