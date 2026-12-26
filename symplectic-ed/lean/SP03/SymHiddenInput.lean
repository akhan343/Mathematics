module
public import SP03.SymHiddenData

/-! The residue chart and the degree-two coefficients used by the
cubic determinants. All indices below start at zero. -/
@[expose] public section
namespace SP03.SymHidden
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option Elab.async false

def input (i j : ℕ) : ℕ :=
  if i=j then row #[1,5,12,70,23,68,83,37] i
  else if (i=0 ∧ j=3) ∨ (i=3 ∧ j=0) then 7
  else if (i=1 ∧ j=3) ∨ (i=3 ∧ j=1) then 11
  else 0

def neg (x : ℕ) := 1009 - x%1009
def keep (i j v : ℕ) := if i=j then v else 0

/-- Entry (k,l) of the left orbit vector. Each row of the skew
generator is an explicit signed pair of standard basis rows. -/
def left (i j k l : ℕ) :=
  keep k i (input j l + input (j+4) l) +
  keep k j (input (i+4) l + neg (input i l)) +
  keep k (i+4) (input (j+4) l + neg (input j l)) +
  keep k (j+4) (neg (input (i+4) l + input i l))

/-- Odd orbit rows use the negative transpose of the even row.
The last 32 rows select eight diagonals and 24 sums or differences. -/
def chartEntry (r k l : ℕ) : ℕ :=
  if r<32 then
    let i := r/8
    let j := r/2%4
    (if r%2=0 then left i j k l else neg (left i j l k)) % 1009
  else if r<40 then keep k (r-32) (keep l (r-32) 1)
  else
    let h := (r-40)/4
    let i := row #[0,0,0,1,1,2] h
    let j := row #[1,2,3,2,3,3] h + 4*(r/2%2)
    keep k i (keep l j 1) + keep k j (keep l i (if r%2=0 then 1 else 1008))

theorem chart_entries : all 64 (fun r => all 64 fun s =>
    chartEntry r (s/8) (s%8) == read (row Data.chart r) s) = true := by decide +kernel

/-- Omit the eight diagonals and the three symmetric sums on pairs
01, 03 and 13, leaving three consecutive groups of seven selectors. -/
def movingColumn (a : ℕ) := 41+a+a/7

theorem frame_entries : all 21 (fun a => all 64 fun s =>
    read (row Data.frame a) s == digit (row Data.chartInv s) (movingColumn a)) = true :=
  by decide +kernel

def bar (i : ℕ) := (i+4)%8
def sign (k z : ℕ) : ℕ := if k < 4 then z else neg z
def get (x i j : ℕ) := read x (8*i+j)

def total : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => total n f + f n

/-- Entry (i,j) in Xᵀ J Y - Xᵀ Y J - (Xᵀ Y J)ᵀ, with signed
products interpreted modulo 1009. -/
def bilinear (x y i j : ℕ) :=
  total 8 fun k =>
    get x k i * (sign k (get y (bar k) j) + sign j (get y k (bar j))) +
    get x k j * sign i (get y k (bar i))

def polar (a b i j : ℕ) :=
  let x := row Data.frame a
  let y := row Data.frame b
  (bilinear x y i j + if a=b then 0 else bilinear y x i j) % 1009

def inputs (r : ℕ) := all 21 fun a => all 21 fun b =>
  if a ≤ b then polar a b (r/8) (r%8) == coeff Data.quadrics r a b else true

private theorem input0 : between 0 8 inputs := segment (by decide +kernel)
private theorem input8 : between 8 16 inputs := segment (by decide +kernel)
private theorem input16 : between 16 24 inputs := segment (by decide +kernel)
private theorem input24 : between 24 32 inputs := segment (by decide +kernel)
private theorem input32 : between 32 40 inputs := segment (by decide +kernel)
private theorem input40 : between 40 48 inputs := segment (by decide +kernel)
private theorem input48 : between 48 56 inputs := segment (by decide +kernel)
private theorem input56 : between 56 64 inputs := segment (by decide +kernel)

theorem all_inputs : between 0 64 inputs :=
  join input0 (join input8 (join input16 (join input24 (join input32
    (join input40 (join input48 input56))))))

theorem coeff_ok {r a b : ℕ} (hr : r < 64) (hab : a ≤ b) (hb : b < 21) :
    coeff Data.quadrics r a b = polar a b (r/8) (r%8) := by
  have t := each (each (all_inputs r (Nat.zero_le _) hr) a (by omega)) b hb
  rw [ite_eq_left hab,beq_iff_eq] at t
  exact t.symm

theorem chart_ok (i j : Fin 64) :
    mat 64 Data.chart i j = (chartEntry i.val (j.val/8) (j.val%8) : F) :=
  congrArg (fun t : ℕ => (t : F))
    (beq_iff_eq.mp (each (each chart_entries i.val i.isLt) j.val j.isLt)).symm

theorem frame_ok {a s : ℕ} (ha : a < 21) (hs : s < 64) :
    read (row Data.frame a) s = digit (row Data.chartInv s) (movingColumn a) :=
  beq_iff_eq.mp (each (each frame_entries a ha) s hs)

theorem chart_inverse : mat 64 Data.chart * padded 64 Data.chartInv = 1 :=
  inverse_ok (by decide +kernel)

#print axioms chart_ok
#print axioms frame_ok
#print axioms coeff_ok
end SP03.SymHidden
