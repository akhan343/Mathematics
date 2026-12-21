module
public import SP03.TwoDiagonal

/-! Exact four-variable coefficient check before residue summation.
The input consists of three symmetric polynomial coefficient tables.
The kernel checks the inverses of the denominators, the contractions
and the agreement with the diagonal calculation. -/
@[expose] public section
namespace SP03.Two.Box

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

abbrev Table := List (List ℤ)
abbrev Shift := ℕ × ℕ × ℤ

def get (M : Table) (n k : ℕ) : ℤ := ((M[n]?).getD [])[k]?.getD 0

def atShift (M : Table) (n k a b : ℕ) : ℤ :=
  if a ≤ n ∧ b ≤ k then get M (n-a) (k-b) else 0

/-- Multiplication by a sparse polynomial modulo (a^size, b^size). -/
def mul (size : ℕ) (M : Table) (v : List Shift) : Table :=
  (List.range size).map fun n =>
    (List.range size).map fun k =>
      (v.map fun (a,b,t) => t * atShift M n k a b).sum

def monomial (size : ℕ) (v : List Shift) : Table := mul size [[1]] v

def uv (size : ℕ) (M : Table) :=
  mul size M [(0,0,1),(1,1,-2),(2,2,1)]

def clear (M : Table) : Table :=
  let A := mul 8 (uv 8 M) [(0,0,1),(1,0,-1)]
  let B := mul 8 A [(0,0,1),(0,1,-1)]
  let C := mul 8 B [(0,0,1),(1,0,2),(2,0,1)]
  let D := mul 8 C [(0,0,1),(0,1,2),(0,2,1)]
  let E := mul 8 D [(0,0,1),(1,0,2),(1,1,1)]
  mul 8 E [(0,0,1),(0,1,2),(1,1,1)]

def top (size : ℕ) := monomial size [(1,0,1),(0,1,1),(1,1,2)]

def U₀ : Table :=
  [[0,0,0,1,-3,8,-18,39], [0,0,-1,2,-5,12,-31,78],
   [0,-1,2,-3,4,-1,-12,59], [1,2,-3,4,-7,10,-19,48],
   [-3,-5,4,-7,10,-13,16,-10], [8,12,-1,10,-13,16,-22,28],
   [-18,-31,-12,-19,16,-22,28,-34], [39,78,59,48,-10,28,-34,40]]

def U₁ : Table := [[0,1,0,0],[1,2,2,0],[0,2,4,3],[0,0,3,6]]

theorem denominator_zero :
    clear U₀ = mul 8 (top 8) [(2,0,1),(1,1,-2),(0,2,1)] := by decide +kernel

theorem denominator_one : uv 4 U₁ = top 4 := by decide +kernel

/-- Symmetric basis a^p b^q + a^q b^p for p < q and a^p b^p for p=q. -/
def basis (d : ℕ) : List (ℕ × ℕ) :=
  (List.range (d+1)).flatMap fun p =>
    ((List.range (d+1)).filter (p ≤ ·)).map fun q => (p,q)

def row (d : ℕ) (M : Table) (n k : ℕ) : List ℤ :=
  (basis d).map fun (p,q) =>
    (if p=q then 1 else 2) *
    ((List.range (k+1)).map fun l => atShift M n n (p+l) (q+(k-l))).sum

def dot (v w : List ℤ) := (List.zipWith (· * ·) v w).sum

def contract (M : Table) (v w : List ℤ) := dot v (M.map (dot w))

/-- Use 1/prod(1-xy) = sum_(e,k) (abcd)^e h_k(a,b) h_k(c,d). -/
def extract (d f n m : ℕ) (A B M : Table) : ℤ :=
  ((List.range (min n m + 1)).map fun e =>
    ((List.range (2 * (min n m - e) + 1)).map fun k =>
      contract M (row d A (n-e) k) (row f B (m-e) k)).sum).sum

def P00 : Table :=
  [[1, 3, 4, 0, 0, 16, 25, 4, 0, 38, 5, 0, -8, -1, 1],
   [3, 12, 17, 0, 0, 62, 86, 8, 0, 106, 0, -1, -30, -2, 3],
   [4, 17, 19, 0, 0, 74, 79, 6, 0, 72, -1, -1, -6, 1, 0],
   [0, 0, 0, 0, 0, 0, 2, 6, 0, 16, 28, 2, 36, 2, -4],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [16, 62, 74, 0, 0, 284, 350, 48, 8, 416, 66, 22, 4, 26, 16],
   [25, 86, 79, 2, 0, 350, 380, 98, 14, 498, 260, 63, 286, 90, 25],
   [4, 8, 6, 6, 0, 48, 98, 84, 2, 300, 310, 54, 360, 88, 24],
   [0, 0, 0, 0, 0, 8, 14, 2, 0, 40, 36, 22, 68, 46, 28],
   [38, 106, 72, 16, 0, 416, 498, 300, 40, 1044, 1014, 252, 1224, 374, 126],
   [5, 0, -1, 28, 0, 66, 260, 310, 36, 1014, 1164, 315, 1426, 496, 209],
   [0, -1, -1, 2, 0, 22, 63, 54, 22, 252, 315, 163, 494, 271, 144],
   [-8, -30, -6, 36, 0, 4, 286, 360, 68, 1224, 1426, 494, 1836, 774, 368],
   [-1, -2, 1, 2, 0, 26, 90, 88, 46, 374, 496, 271, 774, 424, 219],
   [1, 3, 0, -4, 0, 16, 25, 24, 28, 126, 209, 144, 368, 219, 113]]

def P01 : Table :=
  [[-2, 0, 0],
   [-6, 0, 0],
   [-6, 0, 0],
   [-2, 0, 0],
   [0, 0, 0],
   [-26, -2, -2],
   [-36, -4, -8],
   [-18, -2, -10],
   [-2, 0, -4],
   [-62, -14, -38],
   [-40, -16, -52],
   [-8, -6, -22],
   [-34, -26, -74],
   [-10, -12, -32],
   [-4, -6, -14]]

def P11 : Table :=
  [[3, 1, 1],
   [1, 0, 1],
   [1, 1, 3]]


theorem test11 : extract 1 1 3 3 U₁ U₁ P11 = 1344 := by decide +kernel

theorem test01 : extract 4 1 7 3 U₀ U₁ P01 = 3232 := by decide +kernel

theorem test00 : extract 4 4 7 7 U₀ U₀ P00 = 8672 := by decide +kernel

/-- Convert x^i in degree d to x^i (1+x)^(d-i). -/
def factor (d i p : ℕ) : ℤ :=
  if i ≤ p then ↑((d-i).choose (p-i)) else 0

def changeOfBasis (d : ℕ) : Table :=
  (basis d).map fun (p,q) =>
    (basis d).map fun (i,j) =>
      factor d i p * factor d j q +
        if i = j then 0 else factor d j p * factor d i q

def transform (d f : ℕ) (K : Table) : Table :=
  (changeOfBasis d).map fun v => (changeOfBasis f).map fun w => contract K v w

def K00 : Table :=
  [[1, -1, 1, -3, 2, 8, -9, 2, 0, 8, 0, 0, 0, 0, 0],
   [-1, 4, -5, 2, 0, -18, 12, 6, -4, -4, -4, 0, 0, 0, 0],
   [1, -5, 1, 9, -6, 8, 9, -16, 4, -12, 4, 0, 0, 0, 0],
   [-3, 2, 9, -12, 4, 6, -16, 8, 0, 8, 0, 0, 0, 0, 0],
   [2, 0, -6, 4, 0, -4, 4, 0, 0, 0, 0, 0, 0, 0, 0],
   [8, -18, 8, 6, -4, 60, -18, -24, 8, 8, 8, 0, 0, 0, 0],
   [-9, 12, 9, -16, 4, -18, -20, 16, 0, 24, 0, 0, 0, 0, 0],
   [2, 6, -16, 8, 0, -24, 16, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, -4, 4, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [8, -4, -12, 8, 0, 8, 24, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, -4, 4, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def K01 : Table :=
  [[-2, 2, -2],
   [2, -2, 2],
   [0, 0, 0],
   [0, 0, 0],
   [0, 0, 0],
   [-10, 8, -8],
   [6, -4, 0],
   [0, 0, 0],
   [0, 0, 0],
   [-8, 0, 0],
   [0, 0, 0],
   [0, 0, 0],
   [0, 0, 0],
   [0, 0, 0],
   [0, 0, 0]]

def K11 : Table :=
  [[3, -2, 2],
   [-2, 1, 0],
   [2, 0, 0]]


theorem convert00 : transform 4 4 K00 = P00 := by decide +kernel
theorem convert01 : transform 4 1 K01 = P01 := by decide +kernel
theorem convert11 : transform 1 1 K11 = P11 := by decide +kernel

/-- The four-variable coefficient with the common denominator four cleared.
The mixed contraction occurs twice. -/
def total :=
  -extract 4 4 7 7 U₀ U₀ (transform 4 4 K00) +
  4*extract 4 1 7 3 U₀ U₁ (transform 4 1 K01) -
  4*extract 1 1 3 3 U₁ U₁ (transform 1 1 K11)

theorem box_agreement : total = 4*diagonal 4 ∧ total = -1120 := by
  rw [total, convert00, convert01, convert11, test00, test01, test11, diagonal_four.2.2.2]
  decide

end SP03.Two.Box
