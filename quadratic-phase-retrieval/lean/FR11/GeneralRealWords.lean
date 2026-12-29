module

public import FR11.GeneralRealRigidity
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Real Pauli words and the generators in dimensions 1, 2, 4, 8, 16
-/

@[expose] public section
noncomputable section

open Matrix

namespace FR11.RealStability

variable {a b k n : ℕ}

def tensor (X : Mat a) (Y : Mat b) : Mat (a*b) :=
  reindexAlgEquiv ℝ ℝ finProdFinEquiv (kroneckerMap (· * ·) X Y)

theorem tensor_mul (X Y : Mat a) (U V : Mat b) :
    tensor X U * tensor Y V = tensor (X*Y) (U*V) := by
  rw [tensor,tensor,tensor,← map_mul,← Matrix.mul_kronecker_mul]

theorem tensor_one : tensor (1 : Mat a) (1 : Mat b) = 1 := by
  rw [tensor,one_kronecker_one,map_one]

theorem tensor_star (X : Mat a) (Y : Mat b) : (tensor X Y)ᴴ = tensor Xᴴ Yᴴ := by
  rw [tensor,tensor,← conjTranspose_kronecker]
  rfl

theorem tensor_neg_left (X : Mat a) (Y : Mat b) : tensor (-X) Y = -tensor X Y := by
  unfold tensor
  rw [← map_neg]
  congr 1
  ext
  simp

theorem tensor_neg_right (X : Mat a) (Y : Mat b) : tensor X (-Y) = -tensor X Y := by
  unfold tensor
  rw [← map_neg]
  congr 1
  ext
  simp

namespace Word

def signed (b : Bool) (X : Mat a) : Mat a := if b then -X else X

theorem tensor_signed (p q : Bool) (X : Mat a) (Y : Mat b) :
    tensor (signed p X) (signed q Y) = signed (p ^^ q) (tensor X Y) := by
  cases p <;> cases q <;> simp [signed,tensor_neg_left,tensor_neg_right]

def atom (i : Fin 4) : Mat 2 :=
  ![1,!![0,1;1,0],!![1,0;0,-1],!![0,1;-1,0]] i

def alt (i j : Fin 4) : Bool := i != 0 && j != 0 && i != j

theorem atom_star (i : Fin 4) : (atom i)ᴴ = signed (i == 3) (atom i) := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [atom,signed,Matrix.one_apply]

theorem atom_square (i : Fin 4) : atom i * atom i = signed (i == 3) 1 := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [atom,signed,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two]

theorem atom_mul (i j : Fin 4) : atom i * atom j = signed (alt i j) (atom j * atom i) := by
  ext k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [atom,signed,alt,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two]

abbrev W (k : ℕ) := Fin k → Fin 4

def evaluate : (k : ℕ) → W k → Mat (2^k)
  | 0, _ => 1
  | k+1,w => tensor (evaluate k (w ∘ Fin.succ)) (atom (w 0))

def parity : (k : ℕ) → W k → Bool
  | 0, _ => false
  | k+1,w => parity k (w ∘ Fin.succ) ^^ (w 0 == 3)

def cross : (k : ℕ) → W k → W k → Bool
  | 0,_,_ => false
  | k+1,w,v => cross k (w ∘ Fin.succ) (v ∘ Fin.succ) ^^ alt (w 0) (v 0)

theorem evaluate_square (w : W k) :
    evaluate k w * evaluate k w = signed (parity k w) 1 := by
  induction k with
  | zero => simp [evaluate,signed,parity]
  | succ k ih =>
    erw [evaluate,tensor_mul,ih,atom_square,tensor_signed,tensor_one,parity]; rfl

theorem evaluate_star (w : W k) :
    (evaluate k w)ᴴ = signed (parity k w) (evaluate k w) := by
  induction k with
  | zero => simp [evaluate,signed,parity]
  | succ k ih => erw [evaluate,tensor_star,ih,atom_star,tensor_signed,parity]; rfl

theorem evaluate_mul (w v : W k) :
    evaluate k w * evaluate k v = signed (cross k w v) (evaluate k v * evaluate k w) := by
  induction k with
  | zero => simp [evaluate,signed,cross]
  | succ k ih =>
    erw [evaluate,evaluate,tensor_mul,ih,atom_mul,tensor_signed,← tensor_mul,cross]; rfl

end Word

def Realizable (d n : ℕ) : Prop :=
  ∃ G : Family ℝ d n, Involutions G ∧ ∀ i, (G i).IsHermitian

theorem Word.realizable (w : Fin n → W k)
    (hp : ∀ i, parity k (w i) = false)
    (ha : ∀ i j, i ≠ j → cross k (w i) (w j) = true) : Realizable (2^k) n := by
  refine ⟨fun i => evaluate k (w i),⟨fun i => ?_,fun i j h => ?_⟩,fun i => ?_⟩
  · rw [evaluate_square,hp]; rfl
  · rw [evaluate_mul,ha _ _ h]; rfl
  · rw [IsHermitian,evaluate_star,hp]; rfl

namespace Word

def w1 : Fin 2 → W 1 := ![![1],![2]]
def w2 : Fin 3 → W 2 := ![![0,1],![0,2],![3,3]]
def w3 : Fin 5 → W 3 := ![![0,0,1],![0,0,2],![0,3,3],![3,1,3],![3,2,3]]
def w4 : Fin 9 → W 4 := ![![0,0,0,1],![0,0,0,2],![0,0,3,3],![0,3,1,3],
  ![1,3,2,3],![2,3,2,3],![3,0,2,3],![3,1,1,3],![3,2,1,3]]

theorem base0 : Realizable 1 1 :=
  ⟨fun _ => 1,⟨fun _ => one_mul _,fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩,
    fun _ => isHermitian_one⟩

theorem base1 : Realizable 2 2 := realizable w1 (by decide) (by decide)

theorem base2 : Realizable 4 3 := realizable w2 (by decide) (by decide)

theorem base3 : Realizable 8 5 := realizable w3 (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem base4 : Realizable 16 9 := realizable w4 (by decide) (by decide)

end Word

end FR11.RealStability
