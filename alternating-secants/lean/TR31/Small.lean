module

public import TR31.Bridge
public import TR31.Propagation

/-! Small right inverses checked using integer arithmetic. -/
@[expose] public section
namespace TR31.Small
open Split Matrix

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumN f k + f k

lemma sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih,Finset.sum_range_succ]

def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => allN f k && f k

theorem allN_iff (f : ℕ → Bool) (n : ℕ) :
    allN f n = true ↔ ∀ i : Fin n, f i = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    rw [allN,Bool.and_eq_true,ih,Fin.forall_fin_succ']
    simp [and_comm]

def digit (x i : ℕ) := (x >>> (8*i)) % 256

abbrev Table := ℕ → ℕ → ℕ

def productTest (A B : Table) (m : ℕ) : Bool :=
  allN (fun i => allN (fun j =>
    sumN (fun k => A i k * B k j) m % 251 == if i = j then 1 else 0) m) m

def asMat (A : Table) (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 251) :=
  Matrix.of fun i j => (A i j : ZMod 251)

lemma test_sound {A B : Table} {m : ℕ} (h : productTest A B m = true) :
    (asMat A m).det ≠ 0 := by
  have hm : asMat A m * asMat B m = 1 := by
    ext i j
    have he := (allN_iff _ _).mp ((allN_iff _ _).mp h i) j
    rw [beq_iff_eq] at he
    have hc := congrArg (fun k : ℕ => (k : ZMod 251)) he
    simp only [ZMod.natCast_mod, sumN_eq, Nat.cast_sum, Nat.cast_mul, apply_ite, Nat.cast_one,
      Nat.cast_zero] at hc
    by_cases hij : i.val = j.val <;> simpa [Matrix.mul_apply,asMat,Matrix.one_apply,Fin.ext_iff,hij] using hc
  intro hz
  have hh := congrArg Matrix.det hm
  rw [Matrix.det_mul,hz,zero_mul,Matrix.det_one] at hh
  exact (by decide : (0 : ZMod 251) ≠ 1) hh

def d3 (A : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
    - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0
    + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

def d4 (A : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  A 0 0 * d3 (A.submatrix Fin.succ (0 : Fin 4).succAbove)
  - A 0 1 * d3 (A.submatrix Fin.succ (1 : Fin 4).succAbove)
  + A 0 2 * d3 (A.submatrix Fin.succ (2 : Fin 4).succAbove)
  - A 0 3 * d3 (A.submatrix Fin.succ (3 : Fin 4).succAbove)

theorem d4_correct (A : Matrix (Fin 4) (Fin 4) ℤ) : d4 A = A.det := by
  rw [Matrix.det_succ_row_zero]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change _ = (-1:ℤ)^0 * A 0 0 * (A.submatrix Fin.succ (0 : Fin 4).succAbove).det +
    ((-1:ℤ)^1 * A 0 1 * (A.submatrix Fin.succ (1 : Fin 4).succAbove).det +
    ((-1:ℤ)^2 * A 0 2 * (A.submatrix Fin.succ (2 : Fin 4).succAbove).det +
    ((-1:ℤ)^3 * A 0 3 * (A.submatrix Fin.succ (3 : Fin 4).succAbove).det + 0)))
  simp only [d4,show ∀ A, d3 A = A.det from fun A => (Matrix.det_fin_three A).symm]
  ring

variable {p n s m : ℕ}

structure Data where
  frames : ℕ
  rows : ℕ
  cols : ℕ
  matrix : ℕ → ℕ
  inverse : ℕ → ℕ

def unpack (d : ℕ → ℕ) : Table := fun i j => digit (d i) j

def row (d : Data) (p i : ℕ) : Row p := fun j => digit d.rows (i*p+j)
def col (d : Data) (p i : ℕ) [NeZero p] : Col p :=
  ⟨0,digit d.cols (3*i),digit d.cols (3*i+1), ⟨digit d.cols (3*i+2) % p, Nat.mod_lt _ (NeZero.pos p)⟩⟩

def frameData (d : Data) (p n : ℕ) : Frame p ℤ :=
  fun (_,j,i,l) => digit d.frames ((j*n+i)*p+l)

def deriv (d : Data) (p n i j : ℕ) [NeZero p] : Matrix (Fin p) (Fin p) ℤ :=
  .of fun k l => if l = (col d p j).l then
    (if row d p i k = (col d p j).i then 1 else 0)
    else frameData d p n (0,(col d p j).j,row d p i k,l)

def valid (d : Data) (p n s m : ℕ) [NeZero p] : Prop :=
  (∀ i : Fin m, StrictMono (row d p i) ∧ (∀ k, row d p i k < n)) ∧
  (∀ j : Fin m, (col d p j).j < s ∧ (col d p j).i < n)

def matchesD (d : Data) (p n m : ℕ) [NeZero p] (D : Matrix (Fin p) (Fin p) ℤ → ℤ) : Bool :=
  allN (fun i => allN (fun j =>
    (D (deriv d p n i j) % 251).toNat == unpack d.matrix i j) m) m

theorem certified [NeZero p] (d : Data) (D : Matrix (Fin p) (Fin p) ℤ → ℤ)
    (hd : ∀ x, D x = x.det) (hv : valid d p n s m) (h : matchesD d p n m D = true)
    (hb : productTest (unpack d.matrix) (unpack d.inverse) m = true) :
    m ≤ secRank p n s := by
  let r : Fin m → Row p := fun i => row d p i
  let c : Fin m → Col p := fun j => col d p j
  let e : ℕ → ℕ := fun _ => 0
  let a : ℕ → ℕ := fun _ => s
  have hr (i) : RowOK e 0 n (r i) :=
    ⟨(hv.1 i).1,(hv.1 i).2,fun t ht hu => by omega⟩
  have hc (j) : ColOK e 0 n a (c j) :=
    ⟨le_rfl,(hv.2 j).1,(hv.2 j).2,fun he => False.elim (he rfl)⟩
  let x := frameData d p n
  let φ := Int.castRingHom (ZMod 251)
  have he : mat e (φ ∘ x) r c = asMat (unpack d.matrix) m := by
    ext i j
    have ht := (allN_iff _ _).mp ((allN_iff _ _).mp h i) j
    rw [beq_iff_eq,hd] at ht
    have hm : mat e (φ ∘ x) r c = φ.mapMatrix (mat e x r c) := by
      ext i j
      simp only [mat,entry,of_apply,RingHom.mapMatrix_apply,map_apply,RingHom.map_det]
      congr 1
      ext k l
      simp only [map_apply,of_apply,Function.comp_apply]
      split_ifs <;> simp
    rw [hm]
    change φ (entry e x (r i) (c j)) = (unpack d.matrix i j : ZMod 251)
    have he' : entry e x (r i) (c j) = (deriv d p n i j).det := by
      simp [entry,deriv,InBlock,e,x,r,c,col]
      rfl
    rw [he',← ht]
    have hpos : 0 ≤ (deriv d p n i j).det % 251 := Int.emod_nonneg _ (by decide)
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hpos]
    exact (ZMod.intCast_mod _ 251).symm
  have hw : W p e 0 n a m := of_mod r c hr hc (φ ∘ x) (by rw [he]; exact test_sound hb)
  exact hw.lower

end TR31.Small
