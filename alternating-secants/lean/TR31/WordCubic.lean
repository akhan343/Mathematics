module

public import TR31.Word

/-!
# Sparse cubic minors

Columns are sorted by the coordinate used for replacement. The contributions
to an output row come from just three contiguous intervals of columns.
Each cofactor is a two by two determinant with cyclic ordering of the
remaining row and column numbers.
-/

@[expose] public section
namespace TR31.Word
open TR31.Small Matrix

structure T where
  frames : ℕ
  rows : ℕ
  cols : ℕ
  offsets : ℕ
  V : ℕ → ℕ
  Q : ℕ → ℕ

def minor (d : T) (n a b j : ℕ) : ℕ :=
  let z := digit d.cols (3*j)
  let l := digit d.cols (3*j+2) % 3
  let v := (l+1)%3
  let w := (l+2)%3
  let x := (z*n+a)*3
  let y := (z*n+b)*3
  let f := digit d.frames
  (f (x+v) * f (y+w) + 65536*251 - f (x+w) * f (y+v)) % 251

def start (d : T) (e : ℕ) := (d.offsets >>> (16*e)) % 65536

def part (d : T) (n e a b : ℕ) :=
  let o := start d e
  sumN (fun i => minor d n a b (o+i) * d.V (o+i)) (start d (e+1) - o)

def lhs (d : T) (n i : ℕ) :=
  let x := digit d.rows (3*i)
  let y := digit d.rows (3*i+1)
  let z := digit d.rows (3*i+2)
  part d n x y z + part d n y z x + part d n z x y

def test (d : T) (n m : ℕ) : Bool :=
  allN (fun i => lhs d n i == 2^(32*i) + 251 * d.Q i) m

def coord (d : T) (j : ℕ) := digit d.cols (3*j+1)

def ordered (d : T) (n m : ℕ) : Prop :=
  ∀ e : Fin n, start d (e.val+1) ≤ m ∧ ∀ j : Fin m,
    coord d j = e.val ↔ start d e ≤ j.val ∧ j.val < start d (e.val+1)

def row (d : T) (i : ℕ) : Split.Row 3 := fun l => digit d.rows (3*i+l)

def cols (d : T) (j : ℕ) : ℕ := digit d.cols (3*j)
def slot (d : T) (j : ℕ) : Fin 3 := ⟨digit d.cols (3*j+2) % 3, Nat.mod_lt _ (by decide)⟩
def val (d : T) (n j a : ℕ) (l : Fin 3) := digit d.frames ((j*n+a)*3+l.val)

def term (d : T) (n e a b j : ℕ) :=
  if coord d j = e then minor d n a b j else 0

def coeff (d : T) (n i j : ℕ) :=
  let r := row d i
  term d n (r 0) (r 1) (r 2) j + term d n (r 1) (r 2) (r 0) j +
    term d n (r 2) (r 0) (r 1) j

def raw (d : T) (n m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => (Matrix.of fun a l : Fin 3 =>
    if l = slot d j then (if row d i a = coord d j then (1 : ℤ) else 0)
    else (val d n (cols d j) (row d i a) l : ℤ)).det

variable {d : T} {n m : ℕ}

lemma part_eq (ho : ordered d n m) {e : ℕ} (he : e < n) (a b : ℕ) :
    part d n e a b = ∑ j : Fin m, term d n e a b j * d.V j := by
  obtain ⟨hbound,h⟩ := ho ⟨e,he⟩
  change start d (e+1) ≤ m at hbound
  have hf : (Finset.range m).filter (fun j => coord d j = e) =
      Finset.Ico (start d e) (start d (e+1)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    exact ⟨fun ⟨hj,hh⟩ => (h ⟨j,hj⟩).mp hh,
      fun hh => ⟨lt_of_lt_of_le hh.2 hbound,(h ⟨j,lt_of_lt_of_le hh.2 hbound⟩).mpr hh⟩⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => term d n e a b j * d.V j)]
  simp only [term,ite_mul,zero_mul]
  rw [←Finset.sum_filter,hf,Finset.sum_Ico_eq_sum_range]
  unfold part
  rw [sumN_eq, Fin.sum_univ_eq_sum_range (fun j => minor d n a b (start d e+j) * d.V (start d e+j))]

lemma lhs_eq (ho : ordered d n m) (i : ℕ) (hi : ∀ l, row d i l < n) :
    lhs d n i = ∑ j : Fin m, coeff d n i j * d.V j := by
  let r := row d i
  change part d n (r 0) (r 1) (r 2) + part d n (r 1) (r 2) (r 0) +
    part d n (r 2) (r 0) (r 1) = _
  rw [part_eq ho (hi 0),part_eq ho (hi 1),part_eq ho (hi 2)]
  simp only [coeff,r,add_mul,Finset.sum_add_distrib]

lemma coeff_lt {i : ℕ} (hr : StrictMono (row d i)) (j : ℕ) : coeff d n i j < 256 := by
  have h₁ := hr (by decide : (0 : Fin 3) < 1)
  have h₂ := hr (by decide : (1 : Fin 3) < 2)
  have ht (a b : ℕ) : minor d n a b j < 251 := Nat.mod_lt _ (by decide)
  have := ht (row d i 1) (row d i 2)
  have := ht (row d i 2) (row d i 0)
  have := ht (row d i 0) (row d i 1)
  simp only [coeff,term]
  split_ifs <;> omega

lemma two_minor (x y z w : ℕ) (hy : y < 256) (hz : z < 256) :
    (((x*w + 65536*251 - y*z) % 251 : ℕ) : ZMod 251) =
    (x : ZMod 251)*w - y*z := by
  have hle : y*z ≤ x*w + 65536*251 :=
    le_trans (Nat.mul_le_mul hy.le hz.le) (by omega)
  rw [ZMod.natCast_mod,Nat.cast_sub hle]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have : (251 : ZMod 251) = 0 := by decide
  rw [this]
  ring

lemma minor_eq (d : T) (n a b j : ℕ) :
    (minor d n a b j : ZMod 251) =
    (val d n (cols d j) a (slot d j+1) : ZMod 251) *
      val d n (cols d j) b (slot d j+2) -
    (val d n (cols d j) a (slot d j+2) : ZMod 251) *
      val d n (cols d j) b (slot d j+1) := by
  unfold minor
  dsimp only
  apply two_minor <;> exact Nat.mod_lt _ (by decide)

lemma signed_three (c : Fin 3) (x : Fin 3 → ZMod 251)
    (a : Fin 3 → Fin 3 → ZMod 251) :
    (Matrix.of fun i j => if j = c then x i else a i j).det =
      x 0 * (a 1 (c+1) * a 2 (c+2) - a 1 (c+2) * a 2 (c+1)) +
      x 1 * (a 2 (c+1) * a 0 (c+2) - a 2 (c+2) * a 0 (c+1)) +
      x 2 * (a 0 (c+1) * a 1 (c+2) - a 0 (c+2) * a 1 (c+1)) := by
  fin_cases c <;> simp [Matrix.det_fin_three, Fin.reduceAdd] <;> ring

lemma raw_map (d : T) (n m : ℕ) :
    (Int.castRingHom (ZMod 251)).mapMatrix (raw d n m) = asMat (coeff d n) m := by
  ext i j
  let φ := Int.castRingHom (ZMod 251)
  let x := fun a : Fin 3 => if coord d j = row d i a then (1 : ZMod 251) else 0
  let y := fun a l : Fin 3 => (val d n (cols d j) (row d i a) l : ZMod 251)
  have he : (φ.mapMatrix (raw d n m)) i j =
      (Matrix.of fun a l => if l = slot d j then x a else y a l).det := by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply,raw,Matrix.of_apply,RingHom.map_det]
    congr 1
    ext a l
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,apply_ite,
      map_zero,map_one,map_natCast,x,y,eq_comm (a := coord d j)]
    split_ifs <;> rfl
  rw [he,signed_three,asMat,Matrix.of_apply]
  simp only [coeff,term,Nat.cast_add,apply_ite Nat.cast,minor_eq,Nat.cast_zero,
    x,y,ite_mul,one_mul,zero_mul]

theorem check (d : T) {n m : ℕ} (hm : m < 65536)
    (hr : ∀ i : Fin m, StrictMono (row d i) ∧ ∀ l, row d i l < n)
    (ho : ordered d n m) (hv : bitTest d.V m (mask 8 m) = true)
    (hq : bitTest d.Q m (mask 24 m) = true) (hw : test d n m = true) :
    (raw d n m).det ≠ 0 := by
  have hp : productTest (coeff d n) (fun i => lane (d.V i)) m = true := by
    apply word_sound _ _ d.Q hm (fun i j => coeff_lt (hr i).1 j) hv hq
    intro i
    rw [←lhs_eq ho _ (hr i).2]
    exact beq_iff_eq.mp ((allN_iff _ _).mp hw i)
  intro hz
  apply test_sound hp
  rw [←raw_map, ←RingHom.map_det, hz, map_zero]

end TR31.Word
