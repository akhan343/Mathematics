module
public import SP03.SymHiddenCubic26
public import Mathlib.LinearAlgebra.Span.Basic

/-! A one-sided rank transfer. The row identities must hold over the
field of interest, with a common ring of lifts reducing the selected
entries to the checked residue matrices. No assertion about generic
rank is inferred from a modular rank upper bound. -/
@[expose] public section
noncomputable section
namespace SP03.SymHidden
open Matrix

set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

variable {K R E : Type} [Field K] [CommRing R] [CommRing E] [Algebra K E]
variable (f : R →+* K) (g : R →+* F)

def Lift (S : Submodule K E) (x : ℕ → E) (cols : Array ℕ)
    {n : ℕ} (B : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ T : Matrix (Fin n) (Fin n) R, g.mapMatrix T = B ∧
    ∀ i, ∑ j, f (T i j) • x (row cols j.val) ∈ S

theorem solve {n : ℕ} {S : Submodule K E} {u : Fin n → E}
    {A : Matrix (Fin n) (Fin n) K} (nz : A.det ≠ 0)
    (h : ∀ i, ∑ j, A i j • u j ∈ S) (k : Fin n) : u k ∈ S := by
  have r : ∑ i, A⁻¹ k i • (∑ j, A i j • u j) ∈ S :=
    S.sum_mem (fun i _ => S.smul_mem _ (h i))
  simp only [Finset.smul_sum,smul_smul] at r
  rw [Finset.sum_comm] at r
  simp only [← Finset.sum_smul,← Matrix.mul_apply,
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr nz)] at r
  simpa [Matrix.one_apply,ite_smul] using r

theorem fromLift {n : ℕ} {S : Submodule K E} {x : ℕ → E} {cols : Array ℕ}
    {B : Matrix (Fin n) (Fin n) F} (inj : Function.Injective f)
    (h : Lift f g S x cols B) (nz : B.det ≠ 0) (len : cols.size = n)
    {w : ℕ} (hw : w ∈ cols.toList) : x w ∈ S := by
  obtain ⟨T,hT,hr⟩ := h
  have z : (f.mapMatrix T).det ≠ 0 := by
    rw [← RingHom.map_det]
    apply (map_ne_zero_iff f inj).mpr
    intro e
    apply nz
    rw [← hT,← RingHom.map_det,e,map_zero]
  obtain ⟨i,b,eq⟩ := List.mem_iff_getElem.mp hw
  rw [Array.length_toList] at b
  have j : i < n := len ▸ b
  have k : row cols i = w := by
    simpa [row,b] using eq
  rw [← k]
  exact solve (u:=fun i => x (row cols i.val)) z hr ⟨i,j⟩

def atIndex (a : ℕ) : Fin 21 := ⟨a%21,Nat.mod_lt _ (by decide)⟩
def pair (y : Fin 21 → E) (w : ℕ) := y (atIndex (first w)) * y (atIndex (second w))
def triple (y : Fin 21 → E) (w : ℕ) := pair y w * y (atIndex (third w))

variable (y : Fin 21 → E) (S : Submodule K E)

/-- Three linear monomials and the eighteen nonpivot quadratic monomials. -/
def generators (j : Fin 21) : E :=
  if j.val < 3 then y (atIndex (6+7*j.val))
  else pair y (row Quadratic.remaining (j.val-3))

theorem singles (h : ∀ j, generators y j ∈ S)
    {i : Fin 21} (t : tag i.val = 26) : y i ∈ S := by
  have e : i.val ∈ ([6,13,20] : List ℕ) := by
    rw [← Quadratic.singles]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,beq_iff_eq.mpr t⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e|e
  · rw [show i = 6 from Fin.ext e]; exact h 0
  · rw [show i = 13 from Fin.ext e]; exact h 1
  · rw [show i = 20 from Fin.ext e]; exact h 2

def QuadLift : Prop :=
  Lift f g S (pair y) Quadratic.columns (minor 9 (twice Data.quadrics)
    Quadratic.rows Quadratic.columns)

theorem quadratic_sorted (inj : Function.Injective f) (q : QuadLift f g y S)
    (h : ∀ j, generators y j ∈ S)
    {a b : Fin 21} (le : a ≤ b) (t : tag a.val ^^^ tag b.val = 26) :
    y a * y b ∈ S := by
  let w := a.val + 32*b.val
  have d : pair y w = y a * y b := by
    have r : atIndex (first w) = a := Fin.ext (by simp only [atIndex,first,w]; omega)
    have s : atIndex (second w) = b := Fin.ext (by simp only [atIndex,second,w]; omega)
    rw [pair,r,s]
  rw [← d]
  have e := List.all_eq_true.mp Quadratic.pair_cover w (pairs_of le b.isLt t)
  simp only [Bool.or_eq_true,Array.contains_iff_mem] at e
  rcases e with e|e
  · exact fromLift f g inj q Quadratic.nonzero Quadratic.counts.1 (by simpa using e)
  · obtain ⟨i,hi,v⟩ := Array.mem_iff_getElem.mp e
    have k : i < 18 := Quadratic.counts.2 ▸ hi
    have u := h ⟨3+i,by omega⟩
    simpa [generators,row,hi,v] using u

theorem quadratic (inj : Function.Injective f) (q : QuadLift f g y S)
    (h : ∀ j, generators y j ∈ S) {a b : Fin 21}
    (t : tag a.val ^^^ tag b.val = 26) : y a * y b ∈ S := by
  rcases le_total a b with z|z
  · exact quadratic_sorted f g y S inj q h z t
  · rw [mul_comm]
    exact quadratic_sorted f g y S inj q h z ((Nat.xor_comm _ _).trans t)

def isolated (a : Fin 21) := decide ((tag a.val &&& 2) = 2)

def CubicLift : Prop :=
  Lift f g S (triple y) Cubic2.columns
      (minor 226 (times Data.quadrics) Cubic2.rows Cubic2.columns) ∧
  Lift f g S (triple y) Cubic10.columns
      (minor 226 (times Data.quadrics) Cubic10.rows Cubic10.columns) ∧
  Lift f g S (triple y) Cubic18.columns
      (minor 226 (times Data.quadrics) Cubic18.rows Cubic18.columns) ∧
  Lift f g S (triple y) Cubic26.columns
      (minor 226 (times Data.quadrics) Cubic26.rows Cubic26.columns)

private theorem grades : ∀ a b c : Fin 21, (isolated a ^^ isolated b ^^ isolated c) = true →
    (tag a.val ^^^ tag b.val ^^^ tag c.val) ∈ ([2,10,18,26] : List ℕ) := by
  decide +kernel

theorem cubic_sorted (inj : Function.Injective f) (h : CubicLift f g y S)
    (a b c : Fin 21) (i : a ≤ b) (j : b ≤ c)
    (t : (isolated a ^^ isolated b ^^ isolated c) = true) : y a*y b*y c ∈ S := by
  let w := a.val + 32*b.val + 1024*c.val
  have d : triple y w = y a*y b*y c := by
    have r : atIndex (first w) = a := Fin.ext (by simp only [atIndex,first,w]; omega)
    have s : atIndex (second w) = b := Fin.ext (by simp only [atIndex,second,w]; omega)
    have u : atIndex (third w) = c := Fin.ext (by simp only [atIndex,third,w]; omega)
    rw [triple,pair,r,s,u]
  rw [← d]
  have l := grades a b c t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with e|e|e|e
  · apply fromLift f g inj h.1 Cubic2.nonzero Cubic2.column_count
    rw [Cubic2.column_list]
    exact triples_of i j c.isLt e
  · apply fromLift f g inj h.2.1 Cubic10.nonzero Cubic10.column_count
    rw [Cubic10.column_list]
    exact triples_of i j c.isLt e
  · apply fromLift f g inj h.2.2.1 Cubic18.nonzero Cubic18.column_count
    rw [Cubic18.column_list]
    exact triples_of i j c.isLt e
  · apply fromLift f g inj h.2.2.2 Cubic26.nonzero Cubic26.column_count
    rw [Cubic26.column_list]
    exact triples_of i j c.isLt e

theorem cubic (inj : Function.Injective f) (h : CubicLift f g y S)
    (a b c : Fin 21) (t : (isolated a ^^ isolated b ^^ isolated c) = true) :
    y a*y b*y c ∈ S := by
  have swap (x y z : Bool) : (x ^^ y ^^ z) = (x ^^ z ^^ y) := by
    cases x <;> cases y <;> cases z <;> rfl
  have aux (a b c : Fin 21) (i : a ≤ b)
      (u : (isolated a ^^ isolated b ^^ isolated c) = true) :
      y a*y b*y c ∈ S := by
    rcases le_total b c with j|j
    · exact cubic_sorted f g y S inj h a b c i j u
    rw [swap] at u
    rw [mul_right_comm]
    rcases le_total a c with k|k
    · exact cubic_sorted f g y S inj h a c b k j u
    rw [mul_comm (y a) (y c)]
    rw [Bool.xor_comm (isolated a) (isolated c)] at u
    exact cubic_sorted f g y S inj h c a b k i u
  rcases le_total a b with i|i
  · exact aux a b c i t
  rw [mul_comm (y a) (y b)]
  rw [Bool.xor_comm (isolated a) (isolated b)] at t
  exact aux b a c i t

#print axioms cubic
#print axioms quadratic
end SP03.SymHidden
