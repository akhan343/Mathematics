module
public import SP03.SymHiddenDecompose
public import SP03.PrimeSystem

/-! The stored coefficients are the actual polarizations of the
quadratic matrix equation on the moving part of the residue chart. -/
@[expose] public section
noncomputable section
namespace SP03.SymHidden
open Matrix PrimeLift

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

abbrev Ix := Idx 4
def num : Ix → ℕ := Sum.elim (fun i => i.val) (fun i => 4+i.val)
def dual : Ix → Ix := Sum.elim Sum.inr Sum.inl
def coord (i j : Ix) := 8*num i + num j

theorem num_lt (i : Ix) : num i < 8 := by cases i <;> simp [num] <;> omega
theorem coord_lt (i j : Ix) : coord i j < 64 := by
  have := num_lt i
  have := num_lt j
  unfold coord
  omega

theorem num_dual : ∀ i : Ix, bar (num i) = num (dual i) := by decide +kernel

variable {A : Type} [CommRing A]
def oriented (i : Ix) (x : A) := Sum.elim (fun _ => x) (fun _ => -x) i
def Jm (A : Type) [CommRing A] := -Matrix.J (Fin 4) A
def B (U V : Mat 4 A) :=
  Uᵀ * Jm A * V - (Uᵀ * V * Jm A + (Uᵀ * V * Jm A)ᵀ)

theorem J_left (V : Mat 4 A) (i j : Ix) :
    (Jm A * V) i j = oriented i (V (dual i) j) := by
  cases i <;> simp [Jm,oriented,dual,Matrix.mul_apply,Matrix.J,Matrix.one_apply]

theorem J_right (V : Mat 4 A) (i j : Ix) :
    (V * Jm A) i j = -oriented j (V i (dual j)) := by
  cases j <;> simp [Jm,oriented,dual,Matrix.mul_apply,Matrix.J,Matrix.one_apply]

theorem B_entry (U V : Mat 4 A) (i j : Ix) : B U V i j =
    ∑ k : Ix, (U k i * (oriented k (V (dual k) j) + oriented j (V k (dual j))) +
      U k j * oriented i (V k (dual i))) := by
  rw [B,Matrix.mul_assoc,Matrix.mul_assoc Uᵀ V]
  have atU (X : Mat 4 A) (p q : Ix) : (Uᵀ*X) p q = ∑ k, U k p*X k q := Matrix.mul_apply
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.transpose_apply,atU,J_left,J_right,mul_neg,Finset.sum_neg_distrib,
    mul_add,Finset.sum_add_distrib]
  abel

def basis (a : Mv) : Mat 4 F := Matrix.of fun i j =>
  (get (row Data.frame a.val) (num i) (num j) : F)

theorem cast_sign (i : Ix) (x : ℕ) : (sign (num i) x : F) = oriented i (x : F) := by
  cases i with
  | inl i => simp [sign,num,oriented]
  | inr i =>
    have b := (Nat.mod_lt x (by decide : 0<1009)).le
    have e : sign (num (.inr i)) x = neg x := by simp [sign,num]
    rw [e,neg,Nat.cast_sub b,ZMod.natCast_mod,ZMod.natCast_self,zero_sub]
    rfl

theorem cast_total (h : ℕ → ℕ) :
    (total 8 h : F) = ∑ i : Ix, (h (num i) : F) := by
  rw [Fintype.sum_sum_type,Fin.sum_univ_four,Fin.sum_univ_four]
  simp only [total,Nat.cast_add,zero_add,add_assoc]
  rfl

theorem cast_bilinear (a b : Mv) (i j : Ix) :
    (bilinear (row Data.frame a.val) (row Data.frame b.val) (num i) (num j) : F) =
      B (basis a) (basis b) i j := by
  rw [bilinear,cast_total,B_entry]
  simp only [Nat.cast_add,Nat.cast_mul,cast_sign,num_dual,basis,of_apply]

theorem polar_ok (a b : Mv) (i j : Ix) (le : a ≤ b) :
    (coeff Data.quadrics (coord i j) a.val b.val : F) =
      B (basis a) (basis b) i j + (if a=b then 0 else B (basis b) (basis a) i j) := by
  have t := num_lt j
  rw [coeff_ok (coord_lt i j) le b.isLt,show coord i j / 8 = num i by unfold coord; omega,
    show coord i j % 8 = num j by unfold coord; omega,polar,ZMod.natCast_mod,Nat.cast_add]
  simp only [apply_ite Nat.cast,Fin.val_inj,Nat.cast_zero,cast_bilinear]

private theorem trans_checked : all 21 (fun a => all 8 fun i => all 8 fun j =>
    get (row Data.frame a) j i ==
      if tag a < 16 then get (row Data.frame a) i j else neg (get (row Data.frame a) i j)%1009)
    = true := by decide +kernel

theorem basis_transpose (a : Mv) :
    (basis a)ᵀ = if tag a.val < 16 then basis a else -(basis a) := by
  ext i j
  have e := beq_iff_eq.mp (each (each (each trans_checked a.val a.isLt)
    (num i) (num_lt i)) (num j) (num_lt j))
  by_cases h : tag a.val < 16
  · simp only [ite_eq_left h,basis,transpose_apply,of_apply,e]
  · have c (x : ℕ) : (↑(neg x % 1009) : F) = -(x:F) := by
      have b := (Nat.mod_lt x (by decide : 0<1009)).le
      rw [neg,ZMod.natCast_mod,Nat.cast_sub b,ZMod.natCast_mod,ZMod.natCast_self,zero_sub]
    simp only [ite_eq_right h,basis,transpose_apply,of_apply,e,c,Matrix.neg_apply]

theorem B_map {R : Type} [CommRing R] (f : R →+* A) (X Y : Mat 4 R) :
    f.mapMatrix (B X Y) = B (f.mapMatrix X) (f.mapMatrix Y) := by
  have t (H : Mat 4 R) : f.mapMatrix Hᵀ = (f.mapMatrix H)ᵀ := rfl
  have j : f.mapMatrix (Jm R) = Jm A := by
    rw [Jm,Jm,map_neg,RingHom.mapMatrix_apply,Matrix.map_J]
  simp only [B,t,map_add,map_sub,map_mul,j]

theorem B_smul (x y : A) (X Y : Mat 4 A) :
    B (x • X) (y • Y) = (x*y) • B X Y := by
  simp only [B,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub,smul_add]
  rw [mul_comm y x]

theorem B_sum (X : Mv → Mat 4 A) :
    B (∑ a, X a) (∑ b, X b) = ∑ a, ∑ b, B (X a) (X b) := by
  rw [Finset.sum_comm (f:=fun a b => B (X a) (X b))]
  simp only [B,transpose_sum,Matrix.sum_mul,Matrix.mul_sum,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

variable {E : Type} [CommRing E] [Algebra F E] (y : Mv → E)

def assembled := ∑ a : Mv, y a • (algebraMap F E).mapMatrix (basis a)

theorem assembled_entry (i j : Ix) : assembled y i j =
    ∑ a : Mv, (read (row Data.frame a.val) (coord i j) : F) • y a := by
  rw [assembled,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.smul_apply,smul_eq_mul,mul_comm,Algebra.smul_def]
  rfl

theorem assembled_reflected : assembled (reflected y) = (assembled y)ᵀ := by
  rw [assembled,assembled,transpose_sum]
  apply Finset.sum_congr rfl
  intro a _
  have t (Z : Mat 4 F) : ((algebraMap F E).mapMatrix Z)ᵀ =
      (algebraMap F E).mapMatrix Zᵀ := rfl
  rw [transpose_smul,t,basis_transpose,reflected]
  split_ifs
  · rfl
  · rw [map_neg,neg_smul,smul_neg]

def atom (i j : Ix) (a b : Mv) :=
  B (basis a) (basis b) i j • (y a * y b)

theorem expand (i j : Ix) :
    PrimeLift.quadratic (assembled y) i j = ∑ a, ∑ b, atom y i j a b := by
  change B (assembled y) (assembled y) i j = _
  rw [assembled,B_sum,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [B_smul,← B_map,Matrix.smul_apply,smul_eq_mul,mul_comm,atom,Algebra.smul_def]
  rfl

theorem triangular (i j : Ix) (a b : Mv) :
    (if a ≤ b then summand y (coord i j) a b else 0) =
      (if a ≤ b then atom y i j a b else 0) + (if a < b then atom y i j b a else 0) := by
  by_cases e : a ≤ b
  · rw [ite_eq_left e,ite_eq_left e,summand,polar_ok a b i j e]
    rcases e.eq_or_lt with h|h
    · subst b
      simp [atom]
    rw [ite_eq_left h,ite_eq_right h.ne,add_smul]
    unfold atom
    rw [mul_comm (y b) (y a)]
  · simp [e,show ¬a < b from fun k => e k.le]

theorem plain_eq (i j : Ix) :
    plain y (coord i j) = PrimeLift.quadratic (assembled y) i j := by
  rw [plain,expand]
  simp only [triangular,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun a b : Mv => if a < b then atom y i j b a else 0),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rcases le_or_gt a b with h|h
  · simp [h,not_lt.mpr h]
  · simp [h,not_le.mpr h]

theorem components (S : Submodule F E) (i j : Ix)
    (a : PrimeLift.quadratic (assembled y) i j ∈ S)
    (b : PrimeLift.quadratic (assembled y)ᵀ i j ∈ S) (t : ℕ) :
    quadraticRow (RingHom.id F) y (coord i j) t ∈ S := by
  apply component y (coord_lt i j) S
  · rw [plain_eq]; exact a
  · rw [plain_eq,assembled_reflected]; exact b

#print axioms polar_ok
#print axioms components
end SP03.SymHidden
