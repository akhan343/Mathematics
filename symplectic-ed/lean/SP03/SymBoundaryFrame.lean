module
public import SP03.SymBoundaryCheck
public import SP03.SymTracePlaceSteps
public import SP03.SymHiddenPolar

/-! Identify the 32 columns and the two trace factors in the compressed
projective generators, including the signs on both symplectic forms. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

abbrev R := Macaulay.Small F
abbrev V := Mat 4 F
def decode (v : Array ℕ) (a : Letter) : V :=
  Matrix.of fun i j => (get (row v a.val) (num i) (num j) : F)

def assemble (v : Array ℕ) : Mat 4 R :=
  ∑ a : Letter, (X a : R) • (algebraMap F R).mapMatrix (decode v a)

theorem pixel_num : ∀ i j : Ix, Marked.pixel ⟨coord i j,coord_lt i j⟩ = (i,j) :=
  by decide +kernel

theorem num_pixel : ∀ s : Fin 64, num (Marked.pixel s).1 = s.val / 8 ∧
    num (Marked.pixel s).2 = s.val % 8 := by decide +kernel

theorem data_eq (i j : Ix) : Marked.d i j = (input (num i) (num j) : F) := by
  have h : ∀ s : Fin 64, Marked.d (Marked.pixel s).1 (Marked.pixel s).2 =
      (input (num (Marked.pixel s).1) (num (Marked.pixel s).2) : SymRank.k) := by decide +kernel
  simpa only [pixel_num] using h ⟨coord i j,coord_lt i j⟩

theorem negative (u : ℕ) : (neg u : F) = -(u : F) := by
  have b := (Nat.mod_lt u (by decide : 0<1009)).le
  rw [SymHidden.neg,Nat.cast_sub b,ZMod.natCast_mod,ZMod.natCast_self,zero_sub]

variable {v t b c : Array ℕ} (ok : between 0 32 (frameTest v t b c))
include ok

theorem frame_values (a : Letter) (i j : Ix) :
    decode v a i j = Marked.chart.project (Matrix.single i j 1) a ∧
    decode t a i j = decode v a j i ∧
    decode b a i j = (decode v a * Marked.dᵀ) i j ∧
    decode c a i j = (Jm F * decode v a * Jm F * Marked.dᵀ) i j := by
  have u := num_lt j
  have h := each (ok a.val (Nat.zero_le _) a.isLt) _ (coord_lt i j)
  simp only [Bool.and_eq_true,beq_iff_eq,show coord i j / 8 = num i by unfold coord; omega,
    show coord i j % 8 = num j by unfold coord; omega] at h
  refine ⟨?_,?_,?_,?_⟩
  · have p := Marked.proj_single ⟨coord i j,coord_lt i j⟩ a
    rw [pixel_num] at p
    exact (congrArg (fun x : ℕ => (x:F)) h.1.1.1).trans p.symm
  · exact congrArg (fun x : ℕ => (x:F)) h.1.1.2
  · change (SymHidden.read (row b a.val) (coord i j) : F) = _
    rw [h.1.2,ZMod.natCast_mod,cast_total,Matrix.mul_apply]
    simp only [decode,Matrix.of_apply,Matrix.transpose_apply,data_eq,Nat.cast_mul]
  · change (SymHidden.read (row c a.val) (coord i j) : F) = _
    rw [h.2,ZMod.natCast_mod,cast_total,Matrix.mul_apply]
    simp only [decode,Matrix.transpose_apply,data_eq,Nat.cast_mul,cast_sign,negative,
      num_dual,J_right,J_left,Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro k _
    cases i <;> cases k <;> simp [oriented]

theorem shrink_Y :
    Marked.chart.shrink.toRingHom.mapMatrix (generic 4 F) = assemble v := by
  apply Matrix.ext
  intro i j
  change Marked.chart.shrink (X (i,j)) = _
  rw [Chart.shrink,aeval_X,assemble,Matrix.sum_apply]
  change (∑ a : Letter, Marked.chart.project (Matrix.single i j 1) a • (X a : R)) = _
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.smul_apply,smul_eq_mul,mul_comm,Algebra.smul_def,← (frame_values ok a i j).1]
  rfl

theorem trans_Y : (assemble v)ᵀ = assemble t := by
  rw [assemble,assemble,Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.transpose_smul]
  congr 1
  have e : decode t a = (decode v a)ᵀ :=
    Matrix.ext fun i j => (frame_values ok a i j).2.1
  rw [e]
  rfl

def constD := (algebraMap F R).mapMatrix Marked.d
theorem mul_Y : assemble v * constDᵀ = assemble b := by
  rw [assemble,assemble,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  have e : decode b a = decode v a * Marked.dᵀ :=
    Matrix.ext fun i j => (frame_values ok a i j).2.2.1
  rw [Matrix.smul_mul,e,map_mul]
  rfl

theorem twist_Y : Jm R * assemble v * Jm R * constDᵀ = assemble c := by
  simp only [assemble,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro a _
  have e : decode c a = Jm F * decode v a * Jm F * Marked.dᵀ :=
    Matrix.ext fun i j => (frame_values ok a i j).2.2.2
  have h : (algebraMap F R).mapMatrix (Jm F) = Jm R := map_j _
  rw [e,map_mul,map_mul,map_mul,h]
  rfl

theorem geom (p : Bool) (i : Macaulay.Index) :
    Macaulay.generator Marked.chart p i = leading constD (assemble v) p i := by
  have h : Marked.chart.shrink.toRingHom.mapMatrix (constMat Marked.d) = constD := by
    apply Matrix.ext
    intro a b
    change Marked.chart.shrink (MvPolynomial.C (Marked.d a b)) = (algebraMap F R) (Marked.d a b)
    exact Marked.chart.shrink.commutes _
  change Marked.chart.shrink.toRingHom (leading (constMat Marked.d) (generic 4 F) p i) = _
  rw [map_leading,h,shrink_Y ok]

#print axioms geom
end SP03.SymBoundary
end
