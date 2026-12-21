module
public import SP03.TripleFour
public import SP03.OrbitMinor

/-! Transport the nonsingular Jacobian through the two involutions over the dual numbers. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Asym
open Matrix PrimeLift PrimeFiber Matching

open Series.Gauge TrivSqZeroExt
variable {m : ℕ} {U X H : ComplexMat m} {d : Idx m → ℂ}
def η : Jet := (0,1)

def moveJet (X H : ComplexMat m) := liftC.mapMatrix X + η • liftC.mapMatrix H

theorem jets (e : eqs U X = 0) :
    eqs (liftC.mapMatrix U) (moveJet X H) = 0 ↔ linOp U X H = 0 := by
  have z : η^2=0 := by
    rw [sq]
    exact TrivSqZeroExt.ext (by change (0:ℂ)*0=0; simp)
      (by change (0:ℂ)*1+1*0=0; simp)
  have zz (A : Mat m Jet) : (0:Jet) • A = 0 := by
    apply Matrix.ext
    intro i j
    exact zero_mul (A i j)
  rw [moveJet,expansion,← eqs_map,← slope_map,e,map_zero,zero_add,z,zz,add_zero]
  change _ ↔ PrimeLift.slope U X H = 0
  constructor
  · intro v
    ext i j
    have t := congrArg (fun M : Mat m Jet => (M i j).snd) v
    change (0:ℂ)*0+1*(PrimeLift.slope U X H i j) = 0 at t
    simpa using t
  · intro u
    rw [u,map_zero,smul_zero]

theorem zero_iff : critical U X ↔ eqs U X=0 :=
  ⟨fun c => congrArg matrixOf ((full_zero (flat U) (flat X)).mpr c),
    fun e => (full_zero (flat U) (flat X)).mp (congrArg flat e)⟩

theorem trans_good (c : Good d X) : Good d Xᵀ := by
  have k := Series.transpose_branch c.1
  rw [diagonal_transpose] at k
  refine ⟨k,?_⟩
  rw [injective_iff_map_eq_zero]
  intro H y
  have a := (jets (zero_iff.mp k)).mpr y
  have two : IsUnit (2:Jet) := ⟨⟨_,_,mul_comm _ _ |>.trans half, half⟩, rfl⟩
  have b := Plane.Pole.Compress.transpose_equations two a
  have u : (liftC.mapMatrix (diagonal d))ᵀ = liftC.mapMatrix (diagonal d) :=
    congrArg liftC.mapMatrix (diagonal_transpose _)
  have w : (moveJet Xᵀ H)ᵀ=moveJet X Hᵀ := by rw [moveJet,transpose_add,transpose_smul]; rfl
  rw [w,u] at b
  have h := c.2 (((jets (zero_iff.mp c.1)).mp b).trans (map_zero _).symm)
  simpa using congrArg Matrix.transpose h

theorem mirror_twice {R : Type} [CommRing R] (A : Mat m R) : mirror (mirror A)=A := by
  ext i j
  cases i <;> cases j <;> simp [mirror,parity]

theorem mirror_good (c : Good d X) : Good d (mirror X) := by
  have k := mirror_eqs d (zero_iff.mp c.1)
  refine ⟨zero_iff.mpr k,?_⟩
  rw [injective_iff_map_eq_zero]
  intro H y
  have a := (jets k).mpr y
  have u : liftC.mapMatrix (diagonal d) = diagonal (liftC ∘ d) := diagonal_map (map_zero _)
  rw [u] at a
  have b := mirror_eqs _ a
  have w : mirror (moveJet (mirror X) H) = moveJet X (mirror H) := by
    have p (A B : Mat m Jet) : mirror (A + η • B) = mirror A + η • mirror B := by
      apply Matrix.ext
      intro i j
      cases i <;> cases j <;> simp [mirror,parity,add_comm]
    rw [moveJet,p,← mirror_map,mirror_twice,← mirror_map,moveJet]
  rw [w,← u] at b
  have h := c.2 (((jets (zero_iff.mp c.1)).mp b).trans (map_zero _).symm)
  simpa [mirror_twice,show mirror (0:ComplexMat m)=0 by simp [mirror]] using congrArg mirror h

end SP03.Triple.Asym
