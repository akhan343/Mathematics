module
public import SP03.TripleCheck
public import SP03.Central

/-! At a diagonal datum a unique simple lift inherits both involutions
of the residue, transpose and change of sign in the off-diagonal blocks. -/
@[expose] public section
noncomputable section
namespace SP03.Triple
open Matrix PrimeLift PrimeFiber Matching

variable {R S : Type} [CommRing R] [CommRing S] {m p : ℕ}
def parity (R : Type) [CommRing R] : Idx m → R := Sum.elim (fun _ => 1) (fun _ => -1)
def mirror (X : Mat m R) := diagonal (parity R) * X * diagonal (parity R)

theorem mirror_tr (X : Mat m R) : mirror Xᵀ = (mirror X)ᵀ := by
  simp [mirror,Matrix.mul_assoc]
theorem mirror_mul (A B : Mat m R) : mirror (A*B)=mirror A*mirror B := by
  have d : diagonal (n:=Idx m) (parity R) * diagonal (parity R)=1 := by
    rw [diagonal_mul_diagonal]
    have h : (fun i : Idx m => parity R i * parity R i) = fun _ => 1 := by
      funext i; cases i <;> simp [parity]
    rw [h,diagonal_one]
  unfold mirror
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal (parity R)) (diagonal (parity R)),d,Matrix.one_mul]

theorem mirror_diag (d : Idx m → R) : mirror (diagonal d)=diagonal d := by
  rw [mirror,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext i
  cases i <;> simp [parity]

theorem mirror_j :
    mirror (-Matrix.J (Fin m) R) = -(-Matrix.J (Fin m) R) := by
  ext i j
  cases i <;> cases j <;> simp [mirror,parity,Matrix.J]

theorem mirror_eqs (d : Idx m → R) {X : Mat m R}
    (e : eqs (diagonal d) X=0) : eqs (diagonal d) (mirror X)=0 := by
  have plus (A B : Mat m R) : mirror (A+B)=mirror A+mirror B := by
    simp [mirror,Matrix.mul_add,Matrix.add_mul]
  have minus (A B : Mat m R) : mirror (A-B)=mirror A-mirror B := by
    simp [mirror,Matrix.mul_sub,Matrix.sub_mul]
  have z : mirror (0 : Mat m R)=0 := by simp [mirror]
  have h := congrArg mirror e
  simp only [eqs,plus,minus,mirror_tr,mirror_mul,mirror_j,mirror_diag,z] at h
  simp only [eqs,Matrix.neg_mul,Matrix.mul_neg,transpose_neg,neg_neg] at h ⊢
  exact neg_eq_zero.mp (by convert h using 1; abel)

theorem mirror_map (f : R →+* S) (X : Mat m R) :
    f.mapMatrix (mirror X)=mirror (f.mapMatrix X) := by
  have d : f.mapMatrix (diagonal (parity R : Idx m → R))=diagonal (parity S) := by
    ext i j
    cases i <;> cases j <;> simp [diagonal_apply,parity,apply_ite] <;> grind
  rw [mirror,map_mul,map_mul,d,mirror]

theorem sym_lift [Fact p.Prime] {d : Idx m → O p} (j : O p →+* ℂ)
    (inj : Function.Injective j) {X : Mat m (O p)} (e : eqs (diagonal d) X=0)
    (s : (jac ((red p).mapMatrix (diagonal d)) ((red p).mapMatrix X)).det ≠ 0)
    (a : ((red p).mapMatrix X)ᵀ = (red p).mapMatrix X)
    (b : mirror ((red p).mapMatrix X) = (red p).mapMatrix X) :
    (j.mapMatrix X)ᵀ = j.mapMatrix X ∧ mirror (j.mapMatrix X) = j.mapMatrix X := by
  have k : eqs (j.mapMatrix (diagonal d)) (j.mapMatrix X)=0 := by rw [← eqs_map,e,map_zero]
  have c : critical (j.mapMatrix (diagonal d)) (j.mapMatrix X) :=
    (full_zero (flat (j.mapMatrix (diagonal d))) (flat (j.mapMatrix X))).mp (congrArg flat k)
  have y := Series.transpose_branch c
  have v : (j.mapMatrix (diagonal d))ᵀ=j.mapMatrix (diagonal d) := by
    change j.mapMatrix (diagonal d)ᵀ = _
    rw [diagonal_transpose]
  rw [v] at y
  have t : eqs (diagonal d) Xᵀ=0 := by
    apply Matrix.map_injective inj
    change j.mapMatrix (eqs (diagonal d) Xᵀ) = j.mapMatrix 0
    rw [eqs_map,map_zero]
    exact congrArg matrixOf ((full_zero (flat (j.mapMatrix (diagonal d))) (flat (j.mapMatrix Xᵀ))).mpr y)
  have k₁ := PrimeFiber.unique e t a s
  have k₂ := PrimeFiber.unique e (mirror_eqs d e) (by rw [mirror_map,b]) s
  exact ⟨congrArg j.mapMatrix k₁,by rw [← mirror_map,k₂]⟩

end SP03.Triple
