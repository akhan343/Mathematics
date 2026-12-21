module
public import SP03.FourSimple

/-! Read the second column after multiplying it by the symplectic form. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice.Four
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

def J (m : ℕ) (R : Type) [CommRing R] : Mat m R := fromBlocks 0 1 (-1) 0
def point (x : Full m 2 → R) : V R :=
  ![par x (0,0), par x (1,1), par x (0,1), par x (1,0)]
def readV (x : Full m 2 → R) (i : Idx m) : V R :=
  let A := fstM (vec x)
  let B := sndM (vec x)
  ![A i 0,(J m R*A) i 1,B i 0,(J m R*B) i 1]

theorem J_apply (A : Tall m 2 R) (i : Fin m) (j) :
    (J m R*A) (.inl i) j=A (.inr i) j ∧ (J m R*A) (.inr i) j= -A (.inl i) j := by
  simp [J,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]

theorem J_mul (A : Tall m 2 R) : J m R*(J m R*A) = -A := by
  ext i j
  cases i <;> simp only [(J_apply _ _ _).1,(J_apply _ _ _).2,Matrix.neg_apply]

theorem view_eq {x y : Full m 2 → R} (p : point x=point y)
    (v : ∀ i, readV x i=readV y i) : x=y := by
  have u (i : Idx m) (k : Fin 4) := congrFun (v i) k
  funext i
  rcases i with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · fin_cases i <;> fin_cases j
    · exact congrFun p 0
    · exact congrFun p 2
    · exact congrFun p 3
    · exact congrFun p 1
  · fin_cases j
    · exact u i 0
    · cases i with
      | inl i =>
        have e := u (.inr i) 1
        simp [readV,(J_apply _ _ _).2] at e
        exact e
      | inr i =>
        have e := u (.inl i) 1
        simp only [readV,Matrix.cons_val_one,(J_apply _ _ _).1] at e
        exact e
  · fin_cases j
    · exact u i 2
    · cases i with
      | inl i =>
        have e := u (.inr i) 3
        simp [readV,(J_apply _ _ _).2] at e
        exact e
      | inr i =>
        have e := u (.inl i) 3
        simp [readV,(J_apply _ _ _).1] at e
        exact e

def make (p : V R) (v : Idx m → V R) : Full m 2 → R
  | .inl (i,j) => if i=j then (if i=0 then p 0 else p 1) else if i=0 then p 2 else p 3
  | .inr (.inl (i,j)) => if j=0 then v i 0 else
      Sum.elim (fun k => -v (.inr k) 1) (fun k => v (.inl k) 1) i
  | .inr (.inr (i,j)) => if j=0 then v i 2 else
      Sum.elim (fun k => -v (.inr k) 3) (fun k => v (.inl k) 3) i

theorem make_point (p : V R) (v : Idx m → V R) : point (make p v)=p := by
  funext i
  fin_cases i <;> rfl

theorem make_read (p : V R) (v : Idx m → V R) : readV (make p v)=v := by
  funext i j
  cases i <;> fin_cases j <;> simp [readV,(J_apply _ _ _).1,(J_apply _ _ _).2,
    fstM,sndM,vec,make]

theorem map_J {S : Type} [CommRing S] (f : R →+* S) :
    (J m R).map f=J m S := by
  ext i j
  cases i <;> cases j <;> simp [J,Matrix.one_apply,apply_ite f]

theorem map_points {S : Type} [CommRing S] (f : R →+* S) (x : Full m 2 → R) :
    point (f ∘ x)=f ∘ point x := by
  funext i
  fin_cases i <;> rfl

theorem map_read {S : Type} [CommRing S] (f : R →+* S) (x : Full m 2 → R) (i) :
    readV (f ∘ x) i=f ∘ readV x i := by
  have t (A : Tall m 2 R) : (J m R*A).map f=J m S*A.map f := by rw [Matrix.map_mul,map_J]
  funext j
  fin_cases j
  · rfl
  · exact congrArg (fun M => M i 1) (t (fstM (vec x))).symm
  · rfl
  · exact congrArg (fun M => M i 1) (t (sndM (vec x))).symm

end SP03.Series.Gauge.Slice.Four
end
