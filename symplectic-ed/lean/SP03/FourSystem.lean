module
public import SP03.FourView

/-! Equivalence with the full normalized system, also over dual numbers. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice.Four
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

theorem col_eq {A B : Tall m 2 R} :
    A=B ↔ ∀ i, A i 0=B i 0 ∧ (J m R*A) i 1=(J m R*B) i 1 := by
  refine ⟨fun e => by simp [e],fun e => ?_⟩
  ext i k
  fin_cases k
  · exact (e i).1
  cases i with
  | inl i => simpa [(J_apply _ _ _).2] using (e (.inr i)).2
  | inr i => simpa [(J_apply _ _ _).1] using (e (.inl i)).2

theorem Jdiag (d : Idx m → R) (A : Tall m 2 R) :
    J m R*(diagonal d*A) = diagonal (d ∘ Sum.swap)*(J m R*A) := by
  ext i j
  cases i <;> simp [(J_apply _ _ _).1,(J_apply _ _ _).2,diagonal_mul]

theorem op_cells (d : Idx m → R) (x : Full m 2 → R) :
    op (J m R) (diagonal d) (par x) *ᵥ vec x=0 ↔
    ∀ i, Cell (d i) (d i.swap) (point x) (readV x i) := by
  rw [← Gauge.split (vec x),op_zero,diagonal_transpose,col_eq,col_eq,← forall_and]
  apply forall_congr'
  intro i
  rw [Matrix.mul_add,Matrix.mul_add,Jdiag,Jdiag,← Matrix.mul_assoc (J m R) _ (diagonal _),
    ← Matrix.mul_assoc (J m R) _ (alt _ false),← Matrix.mul_assoc (J m R) _ (alt _ true),
    J_mul,J_mul]
  simp only [Cell,Matrix.add_apply,mul_diagonal,diagonal_mul,Function.comp_apply]
  have u (A : Tall m 2 R) (b) :
      (A*alt (par x) b) i 0= -(A i 1*(if b then par x (1,0) else par x (0,1))) ∧
      (A*alt (par x) b) i 1=A i 0*(if b then par x (1,0) else par x (0,1)) := by
    cases b <;> simp [Matrix.mul_apply,alt,Fin.sum_univ_two]
  simp [readV,point,diagP,(u _ _).1,(u _ _).2,sub_eq_add_neg,mul_comm,and_assoc]

theorem sum_squares (A : Tall m 2 R) :
    (∑ i, (J m R*A) i 1^2) = (Aᵀ*A) 1 1 := by
  rw [Matrix.mul_apply]
  simp [Fintype.sum_sum_type,(J_apply _ _ _).1,(J_apply _ _ _).2,pow_two,add_comm]

theorem forms_iff (x : Full m 2 → R) :
    quad (J m R) (vec x) 1 = 0 ↔ Forms (readV x) = goal R := by
  let A := fstM (vec x)
  let B := sndM (vec x)
  have a (P : Tall m 2 R) :
      (∑ i, P i 0 * (J m R*P) i 1)=(Pᵀ*J m R*P) 0 1 := by rw [Matrix.mul_assoc]; rfl
  have s (P : Tall m 2 R) : (∑ i, P i 0 ^ 2) = (Pᵀ*P) 0 0 := by
    simp only [pow_two]; rfl
  have b : Forms (readV x) = ![(Aᵀ*A) 0 0,(Aᵀ*A) 1 1,(Aᵀ*J m R*A) 0 1,(Bᵀ*J m R*B) 0 1] := by
    funext i
    fin_cases i <;> simp [Forms,row,readV,A,B,Finset.sum_apply,sum_squares,a,s,-Fintype.sum_sum_type]
  rw [b]
  constructor
  · intro h
    have y (i j) := congrFun h (i,j)
    funext k
    fin_cases k
    · simpa [A,quad,goal,sub_eq_zero] using y 0 0
    · simpa [A,quad,goal,sub_eq_zero] using y 1 1
    · simpa [A,quad,goal] using y 0 1
    · simpa [B,quad,goal] using y 1 0
  · intro h
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j
    · simpa [quad,goal,A,sub_eq_zero] using congrFun h 0
    · simpa [quad,goal,A] using congrFun h 2
    · simpa [quad,goal,B] using congrFun h 3
    · simpa [quad,goal,A,sub_eq_zero] using congrFun h 1

theorem valid_iff (d : Idx m → R) (x : Full m 2 → R) :
    Valid d (point x) (readV x) ↔ system (J m R) (diagonal d) x=0 := by
  rw [Valid,← op_cells,← forms_iff]
  exact ⟨fun ⟨b,c⟩ => funext fun i => by cases i <;> simp [system,b,c],
    fun e => ⟨funext fun i => congrFun e (.inr i),funext fun i => congrFun e (.inl i)⟩⟩

end SP03.Series.Gauge.Slice.Four
end
