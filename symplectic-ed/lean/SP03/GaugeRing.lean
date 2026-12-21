module
public import SP03.GaugeDegree

/-! Reconstruction over commutative rings. This version works with
nilpotent coefficients, so it can detect infinitesimal solutions. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]

variable {J U : Mat m R} {A B E : Tall m r R} {K S L T : Sq r R} {a : R}

structure Stationary (J U : Mat m R) (E A B : Tall m r R) (S T : Sq r R) : Prop where
  norm : Eᵀ*A=1
  reg : IsUnit (Bᵀ*E).det
  isoA : Aᵀ*J*A=0
  isoB : Bᵀ*J*B=0
  skewS : Sᵀ = -S
  skewT : Tᵀ = -T
  first : (U-A*Bᵀ)*B = J*A*S
  second : (U-A*Bᵀ)ᵀ*A = J*B*T

theorem twice {α : Type} [AddCommGroup α] [Module R α] (h : a*2=1) {x : α}
    (e : x= -x) : x=0 := by
  have t : (2:R) • x=0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp e
  simpa only [smul_smul,h,one_smul,smul_zero] using congrArg (a • ·) t

theorem separate (h : a*2=1) (k : Kᵀ=K) (s : Sᵀ = -S) (e : K+S=0) :
    K=0 ∧ S=0 := by
  have t := congrArg Matrix.transpose e
  rw [transpose_add,k,s,transpose_zero] at t
  have u := twice h (add_left_cancel (e.trans t.symm))
  rw [u,add_zero] at e
  exact ⟨e,u⟩

theorem errors (h : a*2=1) (j : Jᵀ = -J) (l : Lᵀ=L) {d : R} (q : IsUnit d)
    (t : error J (d • A) d L=0) : Aᵀ*A=L ∧ Aᵀ*J*A=0 := by
  simp only [error,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two,
    ← smul_sub,← smul_add] at t
  have w := (q.mul q).smul_left_cancel.mp (t.trans (smul_zero (d*d)).symm)
  obtain ⟨u,v⟩ := separate h (S:=Aᵀ*J*A) (K:=Aᵀ*A-L)
    (by rw [transpose_sub,l,transpose_mul,transpose_transpose])
    (by rw [transpose_mul,transpose_mul,j,transpose_transpose,Matrix.neg_mul,
      Matrix.mul_neg,Matrix.mul_assoc]) w
  exact ⟨sub_eq_zero.mp u,v⟩

def Satisfied (c : Output r R) := IsUnit c.1 ∧ c.2.1=0 ∧ c.2.2=0

theorem restore (h : a*2=1) (j : Jᵀ = -J)
    (k : Kᵀ=K) (l : Lᵀ=L) (s : Sᵀ = -S) (t : Tᵀ = -T)
    (g : Satisfied (equations J E K L (operator J U (E*Eᵀ) K L S T))) :
    ∃ A B, Stationary J U E A B S T ∧ Bᵀ*B=K ∧ Aᵀ*A=L := by
  let M := operator J U (E*Eᵀ) K L S T
  let v := M⁻¹ *ᵥ join E 0
  let A := fstM v
  let B := sndM v
  change Satisfied (equations J E K L M) at g
  simp only [Satisfied,equations,IsUnit.mul_iff] at g
  obtain ⟨⟨⟨q,p⟩,w⟩,y,z⟩ := g
  have c : cramer M E = M.det • v := by
    have adj : M.adjugate=M.det • M⁻¹ := by
      calc
        _ = (M.adjugate*M)*M⁻¹ := by rw [Matrix.mul_assoc,mul_nonsing_inv _ q,mul_one]
        _ = _ := by rw [adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
    rw [cramer,adj,smul_mulVec]
  have b₁ : fstM (cramer M E)=M.det • A := by rw [c]; rfl
  have b₂ : sndM (cramer M E)=M.det • B := by rw [c]; rfl
  rw [b₁,Matrix.mul_smul,det_smul] at p
  rw [b₂,transpose_smul,Matrix.smul_mul,det_smul] at w
  rw [b₁] at y
  rw [b₂] at z
  obtain ⟨da,ia⟩ := errors h j l q y
  obtain ⟨db,ib⟩ := errors h j k q z
  have f : M *ᵥ join A B = join E 0 := by
    rw [show join A B=v from split v]
    unfold v
    rw [mulVec_mulVec,mul_nonsing_inv _ q,one_mulVec]
  unfold M at f
  rw [general_action,join_eq] at f
  have n := normalize (isUnit_of_mul_isUnit_right p) db da ia ib f.1 f.2
  have u := (laws n db da rfl).mp f
  exact ⟨A,B,⟨n,isUnit_of_mul_isUnit_right w,ia,ib,s,t,u.1,u.2⟩,db,da⟩

theorem parts (h : a*2=1) (X : Sq r R) :
    (a • (X+Xᵀ))ᵀ=a • (X+Xᵀ) ∧ (a • (X-Xᵀ))ᵀ= -(a • (X-Xᵀ)) ∧
      a • (X+Xᵀ) + a • (X-Xᵀ)=X := by
  refine ⟨by rw [transpose_smul,transpose_add,transpose_transpose,add_comm X],
    by rw [transpose_smul,transpose_sub,transpose_transpose,← neg_sub,smul_neg],?_⟩
  rw [← smul_add,show X+Xᵀ+(X-Xᵀ)=X+X by abel,← two_smul R X,smul_smul,h,one_smul]

theorem reconstruct (h : a*2=1) (j : Jᵀ = -J) {X Y : Sq r R}
    (g : Satisfied (program J U E a X Y)) :
    ∃ A B S T, Stationary J U E A B S T ∧ X=Bᵀ*B+S ∧ Y=Aᵀ*A+T := by
  obtain ⟨k,s,x⟩ := parts h X
  obtain ⟨l,t,y⟩ := parts h Y
  obtain ⟨A,B,w,u,v⟩ := restore h j k l s t g
  exact ⟨A,B,_,_,w,by rw [u,x],by rw [v,y]⟩

end SP03.Series.Gauge
end
