module
public import SP03.SliceFrames

/-! A square system with r² parameters and homogeneous linear frame equations. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]
variable {U Z : ComplexMat m} {A B : Thin m r}

abbrev Param (r : ℕ) := Fin r × Fin r
def diagP (p : Param r → R) := fun i => p (i,i)
def alt (p : Param r → R) (rev : Bool) : Sq r R :=
  let v (i j : Fin r) := if rev then p (j,i) else p (i,j)
  of fun i j => if i < j then v i j else if j < i then -v j i else 0

def op (J V : Mat m R) (p : Param r → R) :=
  operator J V 0 (diagonal (diagP p)) 1 (alt p false) (alt p true)

def quad (J : Mat m R) (v : Row m r → R) (s : R) (i : Param r) : R :=
  let A := fstM v
  let B := sndM v
  if i.1 < i.2 then (Aᵀ*J*A) i.1 i.2
  else if i.2 < i.1 then (Bᵀ*J*B) i.2 i.1
  else (Aᵀ*A) i.1 i.2 - s^2

theorem alt_skew (p : Param r → R) (b : Bool) : (alt p b)ᵀ = -alt p b := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [alt,h,h.not_gt]
  · subst j; simp [alt]
  · simp [alt,h,h.not_gt]

variable {J V : Mat m R} {P Q : Tall m r R} {S T : Sq r R} {a : R}
    {d : Fin r → R} {p : Param r → R}

theorem op_zero :
    op J V p *ᵥ join P Q = 0 ↔
      P * diagonal (diagP p) + J*P*alt p false = V*Q ∧
      Q + J*Q*alt p true = Vᵀ*P := by
  have t := general_action (0 : Tall m r R) P Q J V
    (diagonal (diagP p)) 1 (alt p false) (alt p true)
  simp only [Matrix.zero_mul,add_zero,Matrix.mul_one] at t
  rw [op,t,show (0 : Row m r → R)=join 0 0 from (split 0).symm,join_eq,
    sub_eq_zero,sub_eq_zero]

theorem iso_upper (h : a*2=1) (j : Jᵀ = -J)
    (b : ∀ i k, i < k → (Pᵀ*J*P) i k = 0) : Pᵀ*J*P=0 := by
  have g : (Pᵀ*J*P)ᵀ = -(Pᵀ*J*P) := by
    rw [transpose_mul,transpose_mul,j,transpose_transpose,Matrix.neg_mul,Matrix.mul_neg,
      Matrix.mul_assoc]
  have t (i k) : (Pᵀ*J*P) k i = -(Pᵀ*J*P) i k := congrArg (fun M => M i k) g
  ext i k
  rcases lt_trichotomy i k with l|l|l
  · exact b _ _ l
  · subst k; exact twice h (t i i)
  · rw [t,b _ _ l,neg_zero,Matrix.zero_apply]

theorem quad_zero (h : a*2=1) (j : Jᵀ = -J) :
    quad J (join P Q) 1 = 0 ↔ Pᵀ*J*P = 0 ∧ Qᵀ*J*Q = 0 ∧ ∀ i, (Pᵀ*P) i i = 1 := by
  have l : fstM (join P Q)=P := rfl
  have u : sndM (join P Q)=Q := rfl
  constructor
  · intro g
    refine ⟨iso_upper h j ?_,iso_upper h j ?_,?_⟩
    · intro i k lt
      simpa [quad,l,lt] using congrFun g (i,k)
    · intro i k lt
      simpa [quad,u,lt,lt.not_gt] using congrFun g (k,i)
    · intro i
      simpa [quad,l,sub_eq_zero] using congrFun g (i,i)
  · rintro ⟨b,c,e⟩
    funext ⟨i,k⟩
    rcases lt_trichotomy i k with t|t|t
    · simp [quad,l,b,t]
    · subst k; simp [quad,l,e]
    · simp [quad,u,c,t,t.not_gt]

structure Solution (J V : Mat m R) (P Q : Tall m r R) (S T : Sq r R) (d : Fin r → R) : Prop where
  norm : Pᵀ*P=1
  gram : Qᵀ*Q=diagonal d
  reg : IsUnit (diagonal d).det
  sep : Separate d
  isoA : Pᵀ*J*P=0
  isoB : Qᵀ*J*Q=0
  skewS : Sᵀ = -S
  skewT : Tᵀ = -T
  first : (V-P*Qᵀ)*Q = J*P*S
  second : (V-P*Qᵀ)ᵀ*P = J*Q*T

theorem solution_iff (h : a*2=1) (j : Jᵀ = -J) (k : IsUnit (diagonal (diagP p)).det)
    (s : Separate (diagP p)) :
    Solution J V P Q (alt p false) (alt p true) (diagP p) ↔
    quad J (join P Q) 1 = 0 ∧ op J V p *ᵥ join P Q = 0 := by
  rw [quad_zero h j,op_zero]
  constructor
  · intro x
    have b := x.first
    have c := x.second
    rw [Matrix.sub_mul,Matrix.mul_assoc,x.gram] at b
    rw [transpose_sub,transpose_mul,transpose_transpose,Matrix.sub_mul,Matrix.mul_assoc,x.norm,
      Matrix.mul_one] at c
    exact ⟨⟨x.isoA,x.isoB,fun i => by rw [x.norm,Matrix.one_apply_eq]⟩,
      (sub_eq_iff_eq_add'.mp b).symm,(sub_eq_iff_eq_add'.mp c).symm⟩
  · rintro ⟨⟨b,c,e⟩,l,u⟩
    have t : Pᵀ*P*diagonal (diagP p)=Qᵀ*Q := by
      have z : Pᵀ*(V*Q)=Pᵀ*P*diagonal (diagP p) := by
        rw [← l,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc Pᵀ,← Matrix.mul_assoc Pᵀ,
          b,Matrix.zero_mul,add_zero]
      have v : Qᵀ*(Vᵀ*P)=Qᵀ*Q := by
        rw [← u,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,c,Matrix.zero_mul,add_zero]
      rw [← z]
      simpa only [transpose_mul,transpose_transpose,Matrix.mul_assoc] using congrArg Matrix.transpose v
    have g : Pᵀ*P = 1 := by
      have w := congrArg Matrix.transpose t
      rw [transpose_mul,diagonal_transpose,transpose_mul,transpose_transpose,
        transpose_mul,transpose_transpose] at w
      rw [diagonal_of s (t.trans w.symm),← diagonal_one]
      exact congrArg diagonal (funext e)
    rw [g,Matrix.one_mul] at t
    refine ⟨g,t.symm,k,s,b,c,alt_skew _ _,alt_skew _ _,?_,?_⟩
    · rw [Matrix.sub_mul,Matrix.mul_assoc,← t,← l,add_sub_cancel_left]
    · rw [transpose_sub,transpose_mul,transpose_transpose,Matrix.sub_mul,Matrix.mul_assoc,g,
        Matrix.mul_one,← u,add_sub_cancel_left]

end SP03.Series.Gauge.Slice
end
