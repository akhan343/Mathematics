module
public import SP03.AlgBridgeProjective

/-! One and two marked entries on the strict diagonal witness. -/
@[expose] public section
noncomputable section
namespace SP03.Series.AlgBridge
open Matrix Gauge.Plane Gauge.Plane.Pole

variable {d : Idx 4 → ℂ} {e t f s u v c x y z : ℂ} {W : ComplexMat 4}

def turn (b : Bool) (W : ComplexMat 4) : ComplexMat 4 := if b then Wᵀ else W

theorem turn_turn (b : Bool) (W : ComplexMat 4) : turn b (turn b W)=W := by
  cases b <;> simp [turn]

theorem turn_scale (b : Bool) (c : ℂ) (W : ComplexMat 4) :
    turn b (c • W)=c • turn b W := by cases b <;> simp [turn]

theorem turn_direction (b : Bool) (h : Direction d W) : Direction d (turn b W) := by
  cases b
  exact h
  exact h.flip

def first (W : ComplexMat 4) := W (.inl 3) (.inl 0)
def second (W : ComplexMat 4) := W (.inl 3) (.inl 1)

theorem first_zero (a : AlgebraicIndependent ℚ d) (n : e*e= -1) (b : Bool) (t x y z : ℂ) :
    first (turn b (family d e t x y z))=0 ↔ z=0 := by
  have l (i : Fin 4) : minus d i≠0 := (distinct_data a).1 _
  cases b <;>
    simp [first,turn,family,blocks_lift d n,invB,pull,undoMat,blade,six,l,scaleRoot_ne a]

theorem second_zero (a : AlgebraicIndependent ℚ d) (n : e*e= -1)
    (q : t^2=1) (b : Bool) (x y z : ℂ) :
    second (turn b (family d e t x y z))=0 ↔ y=0 := by
  have l (i : Fin 4) : minus d i≠0 := (distinct_data a).1 _
  have j : t≠0 := by intro h; simp [h] at q
  cases b <;>
    simp [second,turn,family,blocks_lift d n,invB,pull,undoMat,blade,six,l,scaleRoot_ne a,j]

def Sector (d : Idx 4 → ℂ) (W : ComplexMat 4) : Prop :=
  Direction d W ∧ ∃ (b : Bool) (e : ℂ), e*e= -1 ∧ std 4 ℂ * turn b W=e • turn b W

theorem decompose (a : AlgebraicIndependent ℚ d) (h : Sector d W) :
    ∃ (b : Bool) (e t x y z : ℂ), e*e= -1 ∧ t^2=1 ∧ x^2+y^2+z^2=0 ∧
       (x≠0 ∨ y≠0 ∨ z≠0) ∧ W=turn b (family d e t x y z) := by
  obtain ⟨g,b,e,n,s⟩ := h
  obtain ⟨t,x,y,z,q,j,l,h⟩ := (conic_direction_iff a n).mp ⟨turn_direction b g,s⟩
  exact ⟨b,e,t,x,y,z,n,q,j,l,by rw [← h,turn_turn]⟩

theorem two_marks (a : AlgebraicIndependent ℚ d) (h : Sector d W) (p : first W=0) :
    second W≠0 := by
  obtain ⟨b,e,t,x,y,z,n,q,j,l,rfl⟩ := decompose a h
  have w := (first_zero a n b t x y z).mp p
  intro u
  have k := (second_zero a n q b x y z).mp u
  simp [k,w] at j l
  exact l j

theorem family_scale (d : Idx 4 → ℂ) (e t c g : ℂ) :
    family d e t c (c*g) 0=c • family d e t 1 g 0 := by
  have h : blade t c (c*g) 0=c • blade t 1 g 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blade,six] <;> ring
  rw [family,family,h,pull,pull,Matrix.mul_smul,Matrix.smul_mul,
    lift,lift,Matrix.mul_smul,Matrix.smul_mul]

theorem first_decompose (a : AlgebraicIndependent ℚ d) (h : Sector d W) (p : first W=0) :
    ∃ (b : Bool) (e t g c : ℂ), e*e= -1 ∧ t^2=1 ∧ g*g= -1 ∧ c≠0 ∧
        W=c • turn b (family d e t 1 g 0) := by
  obtain ⟨b,e,t,x,y,z,n,q,j,l,rfl⟩ := decompose a h
  have w := (first_zero a n b t x y z).mp p
  subst z
  have k : x≠0 := by
    intro u
    simp [u] at j l
    exact l j
  refine ⟨b,e,t,y/x,x,n,q,?_,k,?_⟩
  · field_simp
    linear_combination j
  rw [← turn_scale,← family_scale,mul_div_cancel₀ _ k]

theorem point_valid (a : AlgebraicIndependent ℚ d) (n : e*e= -1) (q : t^2=1)
    (r : u*u= -1) :
    Direction d (family d e t 1 u 0) ∧ std 4 ℂ * family d e t 1 u 0=e • family d e t 1 u 0 := by
  apply (conic_direction_iff a n).mpr
  exact ⟨t,1,u,0,q,by simp [pow_two,r],Or.inl one_ne_zero,rfl⟩

theorem point_eq (a : AlgebraicIndependent ℚ d) (n : e*e= -1) (q : t^2=1)
    (p : f*f= -1) (r : s^2=1) (k : u*u= -1) (j : v*v= -1)
    (h : family d e t 1 u 0=c • family d f s 1 v 0) :
    e=f ∧ t=s ∧ u=v := by
  obtain ⟨w,m⟩ := point_valid a n q k
  have l := (point_valid a p r j).2
  have eq : e=f := smul_left_injective ℂ w.nz (by
    change e • family d e t 1 u 0=f • family d e t 1 u 0
    rw [← m,h,Matrix.mul_smul,l,smul_comm])
  subst f
  have lin (A : ComplexMat 4) : normalize d (core d (c • A))=c • normalize d (core d A) := by
    rw [normalize,normalize,core,core,show corner (c • A)=c • corner A from rfl,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul]
  have g := recover a n t 1 u 0
  rw [h,lin,recover a n] at g
  have x : c*1=1 := congrArg (fun A => A 0 1) g
  rw [mul_one] at x
  subst c
  rw [one_smul] at g
  have b := blade_inj (Or.inl one_ne_zero) g.symm
  exact ⟨rfl,b.1,b.2.2.1⟩

theorem oriented_eq (a : AlgebraicIndependent ℚ d) (n : e*e= -1) (q : t^2=1)
    (p : f*f= -1) (r : s^2=1) (k : u*u= -1) (j : v*v= -1)
    {b b' : Bool} (h : turn b (family d e t 1 u 0)=c • turn b' (family d f s 1 v 0)) :
    b=b' ∧ e=f ∧ t=s ∧ u=v := by
  have y := congrArg (turn b') h
  rw [turn_scale,turn_turn] at y
  by_cases x : b=b'
  · subst b'
    rw [turn_turn] at y
    exact ⟨rfl,point_eq a n q p r k j y⟩
  have a' (A : ComplexMat 4) : turn b' (turn b A)=Aᵀ := by
    cases b <;> cases b' <;> simp_all only [turn,ite_true,Bool.false_eq_true,ite_false,not_true_eq_false]
  rw [a'] at y
  obtain ⟨w,m⟩ := point_valid a n q k
  have l := (point_valid a p r j).2
  exact (independent_of_transpose a n m w p (by rw [y,Matrix.mul_smul,l,smul_comm])).elim

end SP03.Series.AlgBridge
end
