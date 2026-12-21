module
public import SP03.WeightedDegree

/-! An existential polynomial encoding of exact rank and both central
stationarity conditions. Auxiliary generalized inverses are not counted. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix MvPolynomial
variable {m n r : ℕ} {U Z D : ComplexMat m} {σ : Type}

theorem exact_rank (Z : ComplexMat m) (r : ℕ) :
    Z.rank=r ↔ ∃ D, Z*D*Z=Z ∧ (D*Z).trace=(r:ℂ) := by
  have rank {D : ComplexMat m} (e : Z*D*Z=Z) : (D*Z).trace = (Z.rank:ℂ) := by
    have k : (D*Z)*(D*Z)=D*Z := by rw [Matrix.mul_assoc,← Matrix.mul_assoc Z,e]
    have q : (D*Z).rank=Z.rank :=
      le_antisymm (rank_mul_le_right _ _) ((show Z.rank=(Z*(D*Z)).rank by
        rw [← Matrix.mul_assoc,e]).le.trans (rank_mul_le_right _ _))
    rw [trace_projection _ k,q]
  constructor
  · rintro rfl
    obtain ⟨D,e⟩ := inner_inverse Z
    exact ⟨D,e,rank e⟩
  · rintro ⟨D,e,k⟩
    exact_mod_cast (rank e).symm.trans k

theorem central_side_eq : side U Z ↔ Zᵀ*std m ℂ*Z=0 ∧ skew (residual U Z) := by
  refine ⟨fun t => ⟨t.1,side_skew t⟩,?_⟩
  rintro ⟨s,t⟩
  refine ⟨s,?_⟩
  intro L h
  obtain ⟨W,g,rfl⟩ := lie_iff.mp h
  simpa only [pairing,residual,Matrix.mul_assoc] using trace_test.mpr t W g

def rankTest (r : ℕ) (U Z D : ComplexMat m) :=
  central U Z ∧ Z*D*Z=Z ∧ (D*Z).trace=(r:ℂ)

def equationsOn (P : (σ → ℂ) → Prop) : Set (MvPolynomial σ ℂ) :=
  {p | ∀ x, P x → eval x p=0}

def byEquations (P : (σ → ℂ) → Prop) :=
  ∀ x, (∀ p ∈ equationsOn P, eval x p=0) → P x

theorem byEquations.and {P Q : (σ → ℂ) → Prop} (h : byEquations P) (k : byEquations Q) :
    byEquations fun x => P x ∧ Q x :=
  fun x e => ⟨h x fun p t => e p fun y hy => t y hy.1,k x fun p t => e p fun y hy => t y hy.2⟩

theorem byEquations.all {ι : Type} {P : ι → (σ → ℂ) → Prop} (h : ∀ i, byEquations (P i)) :
    byEquations fun x => ∀ i, P i x :=
  fun x e i => h i x fun p t => e p fun y hy => t y (hy i)

theorem byEquations.zero (p : MvPolynomial σ ℂ) : byEquations fun x => eval x p=0 :=
  fun _ e => e p fun _ h => h

theorem byEquations.eq {a b : (σ → ℂ) → ℂ} (p : MvPolynomial σ ℂ)
    (e : ∀ x, eval x p=a x-b x) : byEquations fun x => a x=b x :=
  fun x h => sub_eq_zero.mp ((e x).symm.trans (h p fun y t => by rw [e,t,sub_self]))

theorem byEquations.mat {a b : (σ → ℂ) → ComplexMat m} (p : Mat m (MvPolynomial σ ℂ))
    (e : ∀ x, p.map (eval x) = a x-b x) : byEquations fun x => a x=b x := by
  intro x h
  apply sub_eq_zero.mp
  rw [← e x]
  ext i j
  apply h (p i j)
  intro y t
  have q := e y
  rw [t,sub_self] at q
  exact congrArg (fun M => M i j) q

def polyMatrix (u : Entry m → σ) : Mat m (MvPolynomial σ ℂ) :=
  of fun i j => X (u (i,j))

theorem eval_polyMatrix (u : Entry m → σ) (x : σ → ℂ) :
    (polyMatrix u).map (eval x)=matrixOf (x ∘ u) := by ext; simp [polyMatrix,matrixOf]

theorem side_byEquations (u z : Entry m → σ) :
    byEquations fun x => side (matrixOf (x ∘ u)) (matrixOf (x ∘ z)) := by
  let J := (std m ℂ).map (C : ℂ →+* MvPolynomial σ ℂ)
  let A := polyMatrix z
  let B := polyMatrix u
  let R := (B-A)ᵀ*A*J
  simp only [central_side_eq,skew]
  apply byEquations.and
  · apply byEquations.mat (Aᵀ*J*A)
    intro x
    ext i j
    simp only [A,J,polyMatrix,matrixOf,Matrix.map_apply,Matrix.sub_apply,Matrix.zero_apply,
      Matrix.mul_apply,transpose_apply,Matrix.of_apply,map_sum,map_mul,eval_C,eval_X,
      Function.comp_apply,sub_zero]
  · apply byEquations.mat (Rᵀ+R)
    intro x
    ext i j
    simp only [R,A,B,J,residual,polyMatrix,matrixOf,Matrix.map_apply,Matrix.sub_apply,
      Matrix.add_apply,Matrix.neg_apply,Matrix.mul_apply,transpose_apply,Matrix.of_apply,
      map_sum,map_mul,map_sub,map_add,eval_C,eval_X,Function.comp_apply,sub_neg_eq_add]

theorem rank_byEquations (u z d : Entry m → σ) (r : ℕ) :
    byEquations fun x => rankTest r (matrixOf (x ∘ u)) (matrixOf (x ∘ z)) (matrixOf (x ∘ d)) := by
  unfold rankTest central
  refine (byEquations.and (side_byEquations u z)
    (side_byEquations (u ∘ Prod.swap) (z ∘ Prod.swap))).and ?_
  apply byEquations.and
  · apply byEquations.mat (polyMatrix z*polyMatrix d*polyMatrix z-polyMatrix z)
    intro x
    ext i j
    simp only [polyMatrix,matrixOf,Matrix.map_apply,Matrix.sub_apply,Matrix.mul_apply,
      Matrix.of_apply,map_sum,map_mul,map_sub,eval_X,Function.comp_apply]
  · apply byEquations.eq ((polyMatrix d*polyMatrix z).trace - (r:MvPolynomial σ ℂ))
    intro x
    simp only [trace,diag_apply,Matrix.mul_apply,map_sub,map_natCast,map_sum,map_mul,polyMatrix,
      matrixOf,of_apply,eval_X,Function.comp_apply]

end SP03.Series
end
