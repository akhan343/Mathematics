module
public import SP03.CornerRank

/-! A test on a single polynomial, with no auxiliary unknowns.
Only arithmetic in the univariate quotient is used in the tests. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m r d : ℕ} {p : Polynomial (DataField m)} {U Z : ComplexMat m}
  {R : Type} [CommRing R] {J A B : Mat m R} {t : R}

def ringSide (J A B : Mat m R) :=
  Bᵀ*J*B=0 ∧ ((A-B)ᵀ*B*J)ᵀ = -((A-B)ᵀ*B*J)

def ringPass (h : r ≤ m) (J A B : Mat m R) (t : R) :=
  ringSide J A B ∧ ringSide J Aᵀ Bᵀ ∧ ((B-A)ᵀ*(B-A)).trace=t ∧
    IsUnit (corner h B) ∧ ∀ k : r+1 ≤ m, corner k B=0

theorem ringSide_map (f : R →+* ℂ) (b : ringSide J A B) :
    ringSide (f.mapMatrix J) (f.mapMatrix A) (f.mapMatrix B) := by
  have tr (M : Mat m R) : (f.mapMatrix M)ᵀ=f.mapMatrix Mᵀ := rfl
  simp only [ringSide,tr,← map_mul,← map_sub,← map_neg,b.1,b.2,map_zero,and_self]

theorem ringPass_map {h : r ≤ m} (f : R →+* ℂ) (b : ringPass h J A B t) :
    ringPass h (f.mapMatrix J) (f.mapMatrix A) (f.mapMatrix B) (f t) := by
  refine ⟨ringSide_map f b.1,ringSide_map f b.2.1,?_,?_,?_⟩
  · rw [← b.2.2.1]
    simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,Matrix.sub_apply,
      RingHom.mapMatrix_apply,Matrix.map_apply,map_sum,map_mul,map_sub]
  · rw [← map_corner]
    exact b.2.2.2.1.map f
  · intro k
    rw [← map_corner,b.2.2.2.2 k,map_zero]

theorem on_complex (a : AlgebraicIndependent ℚ (flat U)) (h : r ≤ m) (z : ℂ) :
    ringPass h (std m ℂ) U Z z ↔ central U Z ∧ Z.rank=r ∧ value U Z=z := by
  have v (A B : ComplexMat m) : ringSide (std m ℂ) A B ↔ side A B :=
    central_side_eq.symm
  rw [ringPass,v,v,isUnit_iff_ne_zero]
  constructor
  · rintro ⟨c,b,w,k⟩
    exact ⟨⟨c,b⟩,(corner_rank_eq a ⟨c,b⟩ h).mpr k,w⟩
  · rintro ⟨c,e,w⟩
    exact ⟨c.1,c.2,w,(corner_rank_eq a c h).mp e⟩

section
variable {L : Type} [Field L] [CharZero L] {X Y : Mat m L}
theorem ringPass_reflect (f : L →+* ℂ) (h : r ≤ m) (w : L)
    (c : central (f.mapMatrix X) (f.mapMatrix Y)) (s : (f.mapMatrix Y).rank=r)
    (a : AlgebraicIndependent ℚ (flat (f.mapMatrix X)))
    (v : value (f.mapMatrix X) (f.mapMatrix Y)=f w) :
    ringPass h (std m L) X Y w := by
  have k := (corner_rank_eq a c h).mp s
  refine ⟨(side_change f X Y).mp c.1,(side_change f Xᵀ Yᵀ).mp c.2,
    f.injective ((value_change f X Y).trans v),isUnit_iff_ne_zero.mpr ?_,?_⟩
  · intro z
    apply k.1
    rw [← map_corner,z,map_zero]
  · intro l
    apply f.injective
    rw [map_corner,k.2 l,map_zero]

end

def candidate (p : Polynomial (DataField m)) : Mat m (AdjoinRoot p) :=
  of fun i j => coordinates p (i,j)

def scalarTest (h : r ≤ m) (p : Polynomial (DataField m)) : Prop :=
  0 < p.natDegree ∧ p.Separable ∧ ringPass h
    ((AdjoinRoot.of p).mapMatrix (std m (DataField m)))
    ((AdjoinRoot.of p).mapMatrix (genericMatrix m)) (candidate p) (AdjoinRoot.root p)

theorem test_roots [Algebra (DataField m) ℂ] (a : AlgebraicIndependent ℚ (flat U))
    (g : ∀ i, algebraMap (DataField m) ℂ (dataVar m i)=flat U i)
    {h : r ≤ m} (b : scalarTest h p) :
    ∀ t, (p.map (algebraMap (DataField m) ℂ)).IsRoot t ↔
      ∃! z : Centre U r, value U z.val=t := by
  apply bijection_of_roots a g b.1
  intro y e
  rw [Polynomial.IsRoot.def,eval_map] at e
  let f := AdjoinRoot.lift _ _ e
  have j : f.mapMatrix ((AdjoinRoot.of p).mapMatrix (std m (DataField m)))=std m ℂ := by
    rw [std_blocks,std_blocks]
    ext i k
    rcases i with i|i <;> rcases k with k|k <;> simp [Matrix.one_apply,apply_ite f,apply_ite (AdjoinRoot.of p)]
  have u : f.mapMatrix ((AdjoinRoot.of p).mapMatrix (genericMatrix m))=U :=
    Matrix.ext fun i k => (AdjoinRoot.lift_of e).trans (g (i,k))
  have w := ringPass_map f b.2.2
  rw [j,u,show f (AdjoinRoot.root p)=y from AdjoinRoot.lift_root e,on_complex a] at w
  exact ⟨⟨_,w.1,w.2.1⟩,w.2.2⟩

theorem test_count {h : r ≤ m} (b : scalarTest h p) : centreCount m r=p.natDegree := by
  obtain ⟨V,a,_⟩ := witnesses m
  obtain ⟨φ,g⟩ := embed_data a
  let := φ.toAlgebra
  exact count_of_roots a b.1 b.2.1 (test_roots a g b)

end SP03.Series
end
