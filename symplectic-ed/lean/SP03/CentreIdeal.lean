module
public import SP03.CentreDescent

/-! Explicit rank-stratum ideal and its univariate radical test.
The generalized inverse D is a witness, not a uniquely determined point. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open MvPolynomial Matrix
variable {m r : ℕ} {K : Type} [Field K]

abbrev PairVars (m : ℕ) := Entry m ⊕ Entry m
abbrev PairPoly (m : ℕ) (K : Type) [Field K] := MvPolynomial (PairVars m) K

def firstVar (m : ℕ) (K : Type) [Field K] : Mat m (PairPoly m K) :=
  of fun i j => X (.inl (i,j))
def secondVar (m : ℕ) (K : Type) [Field K] : Mat m (PairPoly m K) :=
  of fun i j => X (.inr (i,j))
def entriesOf (B : Mat m (PairPoly m K)) := Set.range (fun i : Entry m => B i.1 i.2)
def sideRows (J U Z : Mat m (PairPoly m K)) :=
  let R := (U-Z)ᵀ*Z*J
  entriesOf (Zᵀ*J*Z) ∪ entriesOf (Rᵀ+R)
def centreRows (A : Mat m K) (r : ℕ) : Set (PairPoly m K) :=
  let Z := firstVar m K
  let D := secondVar m K
  let U := A.map (C : K →+* PairPoly m K)
  let J := (std m K).map (C : K →+* PairPoly m K)
  sideRows J U Z ∪ sideRows J Uᵀ Zᵀ ∪ entriesOf (Z*D*Z-Z) ∪ {(D*Z).trace-(r:PairPoly m K)}

def centreValue (A : Mat m K) : PairPoly m K :=
  let T := firstVar m K-A.map (C : K →+* PairPoly m K)
  (Tᵀ*T).trace

def centreRelation (A : Mat m K) (r : ℕ) (p : Polynomial K) :=
  Polynomial.aeval (centreValue A) p ∈ (Ideal.span (centreRows A r)).radical

variable [Algebra K ℂ]
def vanishes (x : PairVars m → ℂ) (S : Set (PairPoly m K)) := ∀ p ∈ S, aeval x p=0

theorem on_union (x : PairVars m → ℂ) (S T : Set (PairPoly m K)) :
    vanishes x (S ∪ T) ↔ vanishes x S ∧ vanishes x T := by
  simp only [vanishes,Set.mem_union]
  aesop

theorem on_entries (x : PairVars m → ℂ) (B : Mat m (PairPoly m K)) :
    vanishes x (entriesOf B) ↔ (aeval x).toRingHom.mapMatrix B=0 := by
  constructor
  · intro h
    exact Matrix.ext fun i j => h _ ⟨(i,j),rfl⟩
  · rintro h _ ⟨i,rfl⟩
    exact congrArg (fun M => M i.1 i.2) h

theorem on_side (x : PairVars m → ℂ) (J A B : Mat m (PairPoly m K))
    (j : (aeval x).toRingHom.mapMatrix J=std m ℂ) :
    vanishes x (sideRows J A B) ↔
    side ((aeval x).toRingHom.mapMatrix A) ((aeval x).toRingHom.mapMatrix B) := by
  have t (M : Mat m (PairPoly m K)) :
      (aeval x).toRingHom.mapMatrix Mᵀ=((aeval x).toRingHom.mapMatrix M)ᵀ := rfl
  simp only [sideRows,on_union,on_entries,central_side_eq,skew,residual,map_add,map_sub,map_mul,
    t,j,eq_neg_iff_add_eq_zero]

theorem zero_iff (A : Mat m K) (r : ℕ) (x : PairVars m → ℂ) :
    x ∈ MvPolynomial.zeroLocus ℂ (Ideal.span (centreRows A r)) ↔
    rankTest r ((algebraMap K ℂ).mapMatrix A) (matrixOf (x ∘ Sum.inl)) (matrixOf (x ∘ Sum.inr)) := by
  let f := (aeval x : PairPoly m K →ₐ[K] ℂ).toRingHom
  have tr (M : Mat m (PairPoly m K)) : f.mapMatrix Mᵀ=(f.mapMatrix M)ᵀ := rfl
  have j : f.mapMatrix ((std m K).map C)=std m ℂ := by
    rw [std_blocks,std_blocks]
    ext i k
    rcases i with i|i <;> rcases k with k|k <;> simp [f,Matrix.one_apply,apply_ite]
  have atA : f.mapMatrix (A.map C)=(algebraMap K ℂ).mapMatrix A := by ext; simp [f]
  have z : f.mapMatrix (firstVar m K)=matrixOf (x ∘ Sum.inl) := by
    ext; simp [f,firstVar,matrixOf]
  have d : f.mapMatrix (secondVar m K)=matrixOf (x ∘ Sum.inr) := by
    ext; simp [f,secondVar,matrixOf]
  have single (M : Mat m (PairPoly m K)) :
      vanishes x {M.trace-(r:PairPoly m K)} ↔ (f.mapMatrix M).trace=(r:ℂ) := by
    simp [vanishes,trace,f,sub_eq_zero]
  rw [MvPolynomial.zeroLocus_span,Set.mem_ofPred_eq]
  change vanishes x (centreRows A r) ↔ _
  simp only [centreRows,on_union,on_entries,on_side x _ _ _ j,single,rankTest,central,
    show (aeval x : PairPoly m K →ₐ[K] ℂ).toRingHom=f from rfl,
    tr,map_sub,map_mul,atA,z,d,sub_eq_zero,and_assoc]

theorem centreValue_eval (A : Mat m K) (x : PairVars m → ℂ) :
    aeval x (centreValue A) =
    value ((algebraMap K ℂ).mapMatrix A) (matrixOf (x ∘ Sum.inl)) := by
  simp only [centreValue,value,pairing,trace,diag_apply,Matrix.mul_apply,Matrix.sub_apply,
    transpose_apply,Matrix.map_apply,RingHom.mapMatrix_apply,firstVar,of_apply,matrixOf,
    Function.comp_apply,map_sum,map_mul,map_sub,aeval_X,aeval_C]

theorem relation_iff (A : Mat m K) (r : ℕ) (p : Polynomial K) :
    centreRelation A r p ↔ ∀ z : Centre ((algebraMap K ℂ).mapMatrix A) r,
      (p.map (algebraMap K ℂ)).IsRoot (value ((algebraMap K ℂ).mapMatrix A) z.val) := by
  let V := (algebraMap K ℂ).mapMatrix A
  have q (x : PairVars m → ℂ) :
      aeval x (Polynomial.aeval (centreValue A) p)=0 ↔
      (p.map (algebraMap K ℂ)).IsRoot (value V (matrixOf (x ∘ Sum.inl))) := by
    let f := (aeval x : PairPoly m K →ₐ[K] ℂ).toRingHom
    have k : f.comp (algebraMap K (PairPoly m K))=algebraMap K ℂ :=
      RingHom.ext fun y => (aeval x : PairPoly m K →ₐ[K] ℂ).commutes y
    change f _ = 0 ↔ _
    rw [Polynomial.aeval_def,Polynomial.hom_eval₂,k,show f (centreValue A)=_ from centreValue_eval A x,
      Polynomial.IsRoot.def,Polynomial.eval_map]
  rw [centreRelation,← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K:=ℂ),
    MvPolynomial.mem_vanishingIdeal_iff]
  simp only [zero_iff,q]
  constructor
  · intro h z
    obtain ⟨D,d⟩ := (exact_rank _ _).mp z.property.2
    exact h (Sum.elim (flat z.val) (flat D)) ⟨z.property.1,d⟩
  · intro h x b
    exact h ⟨_,b.1,(exact_rank _ _).mpr ⟨_,b.2⟩⟩

end SP03.Series
end
