module
public import SP03.SymPlaceProject
public import SP03.OrbitMinor

/-! The sign projector preserves the actual critical ideal over a field
where 2 is invertible. This includes the residue fields of the rank tests. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed.Residue
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress MvPolynomial Module Triple Place

set_option maxHeartbeats 2000000
variable {K : Type} [Field K] {x : Label → K}

section
variable {R : Type} [CommRing R]

theorem symmetric (y : Label → R) : (data y)ᵀ = data y := by
  have t : ∀ i j, slot j i = slot i j := by decide +kernel
  ext i j
  simp only [data,transpose_apply,of_apply,t i j]

theorem reflectedData (y : Label → R) : mirror (data y) = data y := by
  have t : ∀ i j, slot (.inl i) (.inr j)=none ∧ slot (.inr i) (.inl j)=none := by decide +kernel
  ext i j
  rw [mirror,mul_diagonal,diagonal_mul]
  cases i <;> cases j <;> simp [data,parity,fun i j => (t i j).1,fun i j => (t i j).2]

theorem mirror_point {y : Label → R} {Y : Mat 4 R} (h : eqs (data y) Y = 0) :
    eqs (data y) (mirror Y) = 0 := by
  have plus (V W : Mat 4 R) : mirror (V+W)=mirror V+mirror W := by
    simp [mirror,Matrix.mul_add,Matrix.add_mul]
  have minus (V W : Mat 4 R) : mirror (V-W)=mirror V-mirror W := by
    simp [mirror,Matrix.mul_sub,Matrix.sub_mul]
  have z : mirror (0 : Mat 4 R)=0 := by simp [mirror]
  have g := congrArg mirror h
  simp only [eqs,plus,minus,mirror_tr,mirror_mul,mirror_j,reflectedData,z] at g
  unfold eqs
  simp only [Matrix.neg_mul,Matrix.mul_neg,transpose_neg,neg_neg] at g ⊢
  exact neg_eq_zero.mp (by convert g using 1; abel)

def signed (Y : Mat 4 R) := diagonal (firstSign R) * Y * diagonal (firstSign R)

theorem signedData (y : Label → R) : signed (data y) = data y := by
  have t : ∀ i j, slot i j ≠ none → (Pencil.halfIdx i=2 ↔ Pencil.halfIdx j=2) := by decide +kernel
  ext i j
  rw [signed,mul_diagonal,diagonal_mul]
  by_cases h : slot i j = none
  · simp [data,h]
  simp only [firstSign,t i j h]
  split <;> simp

theorem signed_mul (V W : Mat 4 R) : signed (V*W) = signed V * signed W := by
  have d : diagonal (firstSign R) * diagonal (firstSign R) = 1 := by
    rw [diagonal_mul_diagonal]
    have h : (fun i => firstSign R i * firstSign R i) = fun _ => 1 := by
      funext i; unfold firstSign; split <;> simp
    rw [h,diagonal_one]
  unfold signed
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal (firstSign R)) (diagonal (firstSign R)),d,Matrix.one_mul]

theorem signed_j : signed (-Matrix.J (Fin 4) R) = -Matrix.J (Fin 4) R := by
  ext i j
  rw [signed,mul_diagonal,diagonal_mul]
  cases i <;> cases j <;> simp [Matrix.J,firstSign,Pencil.halfIdx,Matrix.one_apply]
  all_goals split_ifs <;> simp_all

theorem signed_point {y : Label → R} {Y : Mat 4 R} (h : eqs (data y) Y = 0) :
    eqs (data y) (signed Y) = 0 := by
  have plus (V W : Mat 4 R) : signed (V+W)=signed V+signed W := by
    simp [signed,Matrix.mul_add,Matrix.add_mul]
  have minus (V W : Mat 4 R) : signed (V-W)=signed V-signed W := by
    simp [signed,Matrix.mul_sub,Matrix.sub_mul]
  have tr (V : Mat 4 R) : signed Vᵀ = (signed V)ᵀ := by simp [signed,Matrix.mul_assoc]
  have z : signed (0 : Mat 4 R)=0 := by simp [signed]
  have g := congrArg signed h
  simp only [eqs,plus,minus,tr,signed_mul,signed_j,signedData,z] at g
  exact g

end

def matrix (U : Mat 4 K) := (cls U).toRingHom.mapMatrix (PrimeFiber.generic 4 K)

theorem point (U : Mat 4 K) :
    eqs ((algebraMap K (AlgebraAt U)).mapMatrix U) (matrix U) = 0 := by
  let q := (cls U).toRingHom
  change eqs (q.mapMatrix (constMat U)) (q.mapMatrix (PrimeFiber.generic 4 K)) = 0
  rw [← eqs_map]
  ext i j
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(i,j),rfl⟩)

abbrev transform (K : Type) [Field K] := Place.polys K →ₐ[K] Place.polys K

theorem stable {U : Mat 4 K} (F : transform K) {Y : Mat 4 (AlgebraAt U)}
    (e : eqs ((algebraMap K (AlgebraAt U)).mapMatrix U) Y = 0)
    (t : ∀ i : Entry 4, cls U (F (X i)) = Y i.1 i.2) {p : Place.polys K}
    (h : p ∈ PrimeFiber.ideal U) : F p ∈ PrimeFiber.ideal U := by
  let f := ((cls U).comp F).toRingHom
  have a : f.mapMatrix (constMat U) = (algebraMap K (AlgebraAt U)).mapMatrix U :=
    Matrix.ext fun i j => ((cls U).comp F).commutes _
  have b : f.mapMatrix (PrimeFiber.generic 4 K) = Y := Matrix.ext fun i j => t (i,j)
  have z : PrimeFiber.ideal U ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker]
    change f.mapMatrix (eqs (constMat U) (PrimeFiber.generic 4 K)) i.1 i.2 = 0
    rw [eqs_map,a,b,e]; rfl
  exact Ideal.Quotient.eq_zero_iff_mem.mp (show cls U (F p) = 0 from z h)

theorem tr_stable (two : IsUnit (2:K)) {p : Place.polys K}
    (h : p ∈ PrimeFiber.ideal (data x)) : Place.tr K p ∈ PrimeFiber.ideal (data x) := by
  let U := data x
  have u : IsUnit (2:AlgebraAt U) := by
    simpa only [map_ofNat] using two.map (algebraMap K (AlgebraAt U))
  have e := transpose_equations u (point U)
  have a : ((algebraMap K (AlgebraAt U)).mapMatrix U)ᵀ =
      (algebraMap K (AlgebraAt U)).mapMatrix U :=
    congrArg (algebraMap K (AlgebraAt U)).mapMatrix (symmetric x)
  rw [a] at e
  exact stable _ e (fun i => by rw [Place.tr,aeval_X]; rfl) h

theorem flip_stable {p : Place.polys K} (h : p ∈ PrimeFiber.ideal (data x)) :
    Place.flip (firstSign K) p ∈ PrimeFiber.ideal (data x) := by
  let U := data x
  have e : eqs ((algebraMap K (AlgebraAt U)).mapMatrix U) (signed (matrix U)) = 0 := by
    have a := point (data x)
    unfold U
    rw [map_data] at a ⊢
    exact signed_point a
  have k (i : I) : cls U (C (firstSign K i)) = firstSign (AlgebraAt U) i := by
    unfold firstSign; split <;> simp
  apply stable _ e _ h
  intro i
  rw [Place.flip,aeval_X,map_mul,map_mul,k,k,signed,mul_diagonal,diagonal_mul]
  rfl

theorem mirror_stable {p : Place.polys K} (h : p ∈ PrimeFiber.ideal (data x)) :
    Place.flip (parity K) p ∈ PrimeFiber.ideal (data x) := by
  let U := data x
  have e : eqs ((algebraMap K (AlgebraAt U)).mapMatrix U) (mirror (matrix U)) = 0 := by
    have a := point (data x)
    unfold U
    rw [map_data] at a ⊢
    exact mirror_point a
  have k (i : I) : cls U (C (parity K i)) = parity (AlgebraAt U) i := by
    cases i <;> simp [parity]
  apply stable _ e _ h
  intro i
  rw [Place.flip,aeval_X,map_mul,map_mul,k,k,mirror,mul_diagonal,diagonal_mul]
  rfl

theorem cut_stable (two : IsUnit (2:K)) {p : Place.polys K}
    (h : p ∈ PrimeFiber.ideal (data x)) : Place.cut K p ∈ PrimeFiber.ideal (data x) := by
  let I := PrimeFiber.ideal (data x)
  have k := I.sub_mem h (flip_stable h)
  have g := I.sub_mem k (tr_stable two k)
  exact I.sub_mem g (mirror_stable g)

#print axioms cut_stable

end SP03.SymmetricCut.Compressed.Residue
end
