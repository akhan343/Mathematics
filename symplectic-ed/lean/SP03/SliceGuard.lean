module
public import SP03.GaugeBound
public import SP03.OrdinarySpectrum

/-! Spectral coordinates on the nonzero part of a limiting Gram product. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]
variable {U Z : ComplexMat m} {A B : Thin m r}

open Module
open Polynomial in
theorem many_eigenvalues (T : Module.End ℂ (Fin r → ℂ)) (h : T.charpoly.Separable) :
    Fintype.card T.Eigenvalues = finrank ℂ (Fin r → ℂ) := by
  classical
  have i : ∀ z : ℂ, T.HasEigenvalue z ↔ z ∈ T.charpoly.roots.toFinset := by
    intro z
    rw [T.hasEigenvalue_iff_isRoot_charpoly,Multiset.mem_toFinset,
      mem_roots T.charpoly_monic.ne_zero]
  let e : T.Eigenvalues ≃ ↥T.charpoly.roots.toFinset := Equiv.subtypeEquivRight i
  rw [Fintype.card_congr e,Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots h),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,T.charpoly_natDegree]

theorem spectral_basis {G : Sq r ℂ} (h : G.charpoly.Separable) :
    ∃ (R : Sq r ℂ) (d : Fin r → ℂ),
      IsUnit R.det ∧ Function.Injective d ∧ G*R = R*diagonal d := by
  let T : Module.End ℂ (Fin r → ℂ) := G.mulVecLin
  have s : T.charpoly.Separable := by rwa [show T = G.mulVecLin from rfl,charpoly_mulVecLin]
  have c := many_eigenvalues T s
  obtain ⟨b,k⟩ := T.exists_eigenbasis_of_card_eigenvalues_eq_finrank c
  rw [finrank_fintype_fun_eq_card] at c
  let e : Fin r ≃ T.Eigenvalues := Fintype.equivOfCardEq c.symm
  let R : Sq r ℂ := of fun i j => b (e j) i
  let d : Fin r → ℂ := fun i => (e i).val
  refine ⟨R,d,?_,fun i j eq => e.injective (Subtype.ext eq),?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit,mulVec_injective_iff]
    exact b.linearIndependent.comp e e.injective
  · ext i j
    rw [Matrix.mul_diagonal,mul_comm]
    exact congrFun (k (e j)).apply_eq_smul i


def test (G : Sq r R) : R := G.det * G.charpoly.discr

theorem test_map {R' : Type} [CommRing R'] (f : R →+* R') (G : Sq r R) :
    f (test G) = test (G.map f) := by
  rw [test,map_mul,RingHom.map_det,← G.charpoly_monic.discr_map,← Matrix.charpoly_map]
  rfl

theorem test_iff (G : Sq r ℂ) : test G ≠ 0 ↔ IsUnit G.det ∧ G.charpoly.Separable := by
  have e := Polynomial.separable_map_iff_map_discr_ne_zero G.charpoly (RingHom.id ℂ)
    (by simp [G.charpoly_monic.leadingCoeff])
  simpa [test,mul_ne_zero_iff,isUnit_iff_ne_zero] using
    and_congr_right (a := G.det ≠ 0) (fun _ => e.symm)

def guardPoly (h : r ≤ m) (Z : Mat m R) : R :=
  let E := incl h R
  let C := Eᵀ * Z * E
  let A := Z * E * C.adjugate
  let B := Zᵀ * E
  test (Bᵀ * B * (Aᵀ * A))

theorem guard_map {R' : Type} [CommRing R'] (f : R →+* R') (h : r ≤ m) (Z : Mat m R) :
    f (guardPoly h Z) = guardPoly h (Z.map f) := by
  have u : (incl h R).map f = incl h R' := by
    ext
    simp [incl,apply_ite f]
  have q (C : Sq r R) : C.adjugate.map f=(C.map f).adjugate := f.map_adjugate C
  simp only [guardPoly,test_map,Matrix.map_mul,Matrix.transpose_map,u,q]

theorem of_chart {h : r ≤ m} (x : Chart (incl h ℂ) Z A B) :
    guardPoly h Z = test (((Bᵀ * incl h ℂ).det ^ 2) • (Bᵀ*B*(Aᵀ*A))) := by
  have l := x.left
  have b := x.right
  rw [first,x.corner] at l
  unfold second at b
  unfold guardPoly
  dsimp only
  rw [x.corner,adj _ x.reg,Matrix.mul_smul,l,b]
  simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]

theorem example_good (h : r ≤ m) :
    ∃ Y : ComplexMat m, central Y Y ∧ Y.rank = r ∧ guardPoly h Y ≠ 0 := by
  let E := incl h ℂ
  let d : Fin r → ℕ := fun i => i.val + 1
  let D := diagonal (fun i => (d i : ℂ))
  have u : Eᵀ*E = 1 := orth h
  have n : IsUnit D.det := by
    rw [det_diagonal,isUnit_iff_ne_zero,Finset.prod_ne_zero_iff]
    exact fun i _ => by exact_mod_cast (Nat.succ_pos i.val).ne'
  have b : (E*D)ᵀ*incl h ℂ = D := by
    rw [transpose_mul,Matrix.mul_assoc,show Eᵀ*incl h ℂ=1 from u,Matrix.mul_one,diagonal_transpose]
  let Y := E*(E*D)ᵀ
  have x : Chart (incl h ℂ) Y E (E*D) := ⟨rfl,u,by rwa [b]⟩
  have x₀ : Chart (incl h ℂ) (reference h ℂ) E E :=
    ⟨(projection h).symm,u,by rw [show Eᵀ*incl h ℂ=1 from u,det_one]; exact isUnit_one⟩
  have a := (x₀.normal (reference_central h)).1
  refine ⟨Y,central_of x.prod a ?_ (S:=0) (T:=0) (by simp) (by simp) (by simp) (by simp),
    x.rank,?_⟩
  · rw [transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (std m ℂ),
      ← Matrix.mul_assoc Eᵀ,← Matrix.mul_assoc Eᵀ,a,Matrix.zero_mul,Matrix.mul_zero]
  · rw [of_chart x,u,Matrix.mul_one,← Matrix.mul_assoc,b,test_iff]
    constructor
    · rw [Matrix.det_smul,det_mul]
      exact ((n.pow 2).pow _).mul (n.mul n)
    · unfold D
      rw [diagonal_mul_diagonal,← diagonal_smul,charpoly_diagonal,
        Polynomial.separable_prod_X_sub_C_iff]
      intro i j e
      have k : d i * d i = d j * d j := by
        have t : (d i:ℂ)*d i=(d j:ℂ)*d j :=
          mul_left_cancel₀ (pow_ne_zero 2 (isUnit_iff_ne_zero.mp n)) e
        exact_mod_cast t
      have w : d i = d j := by nlinarith
      exact Fin.ext (Nat.add_right_cancel w)

theorem generic_guard (h : r ≤ m) (a : AlgebraicIndependent ℚ (flat U))
    (c : central U Z) (e : Z.rank=r) : guardPoly h Z ≠ 0 := by
  obtain ⟨φ,g⟩ := embed_data a
  let W : Mat m (Probe m) := of fun i j => MvPolynomial.X (i,j)
  have t (ψ : DataField m →+* ℂ) (X : ComplexMat m) :
      readAt ψ X (guardPoly h W)=guardPoly h X := by
    rw [guard_map,show W.map (readAt ψ X)=X from Matrix.ext fun i j => read_var ψ X (i,j)]
  obtain ⟨Y,b,rk,ny⟩ := example_good h
  obtain ⟨P,Q,u,z,g₀,_,_,z₁,l⟩ := centre_path c b (e.trans rk.symm)
  have pol : PolyFn (fun x => guardPoly h (Q x)) := by
    choose N v using z
    refine ⟨guardPoly h (of N),fun x => ?_⟩
    have w : (of N).map (Polynomial.evalRingHom x)=Q x := Matrix.ext fun i j => v i j x
    exact (guard_map (Polynomial.evalRingHom x) h (of N)).trans (by rw [w])
  have n : guardPoly h (Q 1) ≠ 0 := by rwa [z₁]
  have ip : ∀ i, PolyFn fun x => flat (P x) i := fun i => u i.1 i.2
  obtain ⟨x,ax,nx⟩ := (independent_infinite ip (by rwa [g₀])).exists_notMem_finite
    (pol.finite_zero n)
  obtain ⟨ψ,d⟩ := embed_data ax
  intro w
  exact nx ((t ψ (Q x)).symm.trans (probe_vanishes a g c ((t φ Z).trans w)
    (l x).1 (l x).2.symm ψ d))

theorem generic_basis {h : r ≤ m} (a : AlgebraicIndependent ℚ (flat U))
    (c : central U Z) (x : Chart (incl h ℂ) Z A B) :
    ∃ (H : Sq r ℂ) (d : Fin r → ℂ), IsUnit H.det ∧ Function.Injective d ∧
      IsUnit (diagonal d).det ∧ IsUnit (Aᵀ*A).det ∧
      Bᵀ*B*(Aᵀ*A)*H=H*diagonal d := by
  have w := generic_guard h a c x.rank
  rw [of_chart x,test_iff] at w
  obtain ⟨H,e,t,i,b⟩ := spectral_basis w.2
  let s := (Bᵀ * incl h ℂ).det ^ 2
  have u : s ≠ 0 := isUnit_iff_ne_zero.mp (x.reg.pow _)
  let d := s⁻¹ • e
  have z : Bᵀ*B*(Aᵀ*A)*H=H*diagonal d := by
    rw [diagonal_smul,Matrix.mul_smul,← b,Matrix.smul_mul,inv_smul_smul₀ u]
  have k := w.1
  rw [Matrix.det_smul] at k
  have j := isUnit_of_mul_isUnit_right k
  have v := j.mul t
  rw [← det_mul,z,det_mul] at v
  rw [det_mul] at j
  exact ⟨H,d,t,fun _ _ eq => i (mul_left_cancel₀ (inv_ne_zero u) eq),
    isUnit_of_mul_isUnit_right v,isUnit_of_mul_isUnit_right j,z⟩

end SP03.Series.Gauge.Slice
end
