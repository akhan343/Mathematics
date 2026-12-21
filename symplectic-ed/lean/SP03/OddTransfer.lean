module
public import SP03.OddAll

/-! A rank certificate by lifting dependencies from a smaller matrix. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


namespace Syzygy
variable {R K F : Type} [CommRing R] [Field K] [Field F]
variable {I J L N : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype N]

theorem special_le (f : R →+* K) (hf : Function.Injective f) (g : R →+* F)
    (A : Matrix I J R) : (A.map g).rank ≤ (A.map f).rank := by
  obtain ⟨i,j,e⟩ := le_rank_iff_exists_det_submatrix_ne_zero.mp (le_refl (A.map g).rank)
  apply le_rank_iff_exists_det_submatrix_ne_zero.mpr
  refine ⟨i,j,?_⟩
  change (f.mapMatrix (A.submatrix i j)).det ≠ 0
  change (g.mapMatrix (A.submatrix i j)).det ≠ 0 at e
  rw [← RingHom.map_det] at e ⊢
  exact (map_ne_zero_iff f hf).mpr fun h => e (by rw [h,map_zero])

omit [Fintype J] [Fintype L] in
theorem stacked (B : Matrix L N K) (C : Matrix J N K) :
    (fromRows B C).rank = B.rank +
      finrank K (B.mulVecLin.ker.map C.mulVecLin) := by
  let V := B.mulVecLin.ker
  let p := C.mulVecLin.comp V.subtype
  have r : p.range = V.map C.mulVecLin := by
    rw [show p=C.mulVecLin.comp V.subtype from rfl,LinearMap.range_comp,Submodule.range_subtype]
  have k (x : N → K) : x ∈ (fromRows B C).mulVecLin.ker ↔
      x ∈ V ∧ C.mulVecLin x=0 := by
    change fromRows B C *ᵥ x=0 ↔ B *ᵥ x=0 ∧ C *ᵥ x=0
    rw [fromRows_mulVec]
    exact ⟨fun h => ⟨_root_.funext fun i => congrFun h (.inl i),
      _root_.funext fun i => congrFun h (.inr i)⟩,fun ⟨a,b⟩ =>
      _root_.funext fun i => by cases i <;> simp [a,b]⟩
  let e : p.ker ≃ₗ[K] (fromRows B C).mulVecLin.ker := {
    toFun x := ⟨x.val.val, (k _).mpr ⟨x.val.property,x.property⟩⟩
    invFun x := ⟨⟨x.val,((k x.val).mp x.property).1⟩,((k x.val).mp x.property).2⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have a := p.finrank_range_add_finrank_ker
  rw [r,e.finrank_eq] at a
  have b := B.mulVecLin.finrank_range_add_finrank_ker
  have c := (fromRows B C).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin] at b c
  change finrank K (B.mulVecLin.ker.map C.mulVecLin) + _ = finrank K B.mulVecLin.ker at a
  omega

omit [Fintype I] [Fintype L] in
theorem bound (A : Matrix I J K) (B : Matrix L N K) (C : Matrix J N K)
    (h : ∀ x : N → K, B *ᵥ x=0 → A *ᵥ (C *ᵥ x)=0) :
    A.rank + (fromRows B C).rank ≤ Fintype.card J + B.rank := by
  have v : B.mulVecLin.ker.map C.mulVecLin ≤ A.mulVecLin.ker := by
    rintro _ ⟨x,t,rfl⟩
    exact h x t
  have s := Submodule.finrank_mono v
  have t := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_pi] at t
  rw [stacked]; omega

theorem certify (f : R →+* K) (hf : Function.Injective f) (g : R →+* F)
    (A : Matrix I J R) (B : Matrix L N R) (C : Matrix J N R)
    (h : ∀ x : N → K, B.map f *ᵥ x=0 → A.map f *ᵥ (C.map f *ᵥ x)=0)
    {r k : ℕ} (n : Fintype.card J=r+k)
    (l : r ≤ (A.map g).rank) (b : (B.map f).rank=(B.map g).rank)
    (c : k ≤ finrank F ((B.map g).mulVecLin.ker.map (C.map g).mulVecLin)) :
    (A.map f).rank=r := by
  have lo := l.trans (special_le f hf g A)
  have up := bound (A.map f) (B.map f) (C.map f) h
  have t := special_le f hf g (fromRows B C)
  have e {S : Type} (v : R → S) :
      (fromRows B C).map v=fromRows (B.map v) (C.map v) := by
    ext i j; cases i <;> rfl
  rw [e,e,stacked (B.map g)] at t
  omega

/-- Numerical parameters only. The two ranks and the independent lifts are
external matrix checks, here supplied as explicit hypotheses. -/
theorem second (f : R →+* K) (hf : Function.Injective f) (g : R →+* F)
    (A : Matrix I J R) (B : Matrix L N R) (C : Matrix J N R)
    (h : ∀ x : N → K, B.map f *ᵥ x=0 → A.map f *ᵥ (C.map f *ᵥ x)=0)
    (n : Fintype.card J=67224)
    (l : 62714 ≤ (A.map g).rank) (b : (B.map f).rank=(B.map g).rank)
    (c : 4510 ≤ finrank F ((B.map g).mulVecLin.ker.map (C.map g).mulVecLin)) :
    (A.map f).rank=62714 :=
  certify f hf g A B C h n l b c

end Syzygy

end SP03.Odd
