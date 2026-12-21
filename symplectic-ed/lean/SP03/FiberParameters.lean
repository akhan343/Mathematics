module
public import SP03.FiberSyzygy

/-! Univariate monic relations in distinct coordinates give a regular sequence, including in a nonreduced quotient. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
namespace Pole
namespace Koszul
variable {ι R : Type} [CommRing R] {T B : List ι → R}


open MvPolynomial PrimeFiber

variable {σ : Type} {K : Type} [Field K]
def coord (p : σ → Polynomial K) (j : σ) : MvPolynomial σ K := Polynomial.aeval (X j) (p j)

theorem monic_cancel {p : σ → Polynomial K} {s : Set σ} {i : σ}
    (a : (p i).Monic) (u : i∉s) (y : MvPolynomial σ K)
    (h : coord p i*y∈Ideal.span (coord p '' s)) : y∈Ideal.span (coord p '' s) := by
  classical
  let J := Ideal.span (coord p '' s)
  let Q := MvPolynomial σ K ⧸ J
  let f := Ideal.Quotient.mkₐ K J
  let C' : Q →ₐ[K] Polynomial Q := Polynomial.CAlgHom
  let v : σ → Polynomial Q := fun j => if j=i then Polynomial.X else C' (f (X j))
  let g := MvPolynomial.aeval (R:=K) v
  have e (j) : g (X j)=v j := aeval_X _ _
  have z : J≤RingHom.ker g := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,t,rfl⟩
    have b : j≠i := by rintro rfl; contradiction
    have k : f (coord p j)=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,t,rfl⟩)
    unfold coord at k
    change g (Polynomial.aeval (X j) (p j))=0
    rw [← Polynomial.aeval_algHom_apply,e,show v j=C' (f (X j)) from ite_eq_right b,
      Polynomial.aeval_algHom_apply,Polynomial.aeval_algHom_apply,k,map_zero]
  have w : g (Polynomial.aeval (X i) (p i)*y)=0 := z h
  rw [map_mul,← Polynomial.aeval_algHom_apply,e,show v i=Polynomial.X from ite_eq_left rfl,
    Polynomial.aeval_X_left_eq_map,(a.map _).mul_right_eq_zero_iff] at w
  let t : Polynomial Q →ₐ[K] Q := (Polynomial.aeval (R:=Q) (f (X i))).restrictScalars K
  have l : t.comp g=f := by
    ext j
    rw [AlgHom.comp_apply,e]
    by_cases b : j=i
    · subst j
      rw [show v i=Polynomial.X from ite_eq_left rfl]
      exact Polynomial.aeval_X _
    rw [show v j=C' (f (X j)) from ite_eq_right b]
    exact Polynomial.aeval_C _ _
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f y=0
  rw [← l,AlgHom.comp_apply,w,map_zero]

theorem chain_of_monic [Fintype σ] {p : σ → Polynomial K} {g : σ → MvPolynomial σ K}
    (a : ∀ i, (p i).Monic) (h : ∀ i, coord p i ∈ Ideal.span (Set.range g)) :
    Chain g ⊥ (Fintype.card σ) := by
  classical
  have aux (l : Finset σ) (s : Set σ) (t : ∀ i ∈ l, i ∉ s) :
      Chain g (Ideal.span (coord p '' s)) l.card := by
    induction l using Finset.induction_on generalizing s with
    | empty => exact True.intro
    | insert i l b ih =>
      rw [Finset.card_insert_of_notMem b]
      refine ⟨_,h i,monic_cancel (a i) (t i (by simp)),?_⟩
      have q := ih (insert i s) (by
        intro j v w
        rcases w with rfl|w
        · contradiction
        exact t j (by simp [v]) w)
      rw [Set.image_insert_eq,Ideal.span_insert,sup_comm] at q
      exact q
  simpa using aux Finset.univ ∅ (by simp)


theorem finite_syzygy {m : ℕ} {D : ComplexMat m} (h : Finite {Y // critical D Y})
    (x : Entry m → PrimeFiber.Pol m ℂ) (v : ∑ i, PrimeFiber.equations D i*x i=0) :
    ∃ B : Entry m → Entry m → PrimeFiber.Pol m ℂ,
      (∀ i j,B i j= -B j i) ∧ ∀ i,x i=∑ j,PrimeFiber.equations D j*B i j := by
  choose p a b using monic_coordinate h
  have e : (C (1/2:ℂ) : PrimeFiber.Pol m ℂ)+C (1/2:ℂ)=1 := by rw [← map_add]; norm_num
  exact syzygies _ e (chain_of_monic (p:=p) a b) x v

end Koszul

end Pole

end SP03.Series.Gauge.Plane
end

