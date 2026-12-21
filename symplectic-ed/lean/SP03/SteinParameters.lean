module
public import SP03.SteinFiber
public import SP03.ConstantField

/-! Extending three blocks of independent entries by an invertible fourth block. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

open Cardinal
variable {σ τ : Type}

theorem extra [Finite σ] [Finite τ] {u : σ → ℂ} (a : AlgebraicIndependent ℚ u) :
    ∃ v : τ → ℂ, AlgebraicIndependent ℚ (Sum.elim v u) := by
  classical
  obtain ⟨s,sub,h⟩ := exists_isTranscendenceBasis_superset (A:=ℂ)
    (s:=Set.range u) (R:=ℚ) a.to_subtype_range
  have hC : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have hc := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ h mk_le_aleph0 hC
  have : Infinite s := aleph0_le_mk_iff.mp (hc ▸ hC.le)
  let f (i : σ) : s := ⟨u i,sub ⟨i,rfl⟩⟩
  let T := Set.univ \ Set.range f
  have : Infinite T := Set.infinite_coe_iff.mpr (Set.infinite_univ.sdiff (Set.finite_range f))
  obtain ⟨g⟩ : Nonempty (τ ↪ T) := show #τ ≤ #T from mk_le_aleph0.trans (aleph0_le_mk _)
  let k : τ ⊕ σ → s := Sum.elim (fun j => (g j).val) f
  have inj : Function.Injective k := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (g.injective (Subtype.ext e))
    · exact ((g i).property.2 ⟨j,e.symm⟩).elim
    · exact ((g j).property.2 ⟨i,e⟩).elim
    · exact congrArg Sum.inr (a.injective (congrArg Subtype.val e))
  refine ⟨fun j => (g j).val.val,?_⟩
  have eq : Sum.elim (fun j => (g j).val.val) u = (fun i : s => i.val) ∘ k :=
    funext fun i => by cases i <;> rfl
  rw [eq]
  exact h.1.comp k inj

theorem unit_of_independent {v : Cell m → ℂ} (a : AlgebraicIndependent ℚ v) :
    IsUnit (unvec v).det := by
  let M : Block m (MvPolynomial (Cell m) ℚ) := of fun i j => MvPolynomial.X (i,j)
  have e (w : Cell m → ℂ) : MvPolynomial.aeval w M.det=(unvec w).det := by
    let f := (MvPolynomial.aeval (R:=ℚ) w).toRingHom
    have t : f.mapMatrix M=unvec w := by
      ext i j
      exact MvPolynomial.aeval_X w (i,j)
    exact (f.map_det M).trans (congrArg Matrix.det t)
  rw [isUnit_iff_ne_zero,← e]
  intro z
  have k : M.det=0 := a (z.trans (map_zero _).symm)
  have n := e (vec 1)
  rw [k,map_zero,show unvec (vec (1:Sq m))=1 from rfl,det_one] at n
  exact zero_ne_one n

abbrev Triple (m : ℕ) := Cell m ⊕ Cell m ⊕ Cell m
def entries (b c d : Sq m) : Triple m → ℂ := Sum.elim (vec b) (Sum.elim (vec c) (vec d))
def Independent (b c d : Sq m) := AlgebraicIndependent ℚ (entries b c d)

def Vary (a b c d : Sq m) :=
  ∀ p q r s : Sq m, ∃ δ : Derivation ℚ ℂ ℂ, a.map δ=p ∧ b.map δ=q ∧ c.map δ=r ∧ d.map δ=s

theorem auxiliary {b c d : Sq m} (a : Independent b c d) :
    ∃ A : Sq m, IsUnit A.det ∧ Vary A b c d := by
  obtain ⟨v,h⟩ := extra (τ:=Cell m) a
  have w : AlgebraicIndependent ℚ v := h.comp Sum.inl Sum.inl_injective
  refine ⟨unvec v,unit_of_independent w,fun p q r s => ?_⟩
  obtain ⟨δ,t⟩ := independent_free h (Sum.elim (vec p) (entries q r s))
  exact ⟨δ,Matrix.ext fun i j => t (.inl (i,j)),Matrix.ext fun i j => t (.inr (.inl (i,j))),
    Matrix.ext fun i j => t (.inr (.inr (.inl (i,j)))),
    Matrix.ext fun i j => t (.inr (.inr (.inr (i,j))))⟩

end SP03.Stein
