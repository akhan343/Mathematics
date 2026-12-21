module
public import SP03.RootGradient

/-! No factorization or unknown coordinate tuple is needed to check
a proposed distance polynomial for the original group. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m d : ℕ} {U Z : ComplexMat m} {p : Polynomial (DataField m)}

def coordinates (p : Polynomial (DataField m)) (i : Entry m) : AdjoinRoot p :=
  AdjoinRoot.of p (dataVar m i) + AdjoinRoot.mk p (partT i p) *
    Ring.inverse (2 * AdjoinRoot.mk p (derivative p))

theorem coordinates_lift (a : AlgebraicIndependent ℚ (flat U))
    (φ : DataField m →+* ℂ) (g : ∀ i, φ (dataVar m i)=flat U i)
    (c : HasEnvelope U Z) (k : Fact (Irreducible p))
    (e : p.eval₂ φ (value U Z)=0) (i : Entry m) :
    AdjoinRoot.lift φ _ e (coordinates p i) = flat Z i := by
  let := k
  rw [coordinates,Ring.inverse_eq_inv,map_add,map_mul,map_inv₀,map_mul,map_ofNat,
    AdjoinRoot.lift_of,AdjoinRoot.lift_mk,AdjoinRoot.lift_mk,← div_eq_mul_inv]
  exact (recovery_entry a φ g c k.out.separable e i).symm

theorem lift_substitution {σ : Type} (φ : DataField m →+* ℂ) {t : ℂ}
    (e : p.eval₂ φ t=0) (x : σ → AdjoinRoot p) (y : σ → ℂ)
    (u : ∀ i, AdjoinRoot.lift φ _ e (x i)=y i)
    (b : MvPolynomial σ (DataField m)) :
    AdjoinRoot.lift φ _ e (MvPolynomial.aeval x b) =
      MvPolynomial.eval y (MvPolynomial.map φ b) := by
  induction b using MvPolynomial.induction_on with
  | C v =>
    rw [MvPolynomial.aeval_C,MvPolynomial.map_C,MvPolynomial.eval_C]
    exact AdjoinRoot.lift_of e
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | mul_X a i ha =>
    rw [map_mul,map_mul,map_mul,map_mul,ha,MvPolynomial.aeval_X,MvPolynomial.map_X,
      MvPolynomial.eval_X,u]

def GroupCheck (p : Polynomial (DataField m)) : Prop :=
  0 < p.natDegree ∧
  (∀ i, MvPolynomial.aeval (coordinates p) (symbolicEquations m i)=0) ∧
  MvPolynomial.aeval (coordinates p) (distancePoly m)=AdjoinRoot.root p

theorem group_sound (h : GroupCheck p) : GenericCount m p.natDegree := by
  choose x hx using fun i => AdjoinRoot.mk_surjective (coordinates p i)
  refine reconstruction_exact h.1 ⟨x,?_,?_⟩
  · unfold modEval
    simp only [hx]
    exact h.2.1
  · unfold modEval
    simp only [hx]
    exact h.2.2

theorem group_complete (m : ℕ) : GroupCheck (distanceEliminant m) := by
  obtain ⟨U,a,_⟩ := witnesses m
  obtain ⟨φ,g⟩ := embed_data a
  let p := distanceEliminant m
  let i : Fact (Irreducible p) := ⟨eliminant_irreducible m⟩
  obtain ⟨b⟩ := independent_count a
  obtain ⟨Z,c⟩ := b.symm ⟨0,by rw [← eliminant_degree]; exact i.out.natDegree_pos⟩
  have z : critical U Z := c
  have e : p.eval₂ φ (value U Z)=0 := by
    rw [← eval_map]
    exact value_root φ g z (eliminant_identity m)
  have l := lift_substitution φ e (coordinates p) (flat Z)
    (coordinates_lift a φ g (fun D j => value_partial z D j.1 j.2) i e)
  have inj := (AdjoinRoot.lift φ _ e).injective
  change GroupCheck p
  refine ⟨i.out.natDegree_pos,fun j => inj ?_,inj ?_⟩
  · rw [map_zero,l]
    exact specialize_zero φ g z j
  · rw [AdjoinRoot.lift_root,l]
    exact specialize_distance φ g Z

theorem group_scalar (m d : ℕ) :
    GenericCount m d ↔ ∃ p : Polynomial (DataField m), p.natDegree=d ∧ GroupCheck p := by
  constructor
  · exact fun c => ⟨_,(eliminant_degree m).trans (generic_iff_degree.mp c),group_complete m⟩
  · rintro ⟨p,rfl,h⟩
    exact group_sound h

end SP03.Series
end
