module
public import SP03.EscapeCeilInventory
public import SP03.ConeCriterion

/-! Separating the diagonal rank, the eight equal conic terms and the
remaining poles. Four projected systems suffice on the base conic if
the pole orders and their ramification are as predicted. -/
@[expose] public section
noncomputable section
namespace SP03.Series.EscapeCeil
open Matrix Gauge.Plane.Pole DiagPhase DiagPhase.FlowPole DiagonalLoss
open Triple.Census Module
open Triple.FourSplit hiding M
set_option maxHeartbeats 1300000

variable {d : I → ℂ} {V : M} {s k : ℕ}

theorem outside_zero (a : AlgebraicIndependent ℚ d) (b : PoleVariation.ConicPoles d) (V : M) :
    Nat.card (Outside d V) = 0 := by
  have : IsEmpty (Outside d V) := by
    constructor
    intro x
    have v : x.val.val.val ≠ 0 := fun z => x.val.property (by rw [z]; exact Jet.low_zero _)
    obtain ⟨q,l,n⟩ := Series.leading v
    have k : q < 0 := lt_of_not_ge fun p => x.val.property (l.mono p)
    have g := b (input_reduction d (mono_low 1 V) one_pos) x.val.val.property k l n
    obtain ⟨p,j⟩ := (shapes a g.1).mp g
    exact x.property ⟨p,q,trivial,k,l,n,j⟩
  exact Nat.card_of_isEmpty

/-- An additive decomposition into nonnegative errors in the three counts. -/
theorem degree_residual (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (f : Finite (Fiber d)) :
    edDegree 4 = 31392 + 32 * (finrank ℂ (mirrorMinus d) - 750) +
      8 * (Nat.card (Local d V) - 52) + Nat.card (Outside d V) := by
  have c := Diagonal.degree_of_positive a ((Diagonal.finite_iff_positive a).mp f)
  have b := PolynomialArc.sector a f
  have l := local_lower a h
  obtain ⟨g⟩ := complex_model
  have k := independent_input g (mono_low 1 V) (by rw [part_mono]; exact h.joint a)
  have t : loss d = Nat.card (Esc (ray d V)) :=
    loss_eq_poles f (input_reduction d (mono_low 1 V) one_pos) k
  rw [t,split a h] at c
  omega

theorem exact_iff (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (f : Finite (Fiber d)) :
    GenericCount 4 31392 ↔ finrank ℂ (mirrorMinus d) ≤ 750 ∧
      Nat.card (Local d V) ≤ 52 ∧ Nat.card (Outside d V) = 0 := by
  rw [generic_iff_degree]
  have y := degree_residual a h f
  omega

namespace Grid

def width (s k : ℕ) := (s + 3*k + 1) / 2
def length (s k : ℕ) := s + 3*k + width s k

theorem standard_size (h : 0<s) (g : 0<k) : Size s k (width s k) (length s k) :=
  ⟨h,g,by unfold width; omega,le_rfl⟩

/-- A finite family of support tests, using the coefficient orders of
the specialized distance eliminant as a bound on pole depth. -/
def Classification (d : I → ℂ) (V : M) (C : ℕ) :=
  ∀ s k : ℕ, 0<s → s≤536867040 → 0<k → k≤(1+C)*s →
    ∀ B : Fin (width s k) → M, Feasible d V s k (length s k) B →
      Primitive s k B → Expected s k

private theorem compare_rate {X : HF} {m n : ℕ}
    (h : 0<s) (l : 0<m) (u : Good d V s k X) (v : Good d V m n X)
    (r : ∀ y : ℕ, 0<y → y<s → ¬lattice y X) : s ≤ m ∧ k*m = n*s := by
  have eq : pole s k = pole m n := le_antisymm
    (le_of_not_gt fun g => v.2.2.1 (low_iff.mp u.2.1 _ g))
    (le_of_not_gt fun g => u.2.2.1 (low_iff.mp v.2.1 _ g))
  refine ⟨le_of_not_gt fun y => r _ l y v.2.2.2.2,?_⟩
  rw [pole,pole,step,step,← div_eq_mul_inv,← div_eq_mul_inv,
    div_eq_div_iff (by exact_mod_cast h.ne') (by exact_mod_cast l.ne'),
    neg_mul,neg_mul,neg_inj] at eq
  exact_mod_cast eq

theorem classification_iff (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    {φ : DataField 4 →+* F} (bφ : OnRay d V φ) :
    Classification d V (cost (distance φ)) ↔ Covered d V := by
  constructor
  · intro b X c u
    obtain ⟨q,_,t,l,n,w⟩ := u
    let x : Local d V :=
      ⟨⟨⟨X,c⟩,fun y => n (low_iff.mp y _ t)⟩,q,trivial,t,l,n,w⟩
    obtain ⟨s,j,g,r⟩ := least_period a h x
    have y : lattice s X := (r s).mpr dvd_rfl
    obtain ⟨k,f,rfl⟩ := pole_exists j t n y
    have e : Good d V s k X := ⟨c,l,n,w,y⟩
    have z := standard_size j f
    have v := (feasible_iff (h.joint a) z _).mpr ⟨X,e,rfl⟩
    have p := (primitive_iff (h.joint a) z e).mpr
      (fun m i j u => (not_le_of_gt j) (Nat.le_of_dvd i ((r m).mp u)))
    rcases b s k j (g.trans (local_cap a h)) f (depth_bound (h.joint a) bφ j f e) _ v p with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  intro c s k j _ f _ B e p
  have z := standard_size j f
  obtain ⟨X,y,rfl⟩ := (feasible_iff (h.joint a) z B).mp e
  have r := (primitive_iff (h.joint a) z y).mp p
  have u : Carry d base allOrders X :=
    ⟨pole s k,trivial,pole_neg j f,y.2.1,y.2.2.1,y.2.2.2.1⟩
  unfold Expected
  rcases c X y.1 u with v|v|v|v <;>
    obtain ⟨_,_⟩ := compare_rate j (by decide) y v r <;> omega

/-- Each bound counts possible prefixes, eliminating the remaining unknowns. -/
def Bounds (d : I → ℂ) (V : M) :=
  Nat.card {B : Fin 2 → M // Feasible d V 1 1 6 B} ≤ 2 ∧
  Nat.card {B : Fin 3 → M // Feasible d V 3 1 9 B} ≤ 18 ∧
  Nat.card {B : Fin 3 → M // Feasible d V 2 1 8 B} ≤ 16 ∧
  Nat.card {B : Fin 7 → M // Feasible d V 4 3 20 B} ≤ 16

abbrev Layer (d : I → ℂ) (V : M) (s k : ℕ) := {X // Good d V s k X}

theorem layer_finite (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (u : 0<s) (v : 0<k) :
    Finite (Layer d V s k) := by
  let := esc_finite a h
  let g : Layer d V s k → Esc (ray d V) := fun x =>
    ⟨⟨x.val,x.property.1⟩,fun l => x.property.2.2.1 (low_iff.mp l _ (pole_neg u v))⟩
  exact Finite.of_injective g fun _ _ e =>
    Subtype.ext (congrArg (fun z => z.val.val) e)

theorem local_upper (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (c : Covered d V) (b : Bounds d V) : Nat.card (Local d V) ≤ 52 := by
  let := layer_finite a h sizes.1.period sizes.1.depth
  let := layer_finite a h sizes.2.1.period sizes.2.1.depth
  let := layer_finite a h sizes.2.2.1.period sizes.2.2.1.depth
  let := layer_finite a h sizes.2.2.2.period sizes.2.2.2.depth
  let T := Layer d V 1 1 ⊕ Layer d V 3 1 ⊕ Layer d V 2 1 ⊕ Layer d V 4 3
  let g : T → HF :=
    Sum.elim Subtype.val (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val))
  have r (x : Local d V) : ∃ y : T, g y = x.val.val.val := by
    rcases c x.val.val.val x.val.val.property x.property with p|p|p|p
    · exact ⟨.inl ⟨_,p⟩,rfl⟩
    · exact ⟨.inr (.inl ⟨_,p⟩),rfl⟩
    · exact ⟨.inr (.inr (.inl ⟨_,p⟩)),rfl⟩
    exact ⟨.inr (.inr (.inr ⟨_,p⟩)),rfl⟩
  choose y t using r
  have f : Function.Injective y := fun x z e =>
    Subtype.ext (Subtype.ext (Subtype.ext ((t x).symm.trans ((congrArg g e).trans (t z)))))
  have w := Nat.card_le_card_of_injective y f
  unfold T Layer at w
  rw [Nat.card_sum,Nat.card_sum,Nat.card_sum,
    exact_count (h.joint a) sizes.1,exact_count (h.joint a) sizes.2.1,
    exact_count (h.joint a) sizes.2.2.1,exact_count (h.joint a) sizes.2.2.2] at w
  obtain ⟨_,_,_,_⟩ := b
  omega

theorem bounds_of_local (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (u : Nat.card (Local d V) ≤ 52) : Bounds d V := by
  have c := test_upper a h u sizes.1
  have e := test_upper a h u sizes.2.1
  have v := test_upper a h u sizes.2.2.1
  have w := test_upper a h u sizes.2.2.2
  obtain ⟨_,_,_,_⟩ := numbers
  unfold Bounds
  omega

/-- The projected bounds and the exclusions of all other primitive pairs
are necessary as well as sufficient. No diagonal finiteness is needed. -/
theorem local_iff_tests (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    {φ : DataField 4 →+* F} (bφ : OnRay d V φ) :
    Nat.card (Local d V) ≤ 52 ↔
      Classification d V (cost (distance φ)) ∧ Bounds d V :=
  ⟨fun u => ⟨(classification_iff a h bφ).mpr (covered_of_bound a h u),bounds_of_local a h u⟩,
    fun v => local_upper a h ((classification_iff a h bφ).mp v.1) v.2⟩

theorem degree_iff_tests (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (f : Finite (Fiber d))
    {φ : DataField 4 →+* F} (bφ : OnRay d V φ) :
    GenericCount 4 31392 ↔ finrank ℂ (mirrorMinus d) ≤ 750 ∧
      (Classification d V (cost (distance φ)) ∧ Bounds d V) ∧ Nat.card (Outside d V) = 0 := by
  rw [exact_iff a h f,local_iff_tests a h bφ]

theorem from_tests (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (f : Finite (Fiber d))
    (r : finrank ℂ (mirrorMinus d) ≤ 750) (p : PoleVariation.ConicPoles d)
    {φ : DataField 4 →+* F} (bφ : OnRay d V φ)
    (c : Classification d V (cost (distance φ))) (b : Bounds d V) : GenericCount 4 31392 :=
  (degree_iff_tests a h f bφ).mpr ⟨r,⟨c,b⟩,outside_zero a p V⟩

end Grid

#print axioms outside_zero
#print axioms degree_residual
#print axioms exact_iff
#print axioms Grid.classification_iff
#print axioms Grid.local_upper
#print axioms Grid.local_iff_tests
#print axioms Grid.degree_iff_tests
#print axioms Grid.from_tests

end SP03.Series.EscapeCeil
end
