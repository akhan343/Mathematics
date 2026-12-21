module
public import SP03.SmallChart

/-! Multiplicity of a pole value. A repeated transcendental root must fail
the chart test at every available coordinate. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Ray Polynomial
open scoped Polynomial.Bivariate
variable {m : ℕ} {U Z : ComplexMat m} {P : ℂ[X][Y]} {c : ℂ} {i j : Idx m}

def price {U : ComplexMat m} (x : Entire U) :=
  (value (scale (datum U)) x.val).coeff 0

theorem equal_price (a : AlgebraicIndependent ℚ (flat U)) (x : Escaping U)
    (r : Rigid U Z i j) (z : Z i j=1)
    (h : headPole x=c • Z) (n : c≠0) (y : Entire U) (v : price y = price x.val) :
    y=x.val := by
  have k : low 1 (scale (datum U)) := by rw [scale,shrinking_data]; exact mono_low _ _
  have t : part (-1) y.val = part (-1) x.val.val :=
    same_residue_matrix y.property x.val.property k (by norm_num)
      (by rwa [scale,shrinking_data,part_mono]) v
  have o : ¬low 0 y.val := fun l =>
    (pole_spec a x).2 (t.symm.trans (low_iff.mp l _ (by norm_num)))
  have g : headPole (⟨y,o⟩ : Escaping U)=c • Z :=
    (congrArg flipJ t).trans h
  exact congrArg Subtype.val (one_per_line a _ _ r z g n h n)

theorem simple_pole (a : AlgebraicIndependent ℚ (flat U)) (b : Realizes U P)
    (x : Escaping U) (r : Rigid U Z i j) (z : Z i j=1)
    (h : headPole x=c • Z) (n : c≠0) :
    rootMultiplicity (price x.val) (P.map (evalRingHom 0)) = 1 := by
  obtain ⟨v,t⟩ := at_zero a b
  rw [t,mult_product]
  let A := {k // price (v k) = price x.val}
  let p : A := ⟨v.symm x.val,by rw [v.apply_symm_apply]⟩
  have eq (k : A) : k=p := by
    apply Subtype.ext
    exact v.injective ((equal_price a x r z h n _ k.property).trans (v.apply_symm_apply _).symm)
  let e : A ≃ Fin 1 := ⟨fun _ => 0,fun _ => p,fun k => (eq k).symm,
      fun _ => Subsingleton.elim _ _⟩
  exact (Nat.card_congr e).trans (Nat.card_fin _)

theorem nonrigid_of_multiple (a : AlgebraicIndependent ℚ (flat U)) (b : Realizes U P)
    {w : ℂ} (t : ¬IsAlgebraic ℚ w) (p : 1 < rootMultiplicity w (P.map (evalRingHom 0))) :
    ∃ x : Escaping U, price x.val=w ∧ ∀ i j Z c, Z i j=1 →
      headPole x=c • Z → c≠(0:ℂ) → ¬Rigid U Z i j := by
  obtain ⟨v,k⟩ := at_zero a b
  have h := p
  rw [k,mult_product] at h
  obtain ⟨⟨u,q⟩⟩ := Nat.card_pos_iff.mp (Nat.zero_lt_one.trans h) |>.1
  have g : ¬low 0 (v u).val := by
    have d : low 1 (scale (datum U)) := by rw [scale,shrinking_data]; exact mono_low _ _
    intro l
    apply t
    rw [← q]
    exact (bounded_iff (v u).property d (by norm_num)
      (by rwa [scale,shrinking_data,part_mono])).mp l
  let x : Escaping U := ⟨v u,g⟩
  refine ⟨x,q,?_⟩
  intro i j Z c z e n r
  have f := simple_pole a b x r z e n
  rw [show price x.val=w from q] at f
  exact (ne_of_gt p) f
end SP03.Series.Small
end
