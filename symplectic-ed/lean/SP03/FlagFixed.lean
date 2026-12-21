module
public import SP03.FlagTorus

/-! The fixed points of the simultaneous torus on the actual incidence of transverse Grassmannians are precisely the finite signed choices. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

open Module

def form (A : ComplexMat n) (x y : Space n) :=
  ∑ i, ∑ j, x i * A i j * y j

def nullPlane (A : ComplexMat n) (P Q : Plane n) :=
  ∀ x ∈ P, ∀ y ∈ Q, form A x y = 0

theorem form_single (A : ComplexMat n) (i j : Idx n) :
    form A (Pi.single i 1) (Pi.single j 1)=A i j := by
  simp [form,Pi.single_apply]

theorem null_coord (A : ComplexMat n) (s t : Finset (Idx n)) :
    nullPlane A (coord s) (coord t) ↔ nullOn A s t := by
  constructor
  · intro h i hi j hj
    rw [← form_single A i j]
    exact h _ ((coord_axis _ _).mpr hi) _ ((coord_axis _ _).mpr hj)
  · intro h x hx y hy
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases a : i ∈ s
    · by_cases b : j ∈ t
      · simp [h i a j b]
      · simp [hy j b]
    · simp [hx i a]

def scaleBoth (w x : Space n) : Space n := fun i => w i*x i

theorem form_preserved {A : ComplexMat n} (e : ∀ i j, A i j=0 ↔ j≠i.swap)
    {w : Space n} (h : Torus w) (x y : Space n) :
    form A (scaleBoth w x) (scaleBoth w y) = form A x y := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases g : j=i.swap
  · subst j
    simp only [scaleBoth]
    linear_combination x i * A i i.swap * y i.swap * h i
  · simp [(e i j).mpr g]

theorem invariant_forms {L R : Rect m n ℂ} {d} (v : Adapted U Z L R d)
    {w : Space n} (h : Torus w) (x y : Space n) :
    ∀ A ∈ [Lᵀ*std m ℂ*L, Rᵀ*std m ℂ*R, Lᵀ*(U-Z)*R],
      form A (scaleBoth w x) (scaleBoth w y) = form A x y := by
  rw [v.lgram,v.rgram,v.residual]
  intro A a
  apply form_preserved _ h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl|rfl
  · exact jd_zero v.simple
  · exact std_zero
  · intro i j; rw [Matrix.neg_apply,neg_eq_zero,jd_zero v.simple]

def fixedTest (U Z : ComplexMat m) (L R : Rect m n ℂ) (k : ℕ) (P Q : Plane n) : Prop :=
  stable P ∧ stable Q ∧ finrank ℂ P=k ∧ finrank ℂ Q=k ∧
    nullPlane (Lᵀ*std m ℂ*L) P P ∧ nullPlane (Rᵀ*std m ℂ*R) Q Q ∧
    nullPlane (Lᵀ*(U-Z)*R) P Q

theorem fixed_iff {L R : Rect m n ℂ} {d} (v : Adapted U Z L R d)
    (k : ℕ) (s t : Finset (Idx n)) :
    fixedTest U Z L R k (coord s) (coord t) ↔ (s,t) ∈ lists n k := by
  rw [← tests_eq v,fixedTest,tests]
  simp only [coord_stable,true_and,rank_coord,null_coord]

abbrev Fixed (U Z : ComplexMat m) (L R : Rect m n ℂ) (k : ℕ) :=
  {p : Plane n × Plane n // fixedTest U Z L R k p.1 p.2}

def classify {L R : Rect m n ℂ} {d} (v : Adapted U Z L R d)
    (k : ℕ) : Fixed U Z L R k ≃ ↥(lists n k) where
  toFun p :=
    ⟨(supportPlane p.val.1,supportPlane p.val.2), by
      rw [← fixed_iff v,coord_support p.property.1,coord_support p.property.2.1]
      exact p.property⟩
  invFun p := ⟨(coord p.val.1,coord p.val.2),(fixed_iff v _ _ _).mpr p.property⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext (coord_support p.property.1) (coord_support p.property.2.1)
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext (support_coord _) (support_coord _)

theorem fixed_count {L R : Rect m n ℂ} {d} (v : Adapted U Z L R d) (k : ℕ) :
    Finite (Fixed U Z L R k) ∧ Nat.card (Fixed U Z L R k) = (lists n k).card :=
  ⟨Finite.of_equiv _ (classify v k).symm,by
    rw [Nat.card_congr (classify v k),Nat.card_eq_fintype_card,Fintype.card_coe]⟩

end SP03.Series.Flags
end
