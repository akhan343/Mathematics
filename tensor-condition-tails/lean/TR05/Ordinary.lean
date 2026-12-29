import TR05.Upstream.Frames

/-! Independent rank-one charts centred at coordinate tensors. At the
origin each scalar parameter contributes one standard basis tensor to
the differential of the sum. The index map records all coincidences. -/

noncomputable section
set_option autoImplicit false
open NLA.Statements.TR06 NLA.Proofs.TR06
namespace TR05.Ordinary

variable {d k : ℕ} {n : Fin d → ℕ} (c : Fin k → Entry n)

abbrev Coord := (i : Fin k) × Option (NLA.TR06.PivotIndex (c i))
abbrev Param := EuclideanSpace ℝ (Coord c)

def index (z : Coord c) : Entry n :=
  match z.2 with
  | none => c z.1
  | some t => Function.update (c z.1) t.1 t.2.val

@[simp] theorem index_none (i : Fin k) : index c ⟨i,none⟩ = c i := rfl

@[simp] theorem index_some (i : Fin k) (t : NLA.TR06.PivotIndex (c i)) :
    index c ⟨i,some t⟩ = Function.update (c i) t.1 t.2.val := rfl

theorem finrank : Module.finrank ℝ (Param c) = ManifoldDimension n k := by
  simp [Param, Coord, Fintype.card_sigma, ManifoldDimension,
    add_comm]

variable (j₀ : Fin d)

def factors (i : Fin k) (y : Param c) : Model.FactorSpace d n :=
  fun j a => (if j = j₀ then 1 + y ⟨i,none⟩ else 1) *
    NLA.TR06.expandedPivotFactors (c i) (fun t => y ⟨i,some t⟩) j a

def ordinary (y : Param c) : Tensor n ℝ := ∑ i, Outer (factors c j₀ i y)

theorem factors_smooth (i : Fin k) (j : Fin d) (a : Fin (n j)) :
    ContDiff ℝ 1 (fun y => factors c j₀ i y j a) := by
  unfold factors NLA.TR06.expandedPivotFactors
  split_ifs <;> fun_prop

theorem outer_entry (i : Fin k) (y : Param c) (q : Entry n) :
    Outer (factors c j₀ i y) q =
      (1 + y ⟨i,none⟩) *
      ∏ j, NLA.TR06.expandedPivotFactors (c i) (fun t => y ⟨i,some t⟩) j (q j) := by
  simp only [Outer, PiLp.toLp_apply, factors, Finset.prod_mul_distrib]
  simp

theorem nonzero (i : Fin k) : Outer (factors c j₀ i 0) ≠ 0 := by
  intro h
  have he := outer_entry c j₀ i 0 (c i)
  rw [h] at he
  simp [NLA.TR06.expandedPivotFactors_pivot] at he

theorem smooth : ContDiff ℝ 1 (ordinary c j₀) := by
  apply ContDiff.sum (f := fun i (y : Param c) => Outer (factors c j₀ i y))
  intro i _
  apply contDiff_euclidean.mpr
  intro q
  simp only [Outer, PiLp.toLp_apply]
  apply contDiff_prod
  intro j _
  exact factors_smooth c j₀ i j (q j)

private def slope (i : Fin k) (y : Param c) (q : Entry n) (j : Fin d) : ℝ :=
  if h : q j = c i j then 0 else y ⟨i,some ⟨j,⟨q j,h⟩⟩⟩

private def base (i : Fin k) (q : Entry n) (j : Fin d) : ℝ :=
  if q j = c i j then 1 else 0

private def along (i : Fin k) (y : Param c) (q : Entry n) (j : Fin d) (s : ℝ) : ℝ :=
  NLA.TR06.expandedPivotFactors (c i) (fun t => (s • y) ⟨i,some t⟩) j (q j)

private theorem along_zero (i : Fin k) (y : Param c) (q : Entry n) (j : Fin d) :
    along c i y q j 0 = base c i q j := by
  unfold along base NLA.TR06.expandedPivotFactors
  split_ifs <;> simp

private theorem along_deriv (i : Fin k) (y : Param c) (q : Entry n) (j : Fin d) :
    HasDerivAt (along c i y q j) (slope c i y q j) 0 := by
  unfold along
  by_cases h : q j = c i j
  · simpa [slope, NLA.TR06.expandedPivotFactors, h] using
      hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · simpa [slope, NLA.TR06.expandedPivotFactors, h] using
      (hasDerivAt_id' (0 : ℝ)).mul_const (y ⟨i,some ⟨j,⟨q j,h⟩⟩⟩)

private theorem pivot_term (i : Fin k) (y : Param c) (q : Entry n) :
    y ⟨i,none⟩ * ∏ j, base c i q j = if c i = q then y ⟨i,none⟩ else 0 := by
  by_cases h : c i = q
  · subst q
    simp [base]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    simp [base,hj.symm]

private theorem variation_term (i : Fin k) (y : Param c) (q : Entry n) (j : Fin d) :
    (∏ l ∈ Finset.univ.erase j, base c i q l) * slope c i y q j =
      ∑ a : {a : Fin (n j) // a ≠ c i j},
        if Function.update (c i) j a.val = q then y ⟨i,some ⟨j,a⟩⟩ else 0 := by
  by_cases h : ∀ l, l ≠ j → q l = c i l
  · have hp : (∏ l ∈ Finset.univ.erase j, base c i q l) = 1 := by
      apply Finset.prod_eq_one
      intro l hl
      exact ite_eq_left (h l (Finset.mem_erase.mp hl).1)
    rw [hp,one_mul]
    by_cases hj : q j = c i j
    · have hz : slope c i y q j = 0 := by simp [slope,hj]
      rw [hz]
      symm
      apply Finset.sum_eq_zero
      intro a _
      apply ite_eq_right
      intro he
      have ha := congrFun he j
      rw [Function.update_self,hj] at ha
      exact a.property ha
    · let b : {a : Fin (n j) // a ≠ c i j} := ⟨q j,hj⟩
      have eqb (a : {a : Fin (n j) // a ≠ c i j}) :
          Function.update (c i) j a.val = q ↔ a = b := by
        constructor
        · intro he
          apply Subtype.ext
          have ha := congrFun he j
          rw [Function.update_self] at ha
          exact ha
        · rintro rfl
          funext l
          by_cases hl : l = j
          · subst l
            exact Function.update_self _ _ _
          · rw [Function.update_of_ne hl,h l hl]
      simp [eqb, slope, hj, b]
  · push Not at h
    obtain ⟨l,hl,hne⟩ := h
    have hz : (∏ m ∈ Finset.univ.erase j, base c i q m) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hl,Finset.mem_univ l⟩) (ite_eq_right hne)
    rw [hz,zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro a _
    apply ite_eq_right
    intro he
    have ha := congrFun he l
    rw [Function.update_of_ne hl] at ha
    exact hne ha.symm

private theorem outer_deriv (i : Fin k) (y : Param c) (q : Entry n) :
    HasDerivAt (fun t : ℝ => Outer (factors c j₀ i (t • y)) q)
      (∑ z : Option (NLA.TR06.PivotIndex (c i)),
        if index c ⟨i,z⟩ = q then y ⟨i,z⟩ else 0) 0 := by
  have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := along c i y q)
    (f' := slope c i y q) (fun j _ => along_deriv c i y q j)
  have hamp := ((hasDerivAt_id' (0 : ℝ)).mul_const (y ⟨i,none⟩)).const_add 1
  have h := hamp.fun_mul hprod
  simp only [one_mul,zero_mul,add_zero,along_zero,smul_eq_mul,pivot_term,variation_term] at h
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp only [outer_entry, PiLp.smul_apply, smul_eq_mul,index_none,index_some]
  exact h

private theorem ordinary_deriv (y : Param c) (q : Entry n) :
    HasDerivAt (fun t : ℝ => ordinary c j₀ (t • y) q)
      (∑ z, if index c z = q then y z else 0) 0 := by
  rw [Fintype.sum_sigma]
  simp only [ordinary,WithLp.ofLp_sum,Finset.sum_apply]
  exact HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i (t : ℝ) => Outer (factors c j₀ i (t • y)) q)
    (fun i _ => outer_deriv c j₀ i y q)

theorem deriv_entry (y : Param c) (q : Entry n) :
    fderiv ℝ (ordinary c j₀) 0 y q = ∑ z, if index c z = q then y z else 0 := by
  have hl : HasDerivAt (fun t : ℝ => t • y) y 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const y
  have hc : HasFDerivAt (ordinary c j₀) (fderiv ℝ (ordinary c j₀) 0) ((0 : ℝ) • y) := by
    rw [zero_smul]
    exact ((smooth c j₀).differentiable one_ne_zero _).hasFDerivAt
  have he := (EuclideanSpace.proj (𝕜 := ℝ) q).hasFDerivAt.comp_hasDerivAt 0
    (hc.comp_hasDerivAt 0 hl)
  exact he.unique (ordinary_deriv c j₀ y q)

theorem deriv_vanish (y : Param c) (q : Entry n) (hq : q ∉ Set.range (index c)) :
    fderiv ℝ (ordinary c j₀) 0 y q = 0 := by
  rw [deriv_entry]
  apply Finset.sum_eq_zero
  intro z _
  exact ite_eq_right (fun h => hq ⟨z,h⟩)

theorem deriv_index (y : Param c) (z : Coord c) (hi : Function.Injective (index c)) :
    fderiv ℝ (ordinary c j₀) 0 y (index c z) = y z := by
  rw [deriv_entry]
  simp [hi.eq_iff]

theorem injective (hi : Function.Injective (index c)) :
    Function.Injective (fderiv ℝ (ordinary c j₀) 0) := by
  intro x y h
  apply PiLp.ext
  intro z
  rw [← deriv_index c j₀ x z hi, ← deriv_index c j₀ y z hi, h]

private def touched (z : Coord c) : Finset (Fin d) :=
  match z.2 with
  | none => ∅
  | some t => {t.1}

private theorem touched_card (z : Coord c) : (touched c z).card ≤ 1 := by
  unfold touched
  split <;> simp

private theorem unchanged (z : Coord c) (a : Fin d) (h : a ∉ touched c z) :
    index c z a = c z.1 a := by
  rcases z with ⟨i, _ | t⟩
  · rfl
  · have hne : a ≠ t.1 := by simpa [touched] using h
    exact Function.update_of_ne hne _ _

private theorem same_centre (i : Fin k) (u v : Option (NLA.TR06.PivotIndex (c i)))
    (he : index c ⟨i,u⟩ = index c ⟨i,v⟩) : u = v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some b =>
      have h := congrFun he b.1
      rw [index_none,index_some,Function.update_self] at h
      exact False.elim (b.2.property h.symm)
  | some a =>
    cases v with
    | none =>
      have h := congrFun he a.1
      rw [index_some,index_none,Function.update_self] at h
      exact False.elim (a.2.property h)
    | some b =>
      rcases a with ⟨j, x, hx⟩
      rcases b with ⟨l, z, hz⟩
      have h : Function.update (c i) j x = Function.update (c i) l z := he
      have hjl : j = l := by
        by_contra hne
        have hj := congrFun h j
        rw [Function.update_self, Function.update_of_ne hne] at hj
        exact hx hj
      subst l
      have hj := congrFun h j
      rw [Function.update_self, Function.update_self] at hj
      subst z
      rfl

/-- Disjoint radius-one Hamming balls ensure that the tangent columns
of distinct ordinary summands occupy distinct tensor entries. -/
theorem separated
    (hp : ∀ i j, i ≠ j → 3 ≤ (Finset.univ.filter fun a => c i a ≠ c j a).card) :
    Function.Injective (index c) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have hij : i = j := by
    by_contra hn
    have hs : (Finset.univ.filter fun a => c i a ≠ c j a) ⊆
        touched c ⟨i,u⟩ ∪ touched c ⟨j,v⟩ := by
      intro a ha
      by_contra hm
      rw [Finset.mem_union,not_or] at hm
      have h := congrFun he a
      rw [unchanged c _ _ hm.1,unchanged c _ _ hm.2] at h
      exact (Finset.mem_filter.mp ha).2 h
    have hh := (hp i j hn).trans ((Finset.card_le_card hs).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (touched_card c ⟨i,u⟩) (touched_card c ⟨j,v⟩))))
    exact (by decide : ¬ (3 : ℕ) ≤ 1 + 1) hh
  subst j
  have huv := same_centre c i u v he
  subst v
  rfl

end TR05.Ordinary
