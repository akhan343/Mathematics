module
public import MF25.Parameters

/-! Echelon updates, including degree drops and redundant products. -/
@[expose] public noncomputable section
namespace MF25
open Polynomial
open scoped Classical
variable {K : Type} [Field K] [Algebra ℚ K] {D : Finset ℕ} {S : Finset K}
  {V : Space K} {u f g p : K[X]}

theorem Frame.read (h : Frame V D S) (hp : p ∈ V) :
    ∃ U : Finset K, U.card ≤ S.card + D.card ∧ Known U p := by
  obtain ⟨T,ht,c,hc⟩ := h.encode h.one monic_one (p.natDegree+1) p hp (Or.inr (by omega))
  have lt : slots D (p.natDegree+1) (1:K[X]).natDegree ⊂ D :=
    ⟨Finset.filter_subset _ _,fun he => by simpa [slots] using he h.zero⟩
  refine ⟨insert c (S ∪ T),?_,?_⟩
  · have := Finset.card_lt_card lt
    have := Finset.card_union_le S T
    have := Finset.card_insert_le c (S ∪ T)
    omega
  · simpa using (hc.mono (Finset.subset_insert c _)).add
      ((known_parameter (Finset.mem_insert_self c (S ∪ T))).mul known_one)

omit [Algebra ℚ K] in
theorem extend_eq {w : K[X]} (hw : u - w ∈ V) :
    extend V u = extend V w := by
  have sub {a b : K[X]} (hab : a-b ∈ V) : extend V a ≤ extend V b := by
    refine sup_le (old V b) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    simpa using (extend V b).add_mem (old V b hab) (fresh V b)
  exact le_antisymm (sub hw) (sub (by simpa using V.neg_mem hw))

/-- Subtract existing monic pivots until the leading degree is new or the
remainder vanishes. All scalar divisions stay inside the parameter field. -/
theorem Frame.reduce (h : Frame V D S) {u : K[X]} (ku : Known S u) :
    ∃ w : K[X], u - w ∈ V ∧ Known S w ∧ (w = 0 ∨ w.natDegree ∉ D) := by
  by_cases z : u = 0
  · exact ⟨u,by simp,ku,Or.inl z⟩
  by_cases hd : u.natDegree ∈ D
  · obtain ⟨b,hb,mb,db,kb⟩ := h.rep _ hd
    let v := u - C u.leadingCoeff * b
    have kv : Known S v := ku.sub ((known_C (ku _)).mul kb)
    have huv : u-v ∈ V := by simpa [v] using (cmul_mem (c:=u.leadingCoeff) hb)
    rcases cancel z mb db with e|lt
    · exact ⟨v,huv,kv,Or.inl e⟩
    obtain ⟨w,hw,kw,dw⟩ := h.reduce kv
    exact ⟨w,by convert V.add_mem huv hw using 1; abel,kw,dw⟩
  · exact ⟨u,by simp,ku,Or.inr hd⟩
termination_by u.natDegree
decreasing_by exact lt

theorem Frame.adjoin_new (h : Frame V D S) (ku : Known S u) (hu : u.natDegree ∉ D) :
    Frame (extend V u) (insert u.natDegree D) S := by
  have nz : u ≠ 0 := by rintro rfl; exact hu (by simpa using h.zero)
  have lc := leadingCoeff_ne_zero.mpr nz
  refine ⟨old V u h.one,fun p hp => ?_,fun d hd => ?_⟩
  · obtain ⟨v,hv,c,rfl⟩ := mem_extend.mp hp
    have dv := h.deg v hv
    by_cases z : c = 0
    · simpa [z] using (show v.natDegree ∈ insert u.natDegree D from Finset.mem_insert_of_mem dv)
    have de : (C c * u).natDegree = u.natDegree := natDegree_C_mul z
    rcases lt_or_gt_of_ne (show v.natDegree ≠ u.natDegree by grind) with lt|gt
    · rw [natDegree_add_eq_right_of_natDegree_lt (lt.trans_eq de.symm),de]
      simp
    · rw [natDegree_add_eq_left_of_natDegree_lt (de.trans_lt gt)]
      exact Finset.mem_insert_of_mem dv
  · rcases Finset.mem_insert.mp hd with rfl|hd
    · refine ⟨_,cmul_mem (c:=u.leadingCoeff⁻¹) (fresh V u),?_,
        natDegree_C_mul (inv_ne_zero lc),(known_C (inv_mem (ku _))).mul ku⟩
      simp [Monic.def,leadingCoeff_mul,lc]
    obtain ⟨b,hb,mb,db,kb⟩ := h.rep _ hd
    exact ⟨b,old V u hb,mb,db,kb⟩

theorem Frame.adjoin_any (h : Frame V D S) (ku : Known S u) :
    ∃ E, D ⊆ E ∧ E.card ≤ D.card + 1 ∧ Frame (extend V u) E S := by
  obtain ⟨w,hw,kw,dw⟩ := h.reduce ku
  rw [extend_eq hw]
  rcases dw with rfl|hd
  · exact ⟨D,le_rfl,by omega,by simpa [extend] using h⟩
  · exact ⟨_,Finset.subset_insert _ _,Finset.card_insert_le _ _,h.adjoin_new kw hd⟩

omit [Algebra ℚ K] in
theorem change_factors {F G : K[X]} (h1 : (1:K[X]) ∈ V) (hF : F ∈ V) (hG : G ∈ V)
    {a b c d : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    extend V ((C a*F+C c)*(C b*G+C d)) = extend V (F*G) := by
  have shift : (C a*F+C c)*(C b*G+C d) - C (a*b)*(F*G) ∈ V := by
    convert V.add_mem (V.add_mem (cmul_mem (c:=a*d) hF)
      (cmul_mem (c:=b*c) hG)) (cmul_mem (c:=c*d) h1) using 1
    simp only [map_mul]
    ring
  rw [extend_eq shift]
  have eq : Submodule.span K {C (a*b)*(F*G)} = Submodule.span K {F*G} := by
    rw [← smul_eq_C_mul]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (mul_ne_zero ha hb)) _
  unfold extend
  rw [eq]

/-- Normalizing both factors costs at most their two fees. -/
theorem Frame.gate (h : Frame V D S) (hf : f ∈ V) (hg : g ∈ V)
    (pf : 0 < f.natDegree) (pg : 0 < g.natDegree) :
    ∃ U : Finset K, U.card ≤ S.card + fee D f.natDegree + fee D g.natDegree ∧
      Frame V D U ∧ ∃ w : K[X], Known U w ∧ w.natDegree = f.natDegree + g.natDegree ∧
        extend V (f*g) = extend V w := by
  obtain ⟨T,ht,F,hF,mF,dF,kF,c,ec⟩ := h.factor hf pf
  obtain ⟨R,hr,G,hG,mG,dG,kG,d,ed⟩ := h.factor hg pg
  let U := S ∪ T ∪ R
  have nF : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by intro e; simp [e] at pf)
  have nG : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by intro e; simp [e] at pg)
  refine ⟨U,?_,h.mono (by unfold U; grind),F*G,
    (kF.mono (by unfold U; grind)).mul (kG.mono (by unfold U; grind)),?_,?_⟩
  · have := Finset.card_union_le S T
    have := Finset.card_union_le (S ∪ T) R
    unfold U; omega
  · rw [natDegree_mul mF.ne_zero mG.ne_zero,dF,dG]
  · exact (congrArg (extend V) (congrArg₂ (· * ·) ec ed)).trans
      (change_factors h.one hF hG nF nG)

omit [Algebra ℚ K] in
theorem redundant (hf : f ∈ V) (hg : g ∈ V)
    (z : f.natDegree = 0 ∨ g.natDegree = 0) : extend V (f*g) = V := by
  apply le_antisymm _ (old _ _)
  refine sup_le le_rfl (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  rcases z with z|z
  · rw [eq_C_of_natDegree_eq_zero z]; exact cmul_mem hg
  · rw [mul_comm,eq_C_of_natDegree_eq_zero z]; exact cmul_mem hf

/-- If the final target degree is below a factor, divide out that factor.
The other factor and the final product weight can both be discarded. -/
theorem Frame.overshoot (h : Frame V D S) (hf : f ∈ V) (hg : g ∈ V)
    (hp : p ∈ extend V (f*g)) (high : p.natDegree < f.natDegree) :
    ∃ U : Finset K, U.card + 1 ≤ S.card + fee D f.natDegree + D.card ∧ Known U p := by
  obtain ⟨T,ht,F,hF,mF,dF,kF,c,ec⟩ := h.factor hf (by omega)
  obtain ⟨v,hv,b,e⟩ := mem_extend.mp hp
  let v' := v + C (b*c) * g
  have hv' : v' ∈ V := V.add_mem hv (cmul_mem hg)
  have hFdeg := h.deg F hF
  obtain ⟨R,hr,t,kt⟩ := (h.mono (Finset.subset_union_left (s₂:=T))).encode
    hF mF (max v'.natDegree F.natDegree+1) v' hv' (Or.inr (by omega))
  have lt : slots D (max v'.natDegree F.natDegree+1) F.natDegree ⊂ D :=
    ⟨Finset.filter_subset _ _,fun he => by simpa [slots] using he hFdeg⟩
  refine ⟨S ∪ T ∪ R,?_,?_⟩
  · have := Finset.card_lt_card lt
    have := Finset.card_union_le S T
    have := Finset.card_union_le (S ∪ T) R
    omega
  · have dvd : F ∣ p - (v' - C t * F) := by
      refine ⟨C b*C f.leadingCoeff*g + C t,?_⟩
      dsimp [v']
      rw [e]
      conv_lhs => lhs; rhs; rhs; lhs; rw [ec]
      rw [map_mul]
      ring
    have sm : p.degree < F.degree := degree_lt_degree (by omega)
    have eq := ((modByMonic_eq_self_iff mF).mpr sm).symm.trans
      (modByMonic_eq_of_dvd_sub mF dvd)
    exact eq.symm ▸ kt.rem (kF.mono (by grind)) mF
end MF25
