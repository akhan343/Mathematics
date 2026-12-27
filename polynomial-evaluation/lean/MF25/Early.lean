module
public import MF25.Main

/-! Parameter bounds from the nonpivot positions of a new polynomial. -/
@[expose] public noncomputable section
namespace MF25
open Polynomial
open scoped Classical
variable {K : Type} [Field K] [Algebra ℚ K] {V : Space K}
  {f g : K[X]} {D : Finset ℕ} {S : Finset K}

/-- Clear all old pivots below a given cutoff in descending order. -/
theorem Frame.clear_below (F : Frame V D S) (w : K[X]) (n : ℕ) :
    ∃ p : K[X], w - p ∈ V ∧ (∀ i, n ≤ i → p.coeff i = w.coeff i) ∧
      ∀ i ∈ D, i < n → p.coeff i = 0 := by
  induction n generalizing w with
  | zero => exact ⟨w,by simp,by simp,by simp⟩
  | succ n ih =>
    by_cases hn : n ∈ D
    · obtain ⟨b,hb,mb,db,_⟩ := F.rep n hn
      obtain ⟨p,hp,hi,lo⟩ := ih (w - C (w.coeff n) * b)
      refine ⟨p,?_,?_,?_⟩
      · convert V.add_mem hp (cmul_mem (c:=w.coeff n) hb) using 1
        abel
      · intro i h
        rw [hi i (by omega),coeff_sub,coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (show b.natDegree < i by omega)]
        ring
      · intro i di le
        by_cases e : i = n
        · subst i
          have bc : b.coeff n = 1 := db ▸ mb.coeff_natDegree
          rw [hi n le_rfl,coeff_sub,coeff_C_mul,bc,mul_one,sub_self]
        exact lo i di (by omega)
    obtain ⟨p,hp,hi,lo⟩ := ih w
    refine ⟨p,hp,fun i h => hi i (by omega),?_⟩
    intro i di le
    have ne : i ≠ n := by rintro rfl; contradiction
    exact lo i di (by omega)

/-- Once all coefficients at and above a cutoff are known, only the nonpivot
positions below the cutoff need to be appended to the parameter field. -/
theorem Frame.below_gate (F : Frame V D S) {w : K[X]} {n : ℕ}
    (hw : w.natDegree ∉ D) (le : n ≤ w.natDegree)
    (top : ∀ i, n ≤ i → w.coeff i ∈ scalars S) :
    ∃ U : Finset K, Frame (extend V w) (insert w.natDegree D) U ∧
      U.card ≤ S.card + (n - (D.filter (· < n)).card) := by
  obtain ⟨p,hp,hi,lo⟩ := F.clear_below w n
  have nz : w ≠ 0 := by rintro rfl; exact hw (by simpa using F.zero)
  have dp : p.natDegree = w.natDegree := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i gt
      rw [hi i (by omega),coeff_eq_zero_of_natDegree_lt gt]
    · rw [hi _ le,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr nz
  let I := Finset.range n \ D
  let U := S ∪ I.image p.coeff
  have sub : S ⊆ U := Finset.subset_union_left
  have kp : Known U p := by
    intro i
    by_cases ok : n ≤ i
    · rw [hi i ok]
      exact IntermediateField.adjoin.mono ℚ _ _ (Finset.coe_subset.mpr sub) (top i ok)
    by_cases di : i ∈ D
    · rw [lo i di (by omega)]; exact zero_mem _
    have mem : i ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),di⟩
    exact IntermediateField.subset_adjoin ℚ _ (show p.coeff i ∈ U from
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem))
  refine ⟨U,?_,?_⟩
  · rw [extend_eq hp,← dp]
    exact (F.mono sub).adjoin_new kp (by rwa [dp])
  · have cap := Finset.card_union_le S (I.image p.coeff)
    have im : (I.image p.coeff).card ≤ I.card := Finset.card_image_le
    have eq : I = Finset.range n \ D.filter (· < n) := by
      ext i
      simp only [I,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_range]
      tauto
    have sz : I.card = n - (D.filter (· < n)).card := by
      rw [eq,Finset.card_sdiff_of_subset,Finset.card_range]
      intro i h
      exact Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    unfold U
    omega

theorem Frame.slot_gate (F : Frame V D S) (_hf : f ∈ V) (_hg : g ∈ V)
    {w : K[X]} (hw : w.natDegree ∉ D) (eq : extend V (f*g) = extend V w) :
    ∃ U : Finset K, Frame (extend V (f*g)) (insert w.natDegree D) U ∧
      U.card ≤ S.card + (w.natDegree - (D.filter (· < w.natDegree)).card) := by
  have nz : w ≠ 0 := by rintro rfl; exact hw (by simpa using F.zero)
  have lc := leadingCoeff_ne_zero.mpr nz
  let u := C w.leadingCoeff⁻¹ * w
  have du : u.natDegree = w.natDegree := natDegree_C_mul (inv_ne_zero lc)
  have mu : u.Monic := by simp [Monic.def,u,leadingCoeff_mul,lc]
  have eu : extend V u = extend V w := by
    unfold extend u
    rw [← smul_eq_C_mul,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero lc))]
  have top : ∀ i, w.natDegree ≤ i → u.coeff i ∈ scalars S := by
    intro i h
    rcases h.eq_or_lt with rfl|lt
    · rw [← du, mu.coeff_natDegree]; exact one_mem _
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _
  obtain ⟨U,G,cap⟩ := F.below_gate (w:=u) (by rwa [du]) du.ge top
  rw [eu,du] at G
  exact ⟨U,eq.symm ▸ G,cap⟩

/-- The degree-eight product has fixed seventh coefficient because the two
monic quartic factors agree with the quartic pivot through degree three. -/
theorem Frame.eight_gate (F : Frame V D S) (hf : f ∈ V) (hg : g ∈ V)
    {w : K[X]} (hw : w.natDegree ∉ D) (_eq : extend V (f*g) = extend V w)
    (hD : D = {0,1,2,4}) (df : f.natDegree = 4) (dg : g.natDegree = 4)
    (dw : w.natDegree = 8) :
    ∃ U : Finset K, Frame (extend V (f*g)) (insert w.natDegree D) U ∧
      U.card ≤ S.card + 3 := by
  obtain ⟨B,hB,mB,dB,kB⟩ := F.rep 4 (by rw [hD]; decide)
  have diff : ∀ t ∈ V, t.Monic → t.natDegree = 4 → (t-B).natDegree ≤ 2 := by
    intro t ht mt dt
    have lt := cancel mt.ne_zero mB (dB.trans dt.symm)
    rw [mt.leadingCoeff,map_one,one_mul] at lt
    have mem := F.deg _ (V.sub_mem ht hB)
    rw [hD] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases lt with eq|lt
    · simp [eq]
    omega
  obtain ⟨_,_,A,hA,mA,dA,_,a,ea⟩ := F.factor hf (by omega)
  obtain ⟨_,_,B',hB',mB',dB',_,b,eb⟩ := F.factor hg (by omega)
  have dAB : (A*B').natDegree = w.natDegree := by
    rw [natDegree_mul mA.ne_zero mB'.ne_zero,dA,dB',df,dg,dw]
  have diffAB : (A*B' - B*B).natDegree ≤ 6 := by
    rw [show A*B' - B*B = (A-B)*B' + B*(B'-B) by ring]
    have := diff A hA mA (dA.trans df)
    have := diff B' hB' mB' (dB'.trans dg)
    exact natDegree_add_le _ _ |>.trans (max_le
      ((natDegree_mul_le).trans (by omega)) ((natDegree_mul_le).trans (by omega)))
  have top : ∀ i, 7 ≤ i → (A*B').coeff i ∈ scalars S := by
    intro i hi
    have e := coeff_eq_zero_of_natDegree_lt (show (A*B' - B*B).natDegree < i by omega)
    rw [coeff_sub,sub_eq_zero] at e
    rw [e]
    exact (kB.mul kB) i
  obtain ⟨U,G,cap⟩ := F.below_gate (w:=A*B') (by rwa [dAB]) (by omega) top
  have nf : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by intro e; simp [e] at df)
  have ng : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by intro e; simp [e] at dg)
  have e : extend V (f*g) = extend V (A*B') :=
    (congrArg (extend V) (congrArg₂ (· * ·) ea eb)).trans (change_factors F.one hA hB' nf ng)
  rw [← e,dAB] at G
  refine ⟨U,G,?_⟩
  have eq : (D.filter (· < 7)).card = 4 := by rw [hD]; decide
  rwa [eq] at cap

#print axioms MF25.Frame.slot_gate
#print axioms MF25.Frame.eight_gate
end MF25
