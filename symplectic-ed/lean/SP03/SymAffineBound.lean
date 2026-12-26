module
public import SP03.SymAffineSeed
public import SP03.OrbitBudget

/-! Unconditional dimension bounds before the large row reductions.
Three linear generators and eighteen quadratic ones are multiplied by
monomials in the eleven invariant coordinates. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber
open _root_.SP03.SymmetricCut.Compressed.Pencil
open Module
set_option maxHeartbeats 2000000

abbrev FixedWord (d : ℕ) := Sym (Option (Fin 11)) d

def value {d : ℕ} (w : FixedWord d) : Alg :=
  ((w : Multiset (Option (Fin 11))).map (fun i => i.elim 1 g)).prod

theorem value_cons {d : ℕ} (w : FixedWord d) (i : Option (Fin 11)) :
    value (Sym.cons i w) = i.elim 1 g * value w := by
  simp [value,Sym.coe_cons]

abbrev Index (d : ℕ) := (Fin 3 × FixedWord (d+1)) ⊕ (Fin 18 × FixedWord d)

def entry (d : ℕ) : Index d → Alg
  | .inl (j,w) => value w * image (seed ⟨j.val,by omega⟩)
  | .inr (j,w) => value w * image (seed ⟨3+j.val,by omega⟩)

def generated (d : ℕ) := Submodule.span k (Set.range (entry d))

theorem seed_to_generated : beginSpace ≤ generated 0 := by
  apply list_le
  intro i
  by_cases a : i.val < 3
  · refine Submodule.subset_span ⟨.inl (⟨i.val,a⟩,Sym.cons none Sym.nil),?_⟩
    simp [entry,value_cons,show value Sym.nil = 1 from rfl]
  by_cases b : i.val < 21
  · refine Submodule.subset_span ⟨.inr (⟨i.val-3,by omega⟩,Sym.nil),?_⟩
    rw [entry,show value Sym.nil = 1 from rfl,one_mul]
    exact congrArg (image ∘ seed) (Fin.ext (by simp; omega))
  let j : Fin 3 := ⟨(i.val-21)%3,by omega⟩
  let u : Fin 11 := ⟨(i.val-21)/3,by omega⟩
  let s : Fin 54 := ⟨j.val,by omega⟩
  have e : seedList i = Marked.anchor u :: seedList s := by
    rw [seedList,ite_eq_right a,ite_eq_right b,seedList,ite_eq_left (show s.val < 3 from j.isLt)]
  refine Submodule.subset_span ⟨.inl (j,Sym.cons (some u) Sym.nil),?_⟩
  rw [entry,value_cons,show value Sym.nil = 1 from rfl,mul_one]
  change g u * π (q (word (seedList s))) = π (q (word (seedList i)))
  rw [e,word_read,word_read,prod_cons]
  exact (Residue.P_fixed two _ (fixed u) _).symm

theorem next_entry (d : ℕ) (i : Option (Fin 11)) (j : Index d) :
    i.elim 1 g * entry d j ∈ generated (d+1) := by
  cases j with
  | inl j =>
    refine Submodule.subset_span ⟨.inl (j.1,Sym.cons i j.2),?_⟩
    rw [entry,entry,value_cons,mul_assoc]
  | inr j =>
    refine Submodule.subset_span ⟨.inr (j.1,Sym.cons i j.2),?_⟩
    rw [entry,entry,value_cons,mul_assoc]

theorem generate_filtered (d : ℕ) : sector (d+2) ≤ generated d := by
  induction d with
  | zero => exact seed_cover.trans seed_to_generated
  | succ d ih =>
    rw [show d.succ+2 = d+3 by omega,recurrence]
    refine sup_le (ih.trans (Submodule.span_le.mpr ?_)) (iSup_le fun i => ?_)
    · rintro _ ⟨j,rfl⟩
      simpa using next_entry d none j
    rw [Submodule.map_le_iff_le_comap]
    refine ih.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    exact next_entry d (some i) j

theorem count (d : ℕ) :
    finrank k (sector (d+2)) ≤ 3 * (11+(d+1)).choose (d+1) + 18 * (11+d).choose d := by
  let : Module.Finite k (generated d) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have e := (Submodule.finrank_mono (generate_filtered d)).trans
    (finrank_range_le_card (R:=k) (entry d))
  simpa only [Index,FixedWord,Fintype.card_sum,Fintype.card_prod,Sym.card_sym_eq_choose,
    Fintype.card_option,Fintype.card_fin,
    show 11+1+(d+1)-1=11+(d+1) by omega,show 11+1+d-1=11+d by omega] using e

/-- The 21 explicit words generate the full projected module over the
eleven fixed coordinates. This also gives the filtered estimate above. -/
def generators (i : Fin 21) := image (seed ⟨i.val,by omega⟩)

theorem twenty_one : LinearMap.range π ≤ hull g (listSpan k generators) := by
  let H := hull g (listSpan k generators)
  have small (i : Fin 54) (hi : i.val < 21) : image (seed i) ∈ H :=
    base_le g _ (in_list k generators ⟨i.val,hi⟩)
  have start : beginSpace ≤ H := by
    apply list_le
    intro i
    by_cases h : i.val < 21
    · exact small i h
    let j : Fin 54 := ⟨(i.val-21)%3,by omega⟩
    let u : Fin 11 := ⟨(i.val-21)/3,by omega⟩
    have e : seedList i = Marked.anchor u :: seedList j := by
      rw [seedList,ite_eq_right (by omega : ¬i.val<3),ite_eq_right h,seedList,
        ite_eq_left (show j.val < 3 from Nat.mod_lt _ (by decide))]
    have a : image (seed i) = g u * image (seed j) := by
      change π (q (word (seedList i))) = g u * π (q (word (seedList j)))
      rw [e,word_read,word_read,prod_cons]
      exact Residue.P_fixed two _ (fixed u) _
    rw [Function.comp_apply,a]
    exact hull_stable g _ u _ (small j (by simp [j]; omega))
  have limit : LinearMap.range π ≤ hull g (sector 2) :=
    Residue.generated Marked.chart two fixed
      (Marked.sign_rule Marked.chart Marked.section_ok) moving
  exact limit.trans (hull_le (seed_cover.trans start) (hull_stable _ _))

#print axioms twenty_one
theorem five_prior : finrank k U₅ ≤ 10647 := (count 3).trans (by decide)
theorem three_prior : finrank k (sector 3) ≤ 450 := (count 1).trans (by decide)

#print axioms five_prior
#print axioms three_prior
end SP03.SymAffine
end
