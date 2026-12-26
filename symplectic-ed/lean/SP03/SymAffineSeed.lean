module
public import SP03.SymAffineStep

/-! The degree-two projected piece is spanned by 3 singletons, 18 moving
pairs and 33 products of singletons with fixed coordinates. This uses the
actual nine quadratic pivots, including their affine tails. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber
open Series.Gauge.Plane.Pole.Compress MvPolynomial Module
open _root_.SP03.SymmetricCut.Compressed.Pencil
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

abbrev y := Marked.movingVars Marked.chart

def single (i : ℕ) := Marked.moving (SymHidden.atIndex (6+7*i))
def pairList (w : ℕ) : List Var :=
  [Marked.moving (SymHidden.atIndex (SymHidden.first w)),
    Marked.moving (SymHidden.atIndex (SymHidden.second w))]

def seedList (i : Fin 54) : List Var :=
  if i.val < 3 then [single i.val]
  else if i.val < 21 then pairList (SymHidden.row SymHidden.Quadratic.remaining (i.val-3))
  else [Marked.anchor ⟨(i.val-21)/3,by omega⟩, single ((i.val-21)%3)]

def seed (i : Fin 54) := word (seedList i)
abbrev beginSpace := listSpan k (image ∘ seed)
abbrev before := beginSpace.comap π

theorem seed_degree (i : Fin 54) : (seedList i).length ≤ 2 := by
  unfold seedList
  split_ifs <;> simp [pairList]

theorem listed (i : Fin 54) : prod q (seedList i) ∈ before := by
  rw [← word_read]
  exact in_list k (image ∘ seed) i

theorem pair_list (w : ℕ) : prod q (pairList w) = SymHidden.pair y w := by
  rw [pairList,prod_cons,prod_cons,show prod q [] = 1 from rfl,mul_one]
  rfl

theorem primitive (i : Fin 21) : SymHidden.generators y i ∈ before := by
  have e := listed ⟨i.val,by omega⟩
  simp only [seedList,ite_eq_left i.isLt] at e
  unfold SymHidden.generators
  split_ifs with h
  · rw [ite_eq_left h,prod_cons,show prod q [] = 1 from rfl,mul_one] at e
    exact e
  rw [ite_eq_right h,pair_list] at e
  exact e

theorem generator_step : step g (F q 1) ≤ before := by
  have l : ∀ l : List Var, l.length ≤ 1 →
      prod q l ∈ before ∧ ∀ i, g i * prod q l ∈ before := by
    intro l hl
    by_cases t : jointWord l = true
    · rcases l with _|⟨a,_|⟨b,l⟩⟩
      · exact (by decide : jointWord [] ≠ true) t |>.elim
      · have singles : ∀ a : Var, jointWord [a] = true → ∃ j : Fin 3, a = single j.val := by
          decide +kernel
        obtain ⟨j,rfl⟩ := singles a t
        refine ⟨?_,fun i => ?_⟩
        · have h := listed ⟨j.val,by omega⟩
          simpa only [seedList,ite_eq_left j.isLt] using h
        · let m : Fin 54 := ⟨21+3*i.val+j.val,by omega⟩
          have eq : seedList m = [Marked.anchor i,single j.val] := by
            rw [seedList,ite_eq_right (show ¬m.val < 3 by unfold m; simp; omega),
              ite_eq_right (show ¬m.val < 21 by unfold m; simp; omega)]
            have u : (⟨(m.val-21)/3,by omega⟩ : Fin 11) = i :=
              Fin.ext (by simp [m]; omega)
            rw [u,show (m.val-21)%3 = j.val by simp [m]; omega]
          have r := listed m
          rw [eq,prod_cons] at r
          exact r
      · simp at hl
    have z := kill l t
    refine ⟨?_,fun i => ?_⟩
    · change π _ ∈ beginSpace
      rw [z]
      exact beginSpace.zero_mem
    · change π _ ∈ beginSpace
      rw [Residue.P_fixed two _ (fixed i),z,mul_zero]
      exact beginSpace.zero_mem
  refine sup_le (list_span q _ _ fun w h => (l w h).1) (iSup_le fun i => ?_)
  rw [Submodule.map_le_iff_le_comap]
  exact list_span q _ _ fun w h => (l w h).2 i

theorem quadratic_seed : SymHidden.QuadLift (RingHom.id k) (RingHom.id k) y before := by
  let c := SymHidden.Quadratic.columns
  let b := SymHidden.Quadratic.remaining
  let a := SymHidden.Quadratic.rows
  let M := SymHidden.minor 9 (SymHidden.twice SymHidden.Data.quadrics) a c
  refine ⟨M,by ext; rfl,?_⟩
  intro i
  let r := SymHidden.row a i.val
  let f := SymHidden.term (RingHom.id k) y r
  have j : r < 64 := of_decide_eq_true (SymHidden.each SymHidden.Quadratic.row_range i.val i.isLt)
  have d : SymHidden.pairs 26 = c.toList ++ b.toList := by decide +kernel
  have e := generator_step (SymHidden.entries r j 26)
  change ((SymHidden.pairs 26).map f).sum ∈ before at e
  rw [d,List.map_append,List.sum_append] at e
  have h : (b.toList.map f).sum ∈ before := by
    rw [← SymHidden.array_sum _ _ SymHidden.Quadratic.counts.2]
    apply Submodule.sum_mem
    intro l _
    apply Submodule.smul_mem
    have p := primitive ⟨l.val+3,by omega⟩
    simpa [SymHidden.generators,b] using p
  change (∑ i : Fin 9, f (SymHidden.row c i.val)) ∈ before
  rw [SymHidden.array_sum _ _ SymHidden.Quadratic.counts.1]
  exact (before.add_mem_iff_left h).mp e

theorem seed_cover : sector 2 ≤ beginSpace := by
  apply sector_le
  intro l _ hl h
  change π (q (word l)) ∈ beginSpace
  rw [word_read]
  change prod q l ∈ before
  by_cases short : l.length ≤ 1
  · exact generator_step (Submodule.mem_sup_left (F_mono q short (prod_in q l)))
  rcases l with _|⟨a,_|⟨b,_|⟨i,l⟩⟩⟩
  · simp at short
  · simp at short
  · rw [prod_cons,prod_cons,show prod q [] = 1 from rfl,mul_one]
    have fixed_pair (i : Fin 11) (b : Var) : g i * letter q b ∈ before :=
      generator_step (step_times (show letter q b ∈ F q 1 from ⟨_,Window.var_mem b,rfl⟩) i)
    rcases Marked.partition a with ⟨i,rfl⟩|⟨a,rfl⟩
    · exact fixed_pair i b
    rcases Marked.partition b with ⟨i,rfl⟩|⟨b,rfl⟩
    · rw [mul_comm]
      exact fixed_pair i _
    have tags : ∀ a b : Fin 21, jointWord [Marked.moving a,Marked.moving b] = true →
        SymHidden.tag a.val ^^^ SymHidden.tag b.val = 26 := by decide +kernel
    exact SymHidden.quadratic _ _ y before Function.injective_id quadratic_seed primitive (tags a b h)
  simp at hl

theorem seed_bound : finrank k (sector 2) ≤ 54 := by
  let : Module.Finite k beginSpace := list_finite k (image ∘ seed)
  exact (Submodule.finrank_mono seed_cover).trans (list_card k (image ∘ seed))

#print axioms seed_bound
end SP03.SymAffine
end
