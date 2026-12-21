module
public import SP03.FlowTreeSum

/-! Existence of simple rational perturbations fixing all chain costs, by avoiding a finite set at each insertion. -/
@[expose] public section
noncomputable section
namespace SP03.CaseFlow
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {α ι K : Type*} [Field K]
namespace Arrangement

variable [DecidableEq α] [DecidableEq ι] {f : Arrangement α ι K} {x y : α} {i j : ι}
    {l : List α} {P Q : α → ℚ} {t : Finset ι}

def restrict (f : Arrangement α ι K) (S : Finset ι) := {f with edges := S}

def constants (f : Arrangement α ι K) (i : ι) :=
  f.edges.powerset.image fun t => f.point t (f.a i)-f.point t (f.b i)

def addEdge (f : Arrangement α ι K) (i : ι) (q : ℚ) :=
  {f with edges := insert i f.edges, c := fun j => if j=i then q else f.c j}

theorem Simple.addEdge (s : f.Simple) {q : ℚ} (a : q ∉ f.constants i) :
    (f.addEdge i q).Simple := by
  intro P r
  obtain ⟨u,w⟩ := s P r
  have old (j) (e : j ∈ (f.addEdge i q).tight P) (k : j ≠ i) : j ∈ f.tight P := by
    rw [tight,mem_filter] at e ⊢
    simpa [slack,Arrangement.addEdge,k] using e
  by_cases tie : i ∈ (f.addEdge i q).tight P
  · have d : P (f.a i)-P (f.b i)=q := by
      simpa [tight,slack,Arrangement.addEdge,sub_eq_zero] using tie
    let Q := f.point (f.tight P)
    have m : f.tight Q = f.tight P := Classical.epsilon_spec (p := fun t => f.tight t=f.tight P)
        ⟨P,rfl⟩
    have ne : Q (f.a i)-Q (f.b i) ≠ q := by
      intro k
      apply a
      exact mem_image.mpr ⟨f.tight P,mem_powerset.mpr (filter_subset _ _),k⟩
    let v := P-Q
    have zero (j) (e : j ∈ f.tight P) : v (f.a j) = v (f.b j) := by
      have b := (mem_filter.mp e).2
      rw [← m] at e
      have c := (mem_filter.mp e).2
      simp only [v,Pi.sub_apply,slack] at b c ⊢
      linarith
    have nonzero : v (f.a i)-v (f.b i) ≠ 0 := by
      simp only [v,Pi.sub_apply]
      intro k
      apply ne
      linarith
    let l := (r i - (u (f.a i)-u (f.b i))) / (v (f.a i)-v (f.b i))
    have e : l * (v (f.a i)-v (f.b i)) = r i - (u (f.a i)-u (f.b i)) :=
      div_mul_cancel₀ _ nonzero
    refine ⟨fun j => u j + l * v j,?_⟩
    intro j p
    change u (f.a j) + l*v (f.a j) - (u (f.b j)+l*v (f.b j)) = r j
    by_cases k : j=i
    · subst j
      linarith
    rw [zero j (old _ p k),add_sub_add_right_eq_sub]
    exact w j (old _ p k)
  refine ⟨u,?_⟩
  intro j p
  exact w j (old _ p (by rintro rfl; contradiction))

theorem extend (f : Arrangement α ι K) (S : Finset ι) (s : (f.restrict S).Simple)
    (v : S ⊆ f.edges) :
    ∃ c : ι → ℚ, (∀ i ∈ S, c i = f.c i) ∧ ({f with c} : Arrangement α ι K).Simple := by
  suffices ∀ T : Finset ι, ∃ c : ι → ℚ, (∀ i ∈ S, c i = f.c i) ∧
      ({f with c, edges := S ∪ T} : Arrangement α ι K).Simple by
    simpa [union_eq_right.mpr v] using this f.edges
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨f.c,fun _ _ => rfl,by simpa [restrict] using s⟩
  | @insert i t _ w =>
    obtain ⟨c,m,p⟩ := w
    by_cases k : i ∈ S
    · rw [union_insert,insert_eq_of_mem (mem_union_left _ k)]
      exact ⟨c,m,p⟩
    let g : Arrangement α ι K := {f with c,edges := S ∪ t}
    obtain ⟨q,b⟩ := Infinite.exists_notMem_finset (g.constants i)
    refine ⟨fun j => if j=i then q else c j,fun j a => ?_,?_⟩
    · have d : j ≠ i := by rintro rfl; contradiction
      exact (ite_eq_right d).trans (m j a)
    rw [union_insert]
    exact p.addEdge b

theorem chain_simple (f : Arrangement α ι K) (rank : α → ℕ)
    (g : Set.InjOn f.b f.edges) (p : ∀ i ∈ f.edges, rank (f.a i) < rank (f.b i)) :
    f.Simple := by
  intro P r
  suffices ∀ S ⊆ f.edges, ∃ u : α → ℚ, ∀ i ∈ S, u (f.a i)-u (f.b i)=r i from
    this (f.tight P) (filter_subset _ _)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro h
    by_cases w : S.Nonempty
    · obtain ⟨i,e,b⟩ := exists_max_image S (rank ∘ f.b) w
      obtain ⟨u,t⟩ := ih (S.erase i) (erase_ssubset e) ((erase_subset _ _).trans h)
      refine ⟨fun a => if a=f.b i then u (f.a i)-r i else u a,?_⟩
      intro j v
      have n : f.a j ≠ f.b i := fun a =>
        (lt_of_lt_of_le (p j (h v)) (b j v)).ne (congrArg rank a)
      by_cases d : j=i
      · subst j
        simp [n]
      have l : f.b j ≠ f.b i := fun a => d (g (h v) (h e) a)
      simp only [ite_eq_right n,ite_eq_right l]
      exact t j (mem_erase.mpr ⟨d,v⟩)
    exact ⟨0,fun j b => (w ⟨j,b⟩).elim⟩

/-- The directed edges of the two disjoint chain orders have different targets
and strictly increase in chain rank. All their given offsets can be left unchanged. -/
theorem simple_costs (f : Arrangement α ι K) (S : Finset ι) (v : S ⊆ f.edges)
    (rank : α → ℕ) (g : Set.InjOn f.b S)
    (p : ∀ i ∈ S, rank (f.a i) < rank (f.b i)) :
    ∃ c : ι → ℚ, (∀ i ∈ S, c i = f.c i) ∧ ({f with c} : Arrangement α ι K).Simple :=
  extend f S (chain_simple (f.restrict S) rank g p) v

end Arrangement

end SP03.CaseFlow
end
