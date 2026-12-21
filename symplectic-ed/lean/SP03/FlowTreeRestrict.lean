module
public import SP03.FlowTreeBasic

/-! Restriction of affine arrangements to a tie. Feasible rigid sets with that tie are in bijection with vertices of the restriction. -/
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

def pinch (x y a : α) : α := if a=x then y else a

def shift (x : α) (c : ℚ) (a : α) := if a=x then c else 0

def liftP (x y : α) (c : ℚ) (P : α → ℚ) (a : α) :=
  P (pinch x y a) + shift x c a

def cut (f : Arrangement α ι K) (x y : α) (c : ℚ) : Arrangement α ι K :=
  { f with
    edges := f.edges \ f.bunch x y
    a := pinch x y ∘ f.a
    b := pinch x y ∘ f.b
    c := fun i => f.c i - shift x c (f.a i) + shift x c (f.b i) }

theorem cut_slack (f : Arrangement α ι K) (x y : α) (c : ℚ) (P : α → ℚ) (i : ι) :
    (f.cut x y c).slack P i = f.slack (liftP x y c P) i := by
  simp only [slack,cut,Function.comp_apply,liftP]
  ring

theorem lift_eq (n : x ≠ y) (P : α → ℚ) (c : ℚ) :
    liftP x y c P x-liftP x y c P y=c := by
  simp [liftP,pinch,shift,n.symm]

theorem lift_same (P : α → ℚ) {c : ℚ} (h : P x-P y=c) : liftP x y c P=P := by
  funext z
  by_cases m : z=x
  · simp [liftP,shift,pinch,m,← h]
  simp [liftP,shift,pinch,m]

theorem cut_valid (v : f.Valid (x::l)) (h : y ∈ l) (c : ℚ) :
    (f.cut x y c).Valid l := by
  have b (u : α) (k : u ∈ x::l) : pinch x y u ∈ l := by
    rcases List.mem_cons.mp k with rfl|m
    · simpa [pinch] using h
    unfold pinch
    split <;> assumption
  intro e a
  obtain ⟨p,r⟩ := mem_sdiff.mp a
  obtain ⟨k,t,z⟩ := v e p
  refine ⟨b _ k,b _ t,fun j => r (mem_bunch.mpr ⟨p,?_⟩)⟩
  change pinch x y (f.a e) = pinch x y (f.b e) at j
  by_cases g : f.a e=x
  · have m : f.b e ≠ x := fun u => z (g.trans u.symm)
    exact Or.inl ⟨g,by simpa [pinch,g,m] using j.symm⟩
  have m : f.b e=x := by
    by_contra w
    exact z (by simpa [pinch,g,w] using j)
  exact Or.inr ⟨by simpa [pinch,g,m] using j,m⟩

theorem same_pinch (u : α → ℚ) (a : u x=u y) (b : α) : u (pinch x y b)=u b := by
  by_cases m : b=x <;> simp [pinch,m,a]

theorem cut_simple (s : f.Simple) (n : x ≠ y) (m : i ∈ f.bunch x y) :
    (f.cut x y (f.offset x i)).Simple := by
  intro P r
  obtain ⟨e,b⟩ := mem_bunch.mp m
  obtain ⟨u,k⟩ := s (liftP x y (f.offset x i) P) (fun j => if j=i then 0 else r j)
  have t := k i (mem_filter.mpr ⟨e,(b.zero n).mpr (lift_eq n _ _)⟩)
  simp only [ite_true,sub_eq_zero] at t
  have a : u x=u y := by
    rcases b with ⟨g,h⟩|⟨g,h⟩
    · simpa [g,h] using t
    simpa [g,h] using t.symm
  refine ⟨u,?_⟩
  intro j w
  obtain ⟨m',p⟩ := mem_filter.mp w
  obtain ⟨v,z⟩ := mem_sdiff.mp m'
  rw [cut_slack] at p
  have g : j ≠ i := by rintro rfl; exact z m
  simpa [cut,same_pinch _ a,g] using k j (mem_filter.mpr ⟨v,p⟩)

theorem cut_tight (s : f.Simple) (n : x ≠ y) (m : i ∈ f.bunch x y) (P : α → ℚ) :
    f.tight (liftP x y (f.offset x i) P) =
      insert i ((f.cut x y (f.offset x i)).tight P) := by
  have d := lift_eq n P (f.offset x i)
  have e := (mem_bunch.mp m).1
  have b := ((mem_bunch.mp m).2.zero n).mpr d
  ext j
  simp only [tight,mem_filter,mem_insert,cut_slack]
  constructor
  · rintro ⟨h,r⟩
    by_cases k : j ∈ f.bunch x y
    · exact Or.inl (s.distinct n k m (((mem_bunch.mp k).2.zero n).mp r |>.symm.trans d))
    exact Or.inr ⟨mem_sdiff.mpr ⟨h,k⟩,r⟩
  rintro (rfl|⟨v,h⟩)
  · exact ⟨e,b⟩
  exact ⟨(mem_sdiff.mp v).1,h⟩

theorem rigid_cut (h : x ∉ l) (w : y ∈ l) (p : f.Parallel x y i) (c : ℚ) :
    f.Rigid (x::l) (insert i t) ↔ (f.cut x y c).Rigid l t := by
  have g (a : α) (b : a ∈ l) : pinch x y a=a := by
    have d : a ≠ x := by rintro rfl; exact h b
    simp [pinch,d]
  constructor
  · intro r u m a b q z
    have k (j : ι) (v : j ∈ insert i t) : u (pinch x y (f.a j)) = u (pinch x y (f.b j)) := by
      rcases mem_insert.mp v with rfl|l
      · rcases p with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,pinch]
      exact m j l
    have e := r (u ∘ pinch x y) k a (List.mem_cons_of_mem _ b) q (List.mem_cons_of_mem _ z)
    simpa [g _ b,g _ z] using e
  intro r u m a b q z
  have g₁ := m i (mem_insert_self _ _)
  have g₂ : u x=u y := by
    rcases p with ⟨a,b⟩|⟨a,b⟩
    · simpa [a,b] using g₁
    simpa [a,b] using g₁.symm
  have g₃ (j : ι) (v : j ∈ t) :
      u ((f.cut x y c).a j) = u ((f.cut x y c).b j) := by
    simp only [cut,Function.comp_apply,same_pinch _ g₂]
    exact m _ (mem_insert_of_mem v)
  have g₄ (a : α) (b : a ∈ x::l) : u a=u y := by
    rcases List.mem_cons.mp b with rfl|v
    · exact g₂
    exact r u g₃ _ v _ w
  exact (g₄ _ b).trans (g₄ _ z).symm

theorem cut_vertex (s : f.Simple) (h : x ∉ l) (w : y ∈ l) (m : i ∈ f.bunch x y)
    (v : t ∈ (f.cut x y (f.offset x i)).vertices l) : insert i t ∈ f.vertices (x::l) := by
  obtain ⟨r,P,p⟩ := mem_vertices.mp v
  have n : x≠y := by rintro rfl; contradiction
  exact mem_vertices.mpr ⟨(rigid_cut h w (mem_bunch.mp m).2 _).mpr r,
    _,(cut_tight s n m P).trans (congrArg (insert i) p)⟩

theorem cut_avoid (m : i ∈ f.bunch x y)
    (v : t ∈ (f.cut x y (f.offset x i)).vertices l) : i ∉ t := by
  obtain ⟨_,P,rfl⟩ := mem_vertices.mp v
  intro p
  exact (mem_sdiff.mp (mem_filter.mp p).1).2 m

theorem cut_surj (s : f.Simple) (h : x ∉ l) (w : y ∈ l) (m : i ∈ f.bunch x y)
    (v : t ∈ f.vertices (x::l)) (e : i ∈ t) :
    ∃ t' ∈ (f.cut x y (f.offset x i)).vertices l, insert i t'=t := by
  obtain ⟨r,P,rfl⟩ := mem_vertices.mp v
  have n : x≠y := by rintro rfl; contradiction
  have p : P x-P y=f.offset x i := ((mem_bunch.mp m).2.zero n).mp (mem_filter.mp e).2
  have k := cut_tight s n m P
  rw [lift_same P p] at k
  rw [k] at r
  exact ⟨_,mem_vertices.mpr ⟨(rigid_cut h w (mem_bunch.mp m).2 _).mp r,P,rfl⟩,k.symm⟩

end Arrangement

end SP03.CaseFlow
end
