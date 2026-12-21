module
public import SP03.TriangleUnique

/-! Reassembling the free locus and proving the third generic degree. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


namespace Sym
def sign3 (x : Xs ℂ) := (sbit (x 0 (0,0)),sbit (x 0 (1,0)),sbit (x 1 (0,0)))

theorem same {c : Config.Factors B ℂ} {x y} (t : cfg.on x) (v : cfg.on y)
    (b : cfg.rule x c) (f : cfg.rule y c)
    (e : cfg.tri x=cfg.tri y) (z : sign3 x=sign3 y) : x=y := by
  have h := Config.sq_eq t v b f e
  have a := Series.Gauge.Slice.Four.decode (h 0 0) (Prod.mk.inj z).1
  have k := (Prod.mk.inj z).2
  have m := Series.Gauge.Slice.Four.decode (h 0 1) (Prod.mk.inj k).1
  have n := Series.Gauge.Slice.Four.decode (h 1 0) (Prod.mk.inj k).2
  apply Config.unique t v e _ n
  intro i
  rcases bits i with rfl|rfl
  · exact a
  · exact m

theorem canonical (s : Place) : Nat.card (Part s (fun x => double x 0 0 0)) ≤ 8 := by
  obtain ⟨p,r,v,w⟩ := repr s
  have k := s.indep
  rw [← r] at k
  apply sub_count (Q:=fun x => cfg.on x ∧ cfg.rule x p.factors)
  · intro X h t
    rw [← r] at h t ⊢
    exact ⟨on t,rule k w h (on t)⟩
  refine bound (unique r v w) _ sign3 cfg.tri ?_ (fun _ _ a b => same a.1 b.1 a.2 b.2)
  intro X h t
  rw [← r] at h t ⊢
  exact Config.valid k h goodCfg t.1 t.2
end Sym

theorem mixed_count (s : Place) (a b t : B) :
    Nat.card (Part s (fun x => double x a b t)) ≤ 8 :=
  (compare a b t s).trans (Sym.canonical s)

theorem total_parts {A : Type} [Fintype A] (s : Place) (P : A → Xs ℂ → Prop) (n : ℕ)
    (h : ∀ a, Nat.card (Part s (P a)) ≤ n) :
    Nat.card (Σ a, Part s (P a)) ≤ Fintype.card A * n := by
  classical
  let := Census.finite_diag (by decide) s.indep
  let := fun a => Fintype.ofFinite (Part s (P a))
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    (Finset.sum_le_sum (s:=Finset.univ) (f:=fun a => Fintype.card (Part s (P a)))
      (g:=fun _ => n) (fun a _ => by simpa only [Nat.card_eq_fintype_card] using h a))

abbrev Singles (s : Place) := Σ i : C × C, Part s (fun x => sparse x i.1 i.2)
abbrev Doubles (s : Place) := Σ i : B × B × B, Part s (fun x => double x i.1 i.2.1 i.2.2)
abbrev Cases (s : Place) := Part s full ⊕ Singles s ⊕ Doubles s

def forget (s : Place) : Cases s → Pt s :=
  Sum.elim Subtype.val (Sum.elim (fun t => t.2.val) (fun t => t.2.val))

theorem covers (s : Place) : Function.Surjective (forget s) := by
  intro X
  rcases classify s X.val.property X.property with t|⟨a,b,t⟩|⟨a,b,c,t⟩
  · exact ⟨.inl ⟨X,t⟩,rfl⟩
  · exact ⟨.inr (.inl ⟨(a,b),X,t⟩),rfl⟩
  · exact ⟨.inr (.inr ⟨(a,b,c),X,t⟩),rfl⟩

theorem open_bound (s : Place) : Nat.card (Pt s) ≤ 384 := by
  let := Census.finite_diag (by decide) s.indep
  have a : Nat.card (Singles s) ≤ 256 :=
    total_parts (A:=C×C) s (fun i x => sparse x i.1 i.2) 16 (fun i => singleton_count s _ _)
  have b : Nat.card (Doubles s) ≤ 64 :=
    total_parts (A:=B×B×B) s (fun i x => double x i.1 i.2.1 i.2.2) 8
      (fun i => mixed_count s _ _ _)
  apply (Nat.card_le_card_of_surjective _ (covers s)).trans
  rw [Cases,Nat.card_sum,Nat.card_sum]
  have h := full_count s
  omega

theorem degree_three : GenericCount 3 544 := by
  obtain ⟨s⟩ := obtain_place
  rw [Census.three_iff s.indep,Census.exceptional s.indep]
  exact Nat.add_le_add_left (open_bound s) 160

theorem ed_three : edDegree 3 = 544 := generic_iff_degree.mp degree_three

open Series Series.Gauge.Plane in
theorem centre_three : centreCount 3 3 = 280 := by
  have h := remaining_three
  rw [ed_three] at h
  omega

end SP03.Triple.Triangle
