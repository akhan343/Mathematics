module
public import SP03.FlagCross

/-! Rank-nullity for the extension equations and the quotient by changes of lifts. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

open Module
variable {s t : Finset (Idx n)}

theorem test_half {A : ComplexMat n} (a : Aᵀ = -A) (s : Finset (Idx n)) (H : EndSpace n) :
    (∀ p : Cells s.card, both A H H (pick s p.val.1) (pick s p.val.2) = 0) ↔
      tangent A (coord s) (coord s) H H := by
  rw [tangent_coord]
  refine ⟨?_,fun h p => h _ (pick_mem _ _) _ (pick_mem _ _)⟩
  intro h i hi j hj
  let x := numbering s ⟨i,hi⟩
  let y := numbering s ⟨j,hj⟩
  have u : pick s x = i := by simp [x,pick]
  have v : pick s y = j := by simp [y,pick]
  rcases lt_trichotomy x y with l|l|l
  · simpa only [u,v] using h ⟨(x,y),l⟩
  · have eq : i=j := by rw [← u,← v,l]
    rw [eq,both_eq a,sub_self]
  · have b : both A H H j i=0 := by simpa only [u,v] using h ⟨(y,x),l⟩
    rw [both_eq a] at b ⊢
    exact sub_eq_zero.mpr (sub_eq_zero.mp b).symm

theorem ker_observe (s t : Finset (Idx n)) (d : Fin n → ℂ) :
    LinearMap.ker (observe s t d) =
      lifts (jd d) (std n ℂ) (-jd d) (coord s) (coord t) := by
  ext z
  rw [LinearMap.mem_ker,Prod.ext_iff,Prod.ext_iff,funext_iff,funext_iff,funext_iff]
  change (∀ p : Cells s.card, both (jd d) z.1 z.1 (pick s p.val.1) (pick s p.val.2)=0) ∧
      (∀ p : Cells t.card, both (std n ℂ) z.2 z.2 (pick t p.val.1) (pick t p.val.2)=0) ∧
      (∀ p : ↥s × ↥t, both (-jd d) z.1 z.2 p.1 p.2 = 0) ↔
      tangent (jd d) (coord s) (coord s) z.1 z.1 ∧
      tangent (std n ℂ) (coord t) (coord t) z.2 z.2 ∧
      tangent (-jd d) (coord s) (coord t) z.1 z.2
  rw [test_half (jd_skew d),test_half std_transpose,tangent_coord (-jd d)]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun p i hi j hj => p (⟨i,hi⟩,⟨j,hj⟩),fun p i => p _ i.1.property _ i.2.property⟩

abbrev Off (s : Finset (Idx n)) := ↥s × ↥(sᶜ) → ℂ

def outMap (s : Finset (Idx n)) : EndSpace n →ₗ[ℂ] Off s where
  toFun A p := A (ax p.1) p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem out_onto (s : Finset (Idx n)) : Function.Surjective (outMap s) := by
  intro b
  refine ⟨(Matrix.of fun i j => addOn s sᶜ b j i).toLin',?_⟩
  funext p
  simp [outMap,ax,Matrix.toLin'_apply,Function.swap,addOn,p.1.property,Finset.mem_compl.mp p.2.property]

theorem out_ker (s : Finset (Idx n)) (A : EndSpace n) :
    outMap s A = 0 ↔ preserves (coord s) A := by
  constructor
  · intro h
    refine from_axes ?_ (fun x hx i b => axis_mem (coord_stable s) hx b)
    intro i e j b
    exact congrFun h (⟨i,(coord_axis _ _).mp e⟩,⟨j,Finset.mem_compl.mpr b⟩)
  · intro h
    funext p
    exact h _ ((coord_axis _ _).mpr p.1.property) _ (Finset.mem_compl.mp p.2.property)


theorem rank_moves (s t : Finset (Idx n)) :
    finrank ℂ (Changes (coord s) (coord t)) =
      s.card*(2*n-s.card)+t.card*(2*n-t.card) := by
  let g := (outMap s).prodMap (outMap t)
  have e : Function.Surjective g := by
    rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := out_onto s a
    obtain ⟨y,rfl⟩ := out_onto t b
    exact ⟨(x,y),rfl⟩
  have k : LinearMap.ker g=vertical (coord s) (coord t) := by
    ext z
    rw [LinearMap.mem_ker,Prod.ext_iff]
    exact and_congr (out_ker _ _) (out_ker _ _)
  have w := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr e,finrank_top,k] at w
  have l := (vertical (coord s) (coord t)).finrank_quotient_add_finrank
  have z := Nat.add_right_cancel (l.trans w.symm)
  rw [z]
  simp [Off,Module.finrank_prod,two_mul,Idx]

theorem zero_lifts {D E F : ComplexMat n} {P Q : Plane n}
    (a : nullPlane D P P) (b : nullPlane E Q Q) (c : nullPlane F P Q) :
    vertical P Q ≤ lifts D E F P Q := by
  intro x h
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj
    rw [a _ (h.1 _ hi) _ hj,a _ hi _ (h.1 _ hj),add_zero]
  · intro i hi j hj
    rw [b _ (h.2 _ hi) _ hj,b _ hi _ (h.2 _ hj),add_zero]
  · intro i hi j hj
    rw [c _ (h.1 _ hi) _ hj,c _ hi _ (h.2 _ hj),add_zero]

theorem quotient_balance {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] (g : V →ₗ[ℂ] W) (u : Function.Surjective g)
    (L : Submodule ℂ V) (p : L ≤ LinearMap.ker g) :
    finrank ℂ W + finrank ℂ ((LinearMap.ker g).map L.mkQ) = finrank ℂ (V ⧸ L) := by
  let f := L.liftQ g p
  have hf : Function.Surjective f := by
    intro w
    obtain ⟨x,rfl⟩ := u w
    exact ⟨L.mkQ x,rfl⟩
  have k : LinearMap.ker f=(LinearMap.ker g).map L.mkQ := by
    ext x
    obtain ⟨v,rfl⟩ := L.mkQ_surjective x
    constructor
    · intro h; exact ⟨v,h,rfl⟩
    · rintro ⟨y,h,e⟩
      rw [← e]; exact h
  have w := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,k] at w
  exact w

theorem rank_total {d : Fin n → ℂ} (g : good d) {k : ℕ} (w : (s,t) ∈ lists n k) :
    2*Fintype.card (Cells k) + k*k +
      finrank ℂ (velocities (jd d) (std n ℂ) (-jd d) (coord s) (coord t)) =
        2*(k*(2*n-k)) := by
  obtain ⟨l,r,x,y,z⟩ := allowed.mp w
  have c : ∀ i j, (-jd d) i j=0 ↔ j ≠ i.swap := by
    intro i j; rw [Matrix.neg_apply,neg_eq_zero,jd_zero g]
  have h : vertical (coord s) (coord t) ≤ LinearMap.ker (observe s t d) := by
    rw [ker_observe]
    exact zero_lifts ((null_coord ..).mpr ((opp (jd_zero g) ..).mpr x))
      ((null_coord ..).mpr ((opp std_zero ..).mpr y))
      ((null_coord ..).mpr ((opp c ..).mpr z))
  have a := quotient_balance _ (observe_onto g z) _ h
  rw [ker_observe,rank_moves] at a
  change finrank ℂ (Observations s t) + finrank ℂ (velocities _ _ _ _ _) = _ at a
  simp only [Observations,Half,Mixed,Module.finrank_prod,Module.finrank_pi,Fintype.card_prod,
    Fintype.card_coe,l,r] at a
  omega

end SP03.Series.Flags
end
