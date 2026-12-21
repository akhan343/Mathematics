module
public import SP03.Certificate

/-! Two nested pairs of finite-dimensional subspaces. Agreement of
the two rank increments produces a common set of representatives. -/
@[expose] public section
noncomputable section
namespace SP03.Window
open Module Submodule
variable {K A : Type} [Field K] [AddCommGroup A] [Module K A]
variable {U V R S B : Submodule K A}

def gain (V R : Submodule K A) := finrank K (V ⊔ R : Submodule K A) - finrank K R

theorem piece (U S : Submodule K A) :
    ∃ B : Submodule K A, B ≤ U ∧ Disjoint B S ∧ B ⊔ (U ⊓ S) = U := by
  obtain ⟨T,h⟩ := (U ⊓ S).exists_isCompl
  refine ⟨T ⊓ U,inf_le_right,?_,?_⟩
  · rw [disjoint_iff_inf_le,inf_assoc]
    exact h.symm.disjoint.le_bot
  · rw [sup_comm,← sup_inf_assoc_of_le T (inf_le_left : U ⊓ S ≤ U),h.sup_eq_top,top_inf_eq]

theorem of_span [Module.Finite K V] [Module.Finite K R]
    (l : B ≤ V) (dis : Disjoint B R) (e : V ≤ B ⊔ R) : gain V R = finrank K B := by
  let : Module.Finite K B := Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp ‹Module.Finite K V›).of_le l)
  have eq : V ⊔ R = B ⊔ R := le_antisymm (sup_le e le_sup_right) (sup_le_sup l le_rfl)
  have t := B.finrank_sup_add_finrank_inf_eq R
  rw [dis.eq_bot,finrank_bot,add_zero] at t
  rw [gain,eq,t,Nat.add_sub_cancel]

theorem agreement [Module.Finite K V] [Module.Finite K S]
    (l : U ≤ V) (k : R ≤ S) (h : gain V R = gain U S) :
    ∃ B : Submodule K A, B ≤ U ∧ Disjoint B S ∧ V ≤ B ⊔ R ∧ finrank K B = gain U S := by
  obtain ⟨B,b,bs,e⟩ := piece U S
  let : Module.Finite K U := Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp ‹Module.Finite K V›).of_le l)
  let : Module.Finite K R := Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp ‹Module.Finite K S›).of_le k)
  let : Module.Finite K B := Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp ‹Module.Finite K U›).of_le b)
  have d := of_span b bs (e.ge.trans (sup_le_sup_left inf_le_right B))
  refine ⟨B,b,bs,?_,d.symm⟩
  have f := B.finrank_sup_add_finrank_inf_eq R
  rw [(bs.mono_right k).eq_bot,finrank_bot,add_zero] at f
  have q := Submodule.finrank_mono (le_sup_right : R ≤ V ⊔ R)
  rw [gain,d] at h
  have eq : B ⊔ R = V ⊔ R :=
    Submodule.eq_of_le_of_finrank_le (sup_le_sup (b.trans l) le_rfl) (by omega)
  exact le_sup_left.trans eq.ge

theorem projection (dis : Disjoint B S) :
    ∃ r : A →ₗ[K] B, (∀ x : B, r x=x) ∧ ∀ x ∈ S, r x=0 := by
  have k : (S.mkQ.comp B.subtype).ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have q : (x:A) ∈ S := Submodule.Quotient.mk_eq_zero _ |>.mp hx
    exact Subtype.ext (Submodule.disjoint_def.mp dis x.val x.property q)
  obtain ⟨g,h⟩ := LinearMap.exists_leftInverse_of_injective _ k
  refine ⟨g.comp S.mkQ,fun x => LinearMap.congr_fun h x,fun x hx => ?_⟩
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr hx,map_zero]

theorem truncate {f : ℕ → Submodule K A} (h : Monotone f) (u : U.FG)
    (b : U ≤ ⨆ n, f n) : ∃ n, U ≤ f n := by
  rw [iSup] at b
  obtain ⟨_,⟨n,rfl⟩,c⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp
    ((fg_iff_compact _).mp u) (Set.range f) (Set.range_nonempty f) h.directed_le.directedOn_range b
  exact ⟨n,c⟩

end SP03.Window
end
