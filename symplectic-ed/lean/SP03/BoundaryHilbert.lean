module
public import SP03.WindowCompleteness

/-! A last-degree comparison with the hyperplane at infinity. The row space
contains whole multiples, including all their lower terms. -/
@[expose] public section
noncomputable section
namespace SP03.Window.Boundary
open Module Submodule Certificate
variable {ι ρ K : Type} [Field K] {p : ρ → P ι K} {d : ℕ}

def affineDim (p : ρ → P ι K) (d : ℕ) :=
  finrank K ((words ι K d).map (proj p).toLinearMap)
def total (p : ρ → P ι K) (d : ℕ) := increment p (d+2) d
def infinity (p : ρ → P ι K) (d : ℕ) :=
  gain (words ι K (d+2)) (words ι K (d+1) ⊔ rows p d)

theorem split (p : ρ → P ι K) (d : ℕ) [Finite ι] [Finite ρ] :
    total p d=increment p (d+1) d + infinity p d := by
  let A := words ι K (d+1)
  let B := words ι K (d+2)
  let R := rows p d
  let : Module.Finite K R := Module.Finite.iff_fg.mpr (fg_rows _)
  let : Module.Finite K A := Module.Finite.iff_fg.mpr (fg_words _)
  let : Module.Finite K B := Module.Finite.iff_fg.mpr (fg_words _)
  have j : A ≤ B := increasing _ (Nat.le_succ _)
  have a := Submodule.finrank_mono (le_sup_right : R ≤ A ⊔ R)
  have b := Submodule.finrank_mono (sup_le_sup j (le_refl R))
  change gain B R = gain A R + gain B (A ⊔ R)
  rw [gain,gain,gain,← sup_assoc, sup_eq_left.mpr j]
  omega

theorem representatives (p : ρ → P ι K) (d : ℕ) :
    ∃ B : Space ι K, B ≤ words ι K d ∧ Disjoint B (relations p) ∧
      finrank K B = affineDim p d := by
  obtain ⟨B,b,h,e⟩ := piece (words ι K d) (relations p)
  refine ⟨B,b,h,?_⟩
  let T := (words ι K d).map (proj p).toLinearMap
  let L : B →ₗ[K] T := (toAlg B p).codRestrict T (fun x => ⟨x.val,b x.property,rfl⟩)
  have j : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x y
    have r : x.val ∈ relations p :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val y)
    exact Subtype.ext (Submodule.disjoint_def.mp h _ x.property r)
  have s : Function.Surjective L := by
    rintro ⟨_,x,h,rfl⟩
    rw [← e] at h
    obtain ⟨y,u,z,k,rfl⟩ := mem_sup.mp h
    refine ⟨⟨y,u⟩,Subtype.ext ?_⟩
    change proj p y=proj p (y+z)
    have q : proj p z=0 := Ideal.Quotient.eq_zero_iff_mem.mpr k.2
    rw [map_add,q,add_zero]
  exact (LinearEquiv.ofBijective L ⟨j,s⟩).finrank_eq

theorem bound [Finite ι] [Finite ρ] (p : ρ → P ι K) (d : ℕ) :
    affineDim p (d+1) + infinity p d ≤ total p d := by
  obtain ⟨B,b,h,e⟩ := representatives p (d+1)
  let R := rows p d
  let V := words ι K (d+1)
  let : Module.Finite K R := Module.Finite.iff_fg.mpr (fg_rows _)
  let : Module.Finite K V := Module.Finite.iff_fg.mpr (fg_words _)
  let : Module.Finite K B := Module.Finite.iff_fg.mpr ((fg_words _).of_le b)
  have i := B.finrank_sup_add_finrank_inf_eq R
  rw [(h.mono_right (rows_le p d)).eq_bot,finrank_bot,add_zero] at i
  have j := Submodule.finrank_mono (sup_le_sup b (le_refl R))
  rw [split,← e]
  apply Nat.add_le_add_right
  change finrank K B ≤ gain V R
  rw [gain]
  exact Nat.le_sub_of_add_le (i.symm.le.trans j)

end SP03.Window.Boundary
end
