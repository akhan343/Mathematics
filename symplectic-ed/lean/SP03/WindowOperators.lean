module
public import SP03.MacaulayRows

/-! From two equal rank increments to an exact representation of
the polynomial algebra on the common representatives. -/
@[expose] public section
noncomputable section
namespace SP03.Window
open MvPolynomial Module Submodule
variable {ι ρ K : Type} [Field K] {p : ρ → P ι K} {d h : ℕ} {B : Space ι K}

def action (r : P ι K →ₗ[K] B) (i : ι) : End K B :=
  r.comp ((LinearMap.mulLeft K (X i)).comp B.subtype)

theorem action_step (r : P ι K →ₗ[K] B) (idB : ∀ x : B, r x=x)
    (zero : ∀ x ∈ rows p (h+1), r x=0)
    (reduce : words ι K (d+1) ≤ B ⊔ rows p h)
    (i : ι) {x : P ι K} (hx : x ∈ words ι K (d+1)) :
    action r i (r x) = r (X i*x) := by
  obtain ⟨y,b,z,g,rfl⟩ := mem_sup.mp (reduce hx)
  have e : r y=⟨y,b⟩ := idB ⟨y,b⟩
  rw [map_add,e,zero z (increasing _ (Nat.le_succ _) g),add_zero,mul_add,
      map_add,zero _ (times g i),add_zero]
  rfl

theorem action_commute (r : P ι K →ₗ[K] B)
    (small : B ≤ words ι K d)
    (s : ∀ i : ι, ∀ x ∈ words ι K (d+1), action r i (r x)=r (X i*x)) :
    ∀ i j, Commute (action r i) (action r j) := by
  intro i j
  change action r i * action r j = action r j * action r i
  apply LinearMap.ext
  intro x
  have hx := small x.property
  change action r i (r (X j * x.val)) = action r j (r (X i * x.val))
  rw [s i _ (times hx j),s j _ (times hx i),mul_left_comm]

open scoped IsMulCommutative in
theorem action_rep (M : ι → End K B) (c : ∀ i j, Commute (M i) (M j)) :
    ∃ f : P ι K →ₐ[K] End K B, ∀ i, f (X i)=M i := by
  let S := Algebra.adjoin K (Set.range M)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact c i j)
  let v (i : ι) : S := ⟨M i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  refine ⟨S.val.comp (aeval v),fun i => ?_⟩
  rw [AlgHom.comp_apply,aeval_X]
  rfl

theorem on_words (r : P ι K →ₗ[K] B) (f : P ι K →ₐ[K] End K B)
    (s : ∀ i : ι, ∀ x ∈ words ι K (d+1), f (X i) (r x)=r (X i*x)) :
    ∀ n ≤ d+2, ∀ x ∈ words ι K n, f x (r 1)=r x := by
  let T : Space ι K := {
    carrier := {x | f x (r 1)=r x}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      simp only [Set.mem_ofPred_eq] at *
      rw [map_add,LinearMap.add_apply,hx,hy,map_add]
    smul_mem' := by
      intro a x hx
      simp only [Set.mem_ofPred_eq] at *
      rw [map_smul,LinearMap.smul_apply,hx,map_smul] }
  change ∀ n ≤ d+2, words ι K n ≤ T
  intro n l
  induction n with
  | zero =>
    apply Submodule.span_le.mpr
    rintro x (rfl : x = 1)
    change f 1 (r 1)=r 1
    rw [map_one]
    rfl
  | succ n ih =>
    have k := ih (by omega)
    apply grow_le k
    intro i x hx
    have z : f x (r 1)=r x := k hx
    change f (X i*x) (r 1)=r (X i*x)
    rw [map_mul,mul_apply_eq_comp,z]
    exact s i x (increasing _ (show n ≤ d+1 by omega) hx)

theorem no_more_relations [Fintype ρ] (small : B ≤ words ι K d)
    (dis : Disjoint B (rows p (h+1))) (reduce : words ι K (d+1) ≤ B ⊔ rows p h)
    (deg : ∀ i, p i ∈ words ι K (d+2)) : Disjoint B (relations p) := by
  obtain ⟨r,t,z⟩ := projection dis
  have a (i : ι) (x : P ι K) (hx : x ∈ words ι K (d+1)) :=
    action_step r t z reduce i hx
  obtain ⟨f,e⟩ := action_rep _ (action_commute r small a)
  have g := on_words r f (d:=d) (fun i x hx => e i ▸ a i x hx) (d+2) le_rfl
  have v (i : ρ) : f (p i) (r 1)=0 := (g _ (deg i)).trans (z _ (base_row _ _))
  apply Submodule.disjoint_def.mpr
  intro x b k
  have y : f x (r 1)=0 := by
    obtain ⟨u,w⟩ := Ideal.mem_span_range_iff_exists_fun.mp k
    rw [← w,map_sum,LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [map_mul,mul_apply_eq_comp,v,map_zero]
  rw [g _ (increasing _ (show d ≤ d+2 by omega) (small b))] at y
  exact congrArg Subtype.val ((t ⟨x,b⟩).symm.trans y)

end SP03.Window
end
