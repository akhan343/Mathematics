module
public import SP03.WindowOperators

/-! The rank test is sound for arbitrary systems, and succeeds for
every sufficiently large word degree and then all sufficiently
large multiplier degrees when the coordinate ring is finite. -/
@[expose] public section
noncomputable section
namespace SP03.Window
open MvPolynomial Module Submodule Certificate
variable {ι ρ K : Type} [Field K] {p : ρ → P ι K} {d h : ℕ} {B : Space ι K}

theorem full_span (small : B ≤ words ι K d)
    (reduce : words ι K (d+1) ≤ B ⊔ rows p h) :
    B ⊔ relations p = ⊤ := by
  let S := B ⊔ relations p
  have incl : words ι K (d+1) ≤ S := reduce.trans (sup_le_sup le_rfl (rows_le p h))
  apply top_unique
  intro x hx
  clear hx
  change x ∈ S
  induction x using MvPolynomial.induction_on with
  | C c =>
    rw [← mul_one (C c),← MvPolynomial.smul_eq_C_mul]
    exact S.smul_mem _ (incl (one_word _))
  | add _ _ i j => exact S.add_mem i j
  | mul_X x i h =>
    obtain ⟨y,b,z,r,rfl⟩ := mem_sup.mp h
    rw [mul_comm, mul_add]
    exact S.add_mem (incl (times (small b) i))
      (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ r))

def toAlg (B : Space ι K) (p : ρ → P ι K) : B →ₗ[K] Alg p :=
  (proj p).toLinearMap.comp B.subtype

theorem complement (a : Disjoint B (relations p)) (b : B ⊔ relations p = ⊤) :
    Nonempty (B ≃ₗ[K] Alg p) := by
  have j : Function.Injective (toAlg B p) := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro x hx
    have k : (x:P ι K) ∈ relations p := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact Subtype.ext (Submodule.disjoint_def.mp a _ x.property k)
  have s : Function.Surjective (toAlg B p) := by
    intro q
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (Ideal.span (Set.range p)) q
    obtain ⟨y,h,z,l,rfl⟩ := mem_sup.mp (show x ∈ B ⊔ relations p by rw [b]; trivial)
    refine ⟨⟨y,h⟩,?_⟩
    change proj p y=proj p (y+z)
    have e : proj p z=0 := Ideal.Quotient.eq_zero_iff_mem.mpr l
    rw [map_add,e,add_zero]
  exact ⟨LinearEquiv.ofBijective _ ⟨j,s⟩⟩

def increment (p : ρ → P ι K) (d h : ℕ) := gain (words ι K d) (rows p h)

variable [Fintype ι] [Fintype ρ]

theorem sound (deg : ∀ i, p i ∈ words ι K (d+2))
    (check : increment p (d+1) h = increment p d (h+1)) :
    Module.Finite K (Alg p) ∧ finrank K (Alg p)=increment p d (h+1) := by
  let : Module.Finite K (words ι K (d+1)) := Module.Finite.iff_fg.mpr (fg_words _)
  let : Module.Finite K (rows p (h+1)) := Module.Finite.iff_fg.mpr (fg_rows _)
  obtain ⟨B,s,b,r,f⟩ := agreement
    (show words ι K d ≤ words ι K (d+1) from increasing _ (Nat.le_succ _))
    (show rows p h ≤ rows p (h+1) from increasing _ (Nat.le_succ _)) check
  let : Module.Finite K B := Module.Finite.iff_fg.mpr ((fg_words _).of_le s)
  obtain ⟨e⟩ := complement (no_more_relations s b r deg) (full_span s r)
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,e.finrank_eq.symm.trans f⟩

theorem increment_exact (a : Disjoint B (relations p)) (b : B ⊔ relations p=⊤)
    (s : B ≤ words ι K d) (k : words ι K d ⊓ relations p ≤ rows p h) :
    increment p d h=finrank K (Alg p) := by
  let : Module.Finite K (words ι K d) := Module.Finite.iff_fg.mpr (fg_words _)
  let : Module.Finite K (rows p h) := Module.Finite.iff_fg.mpr (fg_rows _)
  obtain ⟨e⟩ := complement a b
  have l : words ι K d ≤ B ⊔ rows p h := by
    have u := sup_inf_assoc_of_le (relations p) s
    rw [b,top_inf_eq,inf_comm] at u
    exact u.le.trans (sup_le_sup le_rfl k)
  exact (of_span s (a.mono_right (rows_le p h)) l).trans e.finrank_eq

theorem terminates (p : ρ → P ι K) [Module.Finite K (Alg p)] :
    ∃ d₀, ∀ d ≥ d₀, (∀ i, p i ∈ words ι K (d+2)) ∧
      ∃ h₀, ∀ h ≥ h₀, increment p (d+1) h=increment p d (h+1) := by
  obtain ⟨B,c⟩ := (relations p).exists_isCompl
  obtain ⟨e⟩ := complement c.symm.disjoint c.symm.sup_eq_top
  have f : B.FG := Module.Finite.iff_fg.mp (Module.Finite.of_injective e.toLinearMap e.injective)
  obtain ⟨a,k⟩ := truncate (f:=words ι K) (increasing _) (f.sup (fg_rows (p:=p) 0))
    (by rw [words_all]; exact le_top)
  refine ⟨a,fun d ad => ?_⟩
  have s : B ≤ words ι K d := le_sup_left.trans (k.trans (increasing _ ad))
  have u : rows p 0 ≤ words ι K (d+2) :=
    le_sup_right.trans (k.trans (increasing _ (by omega : a ≤ d+2)))
  refine ⟨fun i => u (base_row i 0),?_⟩
  obtain ⟨b,v⟩ := truncate (f:=rows p) (increasing _)
    ((fg_words (ι:=ι) (K:=K) (d+1)).of_le (inf_le_left (b:=relations p)))
    (by rw [rows_all]; exact inf_le_right)
  refine ⟨b,fun h bh => ?_⟩
  have st : words ι K d ≤ words ι K (d+1) := increasing _ (Nat.le_succ _)
  have hh := v.trans (show rows p b ≤ rows p h from increasing _ bh)
  exact (increment_exact c.symm.disjoint c.symm.sup_eq_top (s.trans st) hh).trans
    (increment_exact c.symm.disjoint c.symm.sup_eq_top s
      ((inf_le_inf st le_rfl).trans (hh.trans (increasing _ (Nat.le_succ h))))).symm
end SP03.Window
end
