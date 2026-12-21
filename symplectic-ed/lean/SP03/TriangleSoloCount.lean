module
public import SP03.TriangleTable
public import SP03.FourCode

/-! Two signs suffice over each point of a singleton chart. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


open Series.Gauge.Slice.Four (decode)
abbrev sbit := Series.Gauge.Slice.Four.bit
open SparseTable
theorem sparseLimit (s : Place) (a b : C) : Limit (sparseChart a b) (sparseData s.d a b) 4 := by
  rcases cols a with rfl|rfl|rfl|rfl <;> rcases cols b with rfl|rfl|rfl|rfl
  · exact four (sparseFit s _ _) eq0 ok0
  · exact four (sparseFit s _ _) eq1 ok1
  · exact four (sparseFit s _ _) eq2 ok2
  · exact four (sparseFit s _ _) eq3 ok3
  · exact four (sparseFit s _ _) eq4 ok4
  · exact four (sparseFit s _ _) eq5 ok5
  · exact four (sparseFit s _ _) eq6 ok6
  · exact four (sparseFit s _ _) eq7 ok7
  · exact four (sparseFit s _ _) eq8 ok8
  · exact four (sparseFit s _ _) eq9 ok9
  · exact four (sparseFit s _ _) eq10 ok10
  · exact four (sparseFit s _ _) eq11 ok11
  · exact four (sparseFit s _ _) eq12 ok12
  · exact four (sparseFit s _ _) eq13 ok13
  · exact four (sparseFit s _ _) eq14 ok14
  · exact four (sparseFit s _ _) eq15 ok15

abbrev Pt (s : Place) := Census.OpenPts s.d
abbrev get {s : Place} (X : Pt s) := coord s.d X.val.val
abbrev Part (s : Place) (P : Xs ℂ → Prop) := {X : Pt s // P (get X)}
variable {T G : Type} {s : Place}
theorem bound {H : Chart T} {f : Data ℂ} {n : ℕ} (k : Limit H f n)
    (P : Xs ℂ → Prop) [Fintype G] (code : Xs ℂ → G) (v : Xs ℂ → T → ℂ)
    (valid : ∀ X : ComplexMat 3, critical (diagonal s.d) X → P (coord s.d X) →
      Valid H f (Sum.elim (diagOf X) (v (coord s.d X))))
    (same : ∀ x y, P x → P y → v x=v y → code x=code y → x=y) :
    Nat.card (Part s P) ≤ n*Fintype.card G := by
  obtain ⟨S,t,a,b⟩ := k
  let Y (p : Part s P) : Z T → ℂ := Sum.elim (diagOf p.val.val.val) (v (get p.val))
  have q (p : Part s P) : Valid H f (Y p) := valid _ p.val.val.property p.property
  let F (p : Part s P) : ↥S × G :=
    (⟨firstKey (Y p),a _ (q p)⟩,code (get p.val))
  have h : Function.Injective F := by
    intro i j e
    have l := b _ _ (q i) (q j) (congrArg (fun p => p.1.val) e)
    refine Subtype.ext (Subtype.ext (Subtype.ext (recover s.indep i.val.val.property
      j.val.val.property (funext fun r => congrFun l (.inl r)) ?_)))
    exact same _ _ i.property j.property (funext fun r => congrFun l (.inr r)) (congrArg Prod.snd e)
  exact (Nat.card_le_card_of_injective _ h).trans (by
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_coe]; exact Nat.mul_le_mul_right _ t)

def twoSigns (a b : C) (x : Xs ℂ) := (sbit (solo x a b 0),sbit (solo x a b 1))

theorem solo_unique (a b : C) (x y : Xs ℂ) (u : sparse x a b) (v : sparse y a b)
    (eq : ratio x a b=ratio y a b) (n : twoSigns a b x=twoSigns a b y) : x=y := by
  have q (i) : solo x a b i ^ 2=solo y a b i ^ 2 := by rw [← u.square,← v.square,eq]
  have h := decode (q 0) (Prod.mk.inj n).1
  have k := decode (q 1) (Prod.mk.inj n).2
  have p : solo x a b 2=solo y a b 2 := by
    have z : solo x a b 1 * solo x a b 2 / solo x a b 0 =
        solo y a b 1 * solo y a b 2 / solo y a b 0 := congrFun eq 0
    rw [h,k] at z
    exact mul_left_cancel₀ (v.nz 1) ((div_left_inj₀ (v.nz 0)).mp z)
  funext i c
  by_cases e : c=single a b i
  · subst c; change solo x a b i=solo y a b i; fin_cases i <;> assumption
  rw [not_ne_iff.mp (fun r => e ((u _ _).mp r)),not_ne_iff.mp (fun r => e ((v _ _).mp r))]

theorem singleton_count (s : Place) (a b : C) :
    Nat.card (Part s (fun x => sparse x a b)) ≤ 16 :=
  bound (sparseLimit s a b) _ (twoSigns a b) (fun x => ratio x a b)
    (fun _ h t => sparse_valid s.indep h t) (solo_unique a b)

end SP03.Triple.Triangle
