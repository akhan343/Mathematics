module
public import TR31.Integral

/-! A deterministic rule for the row and column lists. -/
@[expose] public section
noncomputable section
namespace TR31.Integral
variable {p N s k : ℕ}

abbrev Indices (p N s k : ℕ) := (Fin k → Rows p N) × (Fin k → Param p N s)

def rowCode (I : Rows p N) : Fin (N^p) :=
  finFunctionFinEquiv (fun a => Set.powersetCard.ofFinEmbEquiv.symm I a)

def label (v : Indices p N s k) : ℕ :=
  (finFunctionFinEquiv (fun i => finProdFinEquiv
    (rowCode (v.1 i), position p N s (v.2 i)))).val

theorem label_inj : Function.Injective (@label p N s k) := by
  intro v w hv
  have h := finFunctionFinEquiv.injective (Fin.ext hv :
    finFunctionFinEquiv (fun i => finProdFinEquiv (rowCode (v.1 i), position p N s (v.2 i))) =
    finFunctionFinEquiv (fun i => finProdFinEquiv (rowCode (w.1 i), position p N s (w.2 i))))
  have e := fun i => finProdFinEquiv.injective (congrFun h i)
  apply Prod.ext
  · funext i
    apply Set.powersetCard.ofFinEmbEquiv.symm.injective
    have r : rowCode (v.1 i) = rowCode (w.1 i) := congrArg Prod.fst (e i)
    ext a
    exact congrArg Fin.val (congrFun (finFunctionFinEquiv.injective r) a)
  · funext i
    exact (position p N s).injective (congrArg Prod.snd (e i))

def value (v : Indices p N s k) : ℤ := minor (frames p N s k) v.1 v.2

def First (v : Indices p N s k) : Prop :=
  value v ≠ 0 ∧ ∀ w : Indices p N s k, value w ≠ 0 → label v ≤ label w

theorem existsUnique_first (p N s k : ℕ) (h : secRank p N s = k) :
    ∃! v : Indices p N s k, First v := by
  classical
  let S : Finset (Indices p N s k) := Finset.univ.filter (fun v => value v ≠ 0)
  have mem (v : Indices p N s k) : v ∈ S ↔ value v ≠ 0 := by simp [S]
  obtain ⟨r,c,hc⟩ := witness p N s k h
  have ne : S.Nonempty := ⟨(r,c),(mem _).2 hc⟩
  obtain ⟨v,hv,hle⟩ := S.exists_min_image label ne
  exact ⟨v,⟨(mem _).1 hv, fun w hw => hle w ((mem _).2 hw)⟩,
    fun w hw => label_inj (le_antisymm (hw.2 v ((mem _).1 hv)) (hle w ((mem _).2 hw.1)))⟩

#print axioms existsUnique_first
end TR31.Integral
