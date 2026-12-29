module
public import FR11.RotationRank

/-! # Products of inputs with different rotation frequencies -/

@[expose] public section
noncomputable section
namespace FR11.Rotation
open Fan Module

variable {m : ℕ} {A : Family ℝ 7 m} {T : Module.End ℝ (Vec 7)} {S : Module.End ℝ (Vec m)}

def Equivariant (A : Family ℝ 7 m) (T : Module.End ℝ (Vec 7)) (S : Module.End ℝ (Vec m)) : Prop :=
  ∀ x y, S (B A x y) = B A (T x) y + B A x (T y)

def low (T : Module.End ℝ (Vec 7)) :=
  Submodule.span ℝ {x | ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ x ∈ mode T a}

def D (S : Module.End ℝ (Vec m)) := S.comp S + (4 : ℝ) • LinearMap.id

theorem square (h : Equivariant A T S) {x y : Vec 7} {a b : ℝ}
    (hx : x ∈ mode T a) (hy : y ∈ mode T b) :
    S (S (B A x y)) = (-a-b) • B A x y + (2:ℝ) • B A (T x) (T y) := by
  simp only [h x y,map_add,h (T x) y,h x (T y),mem.mp hx,mem.mp hy,map_smul,LinearMap.smul_apply]
  module

theorem mixed (h : Equivariant A T S) {x y : Vec 7} {a b : ℝ}
    (_ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b < 1)
    (hx : x ∈ mode T a) (hy : y ∈ mode T b) :
    B A x y ∈ (D S).range := by
  let c := (4-a-b)^2 - 4*a*b
  have hc : 0 < c := by
    dsimp [c]
    nlinarith [show a*b ≤ 1 from (mul_le_of_le_one_left hb ha').trans hb'.le,
      sq_nonneg (2-a-b)]
  rw [← (D S).range.smul_mem_iff hc.ne']
  refine ⟨(4-a-b) • B A x y - (2:ℝ) • B A (T x) (T y), ?_⟩
  rw [map_sub,map_smul,map_smul]
  simp only [D,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.id_apply,
    square h hx hy,square h (stable _ hx) (stable _ hy),mem.mp hx,mem.mp hy,
    map_smul,c]
  module

theorem low_right (h : Equivariant A T S) {x y : Vec 7} {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : x ∈ mode T a) (hy : y ∈ low T) :
    B A x y ∈ (D S).range := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b,hb,hb',hy⟩ := hy
    exact mixed h ha ha' hb hb' hx hy
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

theorem low_mixed (h : Equivariant A T S) (hc : mode T 1 ⊔ low T = ⊤)
    (x : Vec 7) {y : Vec 7} (hy : y ∈ low T) :
    B A x y ∈ (D S).range := by
  have hx : x ∈ mode T 1 ⊔ low T := by rw [hc]; exact Submodule.mem_top
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,LinearMap.add_apply]
  apply Submodule.add_mem _ (low_right h zero_le_one le_rfl hu hy)
  clear hu hx
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,ha,ha',hv⟩ := hv
    exact low_right h ha ha'.le hv hy
  | zero => rw [map_zero,LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add v w _ _ hv hw => rw [map_add,LinearMap.add_apply]; exact Submodule.add_mem _ hv hw
  | smul a v _ hv => rw [map_smul,LinearMap.smul_apply]; exact Submodule.smul_mem _ _ hv

theorem doubled (hs : ∀ j, (A j).IsHermitian) (h : Equivariant A T S)
    {x : Vec 7} (hx : x ∈ mode T 1) :
    B A x (T x) ∈ mode S 4 := by
  rw [mem,square h hx (stable _ hx),mem.mp hx,map_smul,comm hs (T x) x]
  module

theorem two (hs : ∀ j, (A j).IsHermitian) (hr : Retrieves A)
    (h : Equivariant A T S) (ht : mode T 1 ≠ ⊥) : 2 ≤ finrank ℝ (mode S 4) := by
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
  have hn : T x ≠ 0 := by
    intro he
    have hh := mem.mp hx
    simp [he,hne] at hh
  exact two_of_mem (by norm_num) (doubled hs h hx) (nonzero hs hr hne hn)

theorem six (hs : ∀ j, (A j).IsHermitian) (hr : Retrieves A)
    (h : Equivariant A T S) (hu : 6 ≤ finrank ℝ (mode T 1))
    {z : Vec 7} (hz : z ≠ 0) (hf : T z = 0) : 16 ≤ m := by
  let G := S.comp (S.comp (D S))
  have hzero (x : Vec 7) (hx : x ∈ mode T 1) (y : Vec 7) (hy : y ∈ mode T 1) :
      B A x y ∈ G.ker := by
    simp only [G,D,LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.id_apply,square h hx hy,map_add,map_smul,
      square h (stable _ hx) (stable _ hy),mem.mp hx,mem.mp hy]
    module
  have hd := subspace_bound (r := 4) hs hr le_rfl (show 4+1 ≤ finrank ℝ (mode T 1) by omega)
    hu hzero 1 rfl
  have hj (x : mode T 1) : B A z x ∈ G.range := by
    have h₁ : S (S (B A z x)) = -(B A z x) := by
      simp only [h z x,hf,map_zero,LinearMap.zero_apply,zero_add,h z (T x),mem.mp x.property,map_smul]
      module
    refine ⟨(-1/3 : ℝ) • B A z x, ?_⟩
    rw [map_smul]
    simp only [G,D,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.id_apply,h₁,map_add,map_smul,map_neg]
    module
  let f := ((B A z).comp (mode T 1).subtype).codRestrict G.range hj
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    by_contra hn
    exact nonzero hs hr hz hn (congrArg Subtype.val hx)
  have hi' := LinearMap.finrank_le_finrank_of_injective hi
  have hd' := G.finrank_range_add_finrank_ker
  rw [show finrank ℝ (Vec m) = m by simp [Vec]] at hd'
  omega

#print axioms low_mixed
#print axioms six

end FR11.Rotation
