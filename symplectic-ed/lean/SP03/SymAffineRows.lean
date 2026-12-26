module
public import SP03.SymAffineClosure
public import SP03.SymAffineSign
public import SP03.SymAffineData
public import SP03.SymAffineWords
public import SP03.SymRankResult

/-! This file reduces the two affine hypotheses to explicit polynomial
row inclusions in the 32-variable chart. No selected vectors, dimensions,
or products in a quotient algebra occur in the input. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber
open Series.Gauge.Plane.Pole.Compress MvPolynomial Module
open _root_.SP03.SymmetricCut.Compressed.Pencil
set_option maxHeartbeats 2000000

def decode : ℕ → ℕ → List Var
  | 0,_ => []
  | d+1,w =>
    let t := decode d (w / 64)
    if w%64 = 0 then t else (⟨(w%64-1)%32,by omega⟩ : Var) :: t

theorem decode_length (d w : ℕ) : (decode d w).length ≤ d := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    have a := ih (w/64)
    simp only [decode]
    split <;> simp <;> omega

def unpack {n : ℕ} (d : ℕ) (a : Array ℕ) (i : Fin n) :=
  word (decode d (SymHidden.row a i.val))

abbrev low : Fin 3423 → S := unpack 5 Words.low
abbrev high : Size → S := unpack 6 Words.high
abbrev u : Size → S := unpack 5 Words.u
abbrev v : Pivot → S := unpack 5 Words.v

/-- All quadratic multiples by words of length at most four. -/
def full : Submodule k S := Window.rows (Residue.quad Marked.chart) 4
/-- In the affine algebra a degree-six consequence whose top part
vanishes can be multiplied once more. -/
def recycled : Submodule k S := Window.refineRows full 5

theorem recycled_zero : recycled ≤ LinearMap.ker image := by
  have r := Residue.quad_zero Marked.chart two
  have h : full ≤ Window.relations (Residue.quad Marked.chart) := Window.rows_le _ _
  have z : recycled ≤ Window.relations (Residue.quad Marked.chart) :=
    sup_le h (Window.grow_le (inf_le_left.trans h)
      (fun _ _ hx => Ideal.mul_mem_left _ _ (h hx.1)))
  intro y hy
  have e : q y = 0 := r (z hy)
  change π (q y) = 0
  rw [e,map_zero]

def collapsed : Submodule k S := listSpan k low ⊔ recycled
def total : Submodule k S := collapsed ⊔ listSpan k high

def Covers (d : ℕ) (V : Submodule k S) : Prop :=
  ∀ l : List Var, l.Pairwise (· ≤ ·) → l.length ≤ d →
    jointWord l = true → word l ∈ V

def Products {n : ℕ} (i : Fin 11) (b : Fin n → S) (M : Matrix (Fin n) Size k) : Prop :=
  ∀ j, X (Marked.anchor i) * b j - applyRow M high j ∈ collapsed

structure Checks : Prop where
  five : Covers 5 collapsed
  six : Covers 6 total
  xu : Products 0 u First.table
  yu : Products 1 u (SymHidden.padded 220 Data.yu)
  xv : Products 0 v (under Data.xv)
  yv : Products 1 v (under Data.yv)

theorem fifth {n : ℕ} (a : Array ℕ) (i : Fin n) : image (unpack 5 a i) ∈ U₅ := by
  let l := decode 5 (SymHidden.row a i.val)
  have h := F_mono q (decode_length 5 (SymHidden.row a i.val)) (prod_in q l)
  exact ⟨_,h,congrArg π (word_read l).symm⟩

theorem lift_list {n : ℕ} (a : Fin n → S) {W : Submodule k Alg}
    (h : ∀ i, image (a i) ∈ W) : listSpan k a ≤ W.comap image :=
  list_le h

theorem lower_in : collapsed ≤ U₅.comap image :=
  sup_le (lift_list low (fifth Words.low)) (recycled_zero.trans (by
    intro y hy
    change image y ∈ U₅
    rw [LinearMap.mem_ker.mp hy]
    exact U₅.zero_mem))

theorem base (h : Covers 5 collapsed) : finrank k U₅ ≤ 3423 := by
  let W := listSpan k (image ∘ low)
  have a : collapsed ≤ W.comap image :=
    sup_le (lift_list low (in_list k (image ∘ low))) (recycled_zero.trans (by
      intro y hy
      change image y ∈ W
      rw [LinearMap.mem_ker.mp hy]
      exact W.zero_mem))
  have c : U₅ ≤ W := sector_le 5 W fun l z d j => a (h l z d j)
  let : Module.Finite k W := list_finite k (image ∘ low)
  exact (Submodule.finrank_mono c).trans (list_card k (image ∘ low))

theorem cover (h : Covers 6 total) : step g U₅ ≤ U₅ ⊔ listSpan k (image ∘ high) := by
  let W := U₅ ⊔ listSpan k (image ∘ high)
  have a : total ≤ W.comap image :=
    sup_le (lower_in.trans (Submodule.comap_mono le_sup_left))
      (lift_list high (fun i => Submodule.mem_sup_right (in_list k (image ∘ high) i)))
  exact step_sector.trans (sector_le 6 W fun l z d j => a (h l z d j))

theorem product_image {n : ℕ} {i : Fin 11} {b : Fin n → S} {M : Matrix (Fin n) Size k}
    (h : Products i b M) (j : Fin n) :
    g i * (image ∘ b) j - applyRow M (image ∘ high) j ∈ U₅ := by
  have s := lower_in (h j)
  have t : image (X (Marked.anchor i) * b j) = g i * image (b j) := by
    change π (q _) = _
    rw [map_mul]
    exact Residue.P_fixed two _ (Marked.anchor_ok Marked.chart two Marked.section_ok i) _
  change image _ ∈ U₅ at s
  rw [map_sub,t] at s
  simpa only [applyRow,map_sum,map_smul,Function.comp_apply] using s

set_option maxRecDepth 7000 in
def inputs (c : Checks) : Inputs Marked.chart := by
  have r : Raw (m:=211) (n:=9) U₅ (g 0) (g 1) (image ∘ high) (image ∘ u) (image ∘ v)
      First.table (SymHidden.padded 220 Data.yu) (under Data.xv) (under Data.yv) :=
    ⟨fifth Words.u,fifth Words.v,product_image c.xu,product_image c.yu,
      product_image c.xv,product_image c.yv⟩
  let e := Data.corrections
  exact close r (cover c.six) 0 1 rfl rfl short e.x e.y e.t e.z

theorem rank (c : Checks) : Place.RankAtMost (data sample) 3652 :=
  residue_bound (base c.five) (inputs c)

#print axioms base
#print axioms inputs
#print axioms rank
end SP03.SymAffine
end
