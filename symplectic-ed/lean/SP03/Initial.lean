module
public import SP03.SeriesData
public import SP03.LinearIntegral

/-! Leading coefficients of integral matrices and products. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open HahnSeries Matrix
variable {m : ℕ} {q p : ℚ} {X Y : Mat m F}

def low (q : ℚ) (X : Mat m F) := ∀ i j r, r < q → (X i j).coeff r = 0
def part (q : ℚ) (X : Mat m F) : ComplexMat m := of fun i j => (X i j).coeff q
def mono (q : ℚ) (Z : ComplexMat m) : Mat m F := Z.map (HahnSeries.single q)
theorem low_iff : low q X ↔ ∀ r < q, part r X = 0 :=
  ⟨fun h r l => Matrix.ext fun i j => h i j r l,
    fun h i j r l => congrArg (fun Z => Z i j) (h r l)⟩

@[simp] theorem part_add (q : ℚ) (X Y : Mat m F) :
    part q (X+Y) = part q X + part q Y := by ext i j; exact coeff_add
@[simp] theorem part_sub (q : ℚ) (X Y : Mat m F) :
    part q (X-Y) = part q X - part q Y := by ext i j; exact coeff_sub
@[simp] theorem part_transpose (q : ℚ) (X : Mat m F) : part q Xᵀ = (part q X)ᵀ := rfl
@[simp] theorem part_zero (q : ℚ) : part q (0 : Mat m F) = 0 := by ext i j; rfl
@[simp] theorem part_mono (Z : ComplexMat m) : part q (mono q Z) = Z := by
  ext i j
  simp [part,mono]
@[simp] theorem part_data (U : ComplexMat m) : part 0 (datum U) = U := part_mono U

theorem low.mono (h : low q X) (e : p ≤ q) : low p X :=
  fun i j r l => h i j r (l.trans_le e)
theorem low.tr (h : low q X) : low q Xᵀ := fun i j => h j i
theorem low.add (h : low q X) (g : low q Y) : low q (X+Y) :=
  low_iff.mpr fun r l => by rw [part_add,low_iff.mp h _ l,low_iff.mp g _ l,add_zero]
theorem low.sub (h : low q X) (g : low q Y) : low q (X-Y) :=
  low_iff.mpr fun r l => by rw [part_sub,low_iff.mp h _ l,low_iff.mp g _ l,sub_zero]
theorem mono_low (q : ℚ) (Z : ComplexMat m) : low q (mono q Z) :=
  fun _ _ _ l => coeff_single_of_ne l.ne
theorem datum_low (U : ComplexMat m) : low 0 (datum U) := mono_low _ _

theorem std_const (m : ℕ) : std m F = datum (std m ℂ) := by
  have e : (C : ℂ →+* F).mapMatrix (Pencil.J m ℂ) = std m F := Pencil.changeJ _
  rw [← e, std_blocks]
  rfl

theorem jlow : low 0 (std m F) := by rw [std_const]; exact datum_low _
@[simp] theorem jpart : part 0 (std m F) = std m ℂ := by rw [std_const,part_data]

theorem coeff_product {x y : F} (a : ∀ i < p, x.coeff i = 0)
    (b : ∀ i < q, y.coeff i = 0) {r : ℚ} (l : r ≤ p+q) :
    (x*y).coeff r = if r = p+q then x.coeff p * y.coeff q else 0 := by
  rw [coeff_mul]
  have unique (ij : ℚ × ℚ) (h : ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support r) :
      ij = (p,q) ∧ r = p+q := by
    obtain ⟨u,v,e⟩ := Finset.mem_antidiagonal.mp h
    have hp : p ≤ ij.1 := le_of_not_gt fun t => (mem_support x _).mp u (a _ t)
    have hq : q ≤ ij.2 := le_of_not_gt fun t => (mem_support y _).mp v (b _ t)
    exact ⟨Prod.ext (by dsimp; linarith) (by dsimp; linarith),by linarith⟩
  split
  next eq =>
    subst r
    refine Finset.sum_eq_single (p,q) (fun i hi ne => (ne (unique _ hi).1).elim) ?_
    simp [Finset.mem_antidiagonal,mem_support]
    tauto
  next ne => exact Finset.sum_eq_zero fun i hi => (ne (unique _ hi).2).elim

theorem part_product_le (a : low p X) (b : low q Y) {r : ℚ} (l : r ≤ p+q) :
    part r (X*Y) = if r = p+q then part p X * part q Y else 0 := by
  ext i j
  simp only [part,of_apply,Matrix.mul_apply,HahnSeries.coeff_sum]
  split
  next h =>
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => (coeff_product (a i k) (b k j) l).trans (ite_eq_left h)
  next h =>
    exact Finset.sum_eq_zero fun k _ => (coeff_product (a i k) (b k j) l).trans (ite_eq_right h)

theorem low.mul (a : low p X) (b : low q Y) : low (p+q) (X*Y) :=
  low_iff.mpr fun _ l => (part_product_le a b l.le).trans (ite_eq_right l.ne)
theorem part_mul (a : low p X) (b : low q Y) :
    part (p+q) (X*Y) = part p X * part q Y :=
  (part_product_le a b le_rfl).trans (ite_eq_left rfl)

theorem low.right (a : low p X) (b : low 0 Y) : low p (X*Y) := by simpa using a.mul b
theorem low.left (a : low 0 X) (b : low q Y) : low q (X*Y) := by simpa using a.mul b
theorem right_part (a : low p X) (b : low 0 Y) :
    part p (X*Y) = part p X * part 0 Y := by simpa using part_mul a b
theorem left_part (a : low 0 X) (b : low q Y) :
    part q (X*Y) = part 0 X * part q Y := by simpa using part_mul a b

theorem leading (n : X ≠ 0) : ∃ q, low q X ∧ part q X ≠ 0 := by
  classical
  have ex : ∃ i j, X i j ≠ 0 := by
    by_contra! all
    exact n (Matrix.ext all)
  obtain ⟨i,j,b⟩ := ex
  let S := Finset.univ.filter fun k : Entry m => X k.1 k.2 ≠ 0
  obtain ⟨⟨u,v⟩,h,min⟩ := Finset.exists_min_image S (fun k => (X k.1 k.2).order)
    ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩⟩
  have e : X u v ≠ 0 := (Finset.mem_filter.mp h).2
  refine ⟨(X u v).order,?_,fun z => e (coeff_order_eq_zero.mp (congrArg (fun Z => Z u v) z))⟩
  intro k l r t
  by_cases nz : X k l = 0
  · rw [nz,coeff_zero]
  exact coeff_eq_zero_of_lt_order (t.trans_le (min (k,l)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩)))

theorem part_ext (h : ∀ q, part q X = part q Y) : X = Y := by
  ext i j : 1
  apply HahnSeries.ext
  exact funext fun q => congrArg (fun A => A i j) (h q)
end SP03.Series
end
