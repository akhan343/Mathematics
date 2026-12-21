module
public import SP03.BoundaryPlanes

/-! Two scalar equations suffice for the linear constraints on the
rank-two boundary, with the four tensor coefficients scaled together. -/
@[expose] public section
noncomputable section
namespace SP03.Boundary
open Matrix Complex
def weight (w : Pair → ℂ) : Pair → ℂ
  | (true,true) => w (true,false) * w (false,true) * w (false,false)
  | (true,false) => -(w (true,true) * w (false,true) * w (false,false))
  | (false,true) => -(w (true,true) * w (true,false) * w (false,false))
  | (false,false) => w (true,true) * w (true,false) * w (false,true)

def scores (U : ComplexMat 2) (p : Param) := fun a => pairing U (tile p a)

def boundaryEq (U : ComplexMat 2) (p : Param) : Param :=
  let c := weight (scores U p)
  (∑ a, c a * pairing U (leftTile p a), ∑ a, c a * pairing U (rightTile p a))

theorem weight_balance (w : Pair → ℂ) (f g : Bool → ℂ) :
    ∑ a : Pair, weight w a * ((f a.1 - g a.2) * w a) = 0 := by
  simp [Fintype.sum_prod_type,weight]
  ring

theorem weight_vanish {U : ComplexMat 2} {p : Param} (zero : boundaryEq U p = 0) :
    AtInfinity U (sumTiles p (weight (scores U p))) := by
  apply boundary_suffices
  intro B
  let c := weight (scores U p)
  have z : ∑ a, c a * pairing U (leftTile p a) = 0 := congrArg Prod.fst zero
  have r : ∑ a, c a * pairing U (rightTile p a) = 0 := congrArg Prod.snd zero
  have bal := weight_balance (scores U p) (alpha B.1 p.1) (alpha B.2 p.2)
  rw [show sumTiles p (weight (scores U p)) = ∑ a, c a • tile p a from rfl]
  have h (a) : pairing U (orbitMap (c a • tile p a) B) =
      c a * ((alpha B.1 p.1 a.1 - alpha B.2 p.2 a.2) * scores U p a) +
      beta B.1 p.1 * (c a * pairing U (leftTile p a)) -
      beta B.2 p.2 * (c a * pairing U (rightTile p a)) := by
    have e : orbitMap (c a • tile p a) B = c a • orbitMap (tile p a) B := by
      change generator B.1 * _ + _ * generator B.2 = c a • (generator B.1 * _ + _ * generator B.2)
      rw [Matrix.mul_smul,Matrix.smul_mul,smul_add]
    rw [e,tile_orbit]
    simp only [scores,pairing,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,
      trace_add,trace_sub,trace_smul,smul_eq_mul]
    ring
  have ex : pairing U (orbitMap (∑ a, c a • tile p a) B) =
      ∑ a, pairing U (orbitMap (c a • tile p a) B) := by
    change pairing U (generator B.1 * _ + _ * generator B.2) = _
    simp only [pairing,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_add_distrib,Matrix.trace_sum]
    rfl
  rw [ex]
  simp_rw [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,z,r]
  simpa only [mul_zero,add_zero,sub_zero] using bal

def read (M : ComplexMat 2) (i j : Fin 2) :=
  M (.inl i) (.inl j) - I * M (.inr i) (.inl j) -
  I * M (.inl i) (.inr j) - M (.inr i) (.inr j)

theorem read_smul (M : ComplexMat 2) (a : ℂ) (i j : Fin 2) :
    read (a • M) i j = a * read M i j := by
  simp only [read,Matrix.smul_apply,smul_eq_mul]; ring

theorem read_tile (p : Param) (a : Pair) (i j : Fin 2) :
    read (tile p a) i j =
      if a = (true,true) then 4 * ![1,p.1] i * ![1,p.2] j else 0 := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
    simp [read,tile,e,vecMulVec_apply] <;> ring_nf <;> simp [I_sq] <;> ring

theorem read_sum (p : Param) (c : Pair → ℂ) (i j : Fin 2) :
    read (sumTiles p c) i j = c (true,true) * (4 * ![1,p.1] i * ![1,p.2] j) := by
  have h : read (sumTiles p c) i j = ∑ a, read (c a • tile p a) i j := by
    simp only [read,sumTiles,Matrix.sum_apply,Finset.mul_sum,Finset.sum_sub_distrib]
  simp [h,read_smul,read_tile]

theorem nonzero {p : Param} {c : Pair → ℂ} (h : c (true,true) ≠ 0) :
    sumTiles p c ≠ 0 := by
  intro z
  have q := read_sum p c 0 0
  rw [z] at q
  simp [read,h] at q

theorem recover {p q : Param} {c d : Pair → ℂ} (hc : c (true,true) ≠ 0)
    {a : ℂ} (e : sumTiles p c = a • sumTiles q d) : p = q := by
  have h (i j) := congrArg (fun M => read M i j) e
  have r := h 0 0
  have s := h 1 0
  have t := h 0 1
  simp only [read_smul,read_sum,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,mul_one] at r s t
  have ne := mul_ne_zero hc (by norm_num : (4:ℂ) ≠ 0)
  apply Prod.ext
  · apply mul_left_cancel₀ ne
    rw [mul_assoc,s,r]; ring
  · apply mul_left_cancel₀ ne
    rw [mul_assoc,t,r]; ring

theorem separated_tiles {ι : Type} (p : ι → Param) (inj : Function.Injective p)
    (c : ι → Pair → ℂ) (hn : ∀ i, c i (true,true) ≠ 0) :
    Projective.Separated fun k i => flat (sumTiles (p i) (c i)) k := by
  let y i := sumTiles (p i) (c i)
  have active (i) : ∃ k, flat (y i) k ≠ 0 := by
    by_contra! h
    exact nonzero (p:=p i) (hn i) (Matrix.ext fun j k => h (j,k))
  refine ⟨active,?_⟩
  intro i j ne
  by_contra! h
  obtain ⟨k,hk⟩ := active j
  have eq : y i = (flat (y i) k / flat (y j) k) • y j := by
    ext a b
    change flat (y i) (a,b) = flat (y i) k / flat (y j) k * flat (y j) (a,b)
    rw [div_mul_eq_mul_div,eq_div_iff hk]
    exact h (a,b) k
  exact ne (inj (recover (hn i) eq))
end SP03.Boundary
end
