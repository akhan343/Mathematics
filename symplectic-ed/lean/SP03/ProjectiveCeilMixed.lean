module
public import SP03.AlgBridgeMarked
public import SP03.ProjectiveCeilRank

/-! A quartic test for the union of the four eigenspaces. At a direction
outside this union, each row and each column of the two-by-two matrix of
eigenblocks has some nonzero block. There is a pair of opposite nonzero
blocks. Products of two entries from each of these blocks detect the
direction, yet vanish to second order along each eigenspace. -/
@[expose] public section
noncomputable section
namespace SP03.Series.ProjectiveCeil
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 1200000
variable {d : Idx 4 → ℂ} {W : ComplexMat 4} {e f : ℂ}

def sidePart (e : ℂ) (W : ComplexMat 4) := std 4 ℂ * W - e • W
def block (e f : ℂ) (W : ComplexMat 4) := sidePart f (sidePart e W)ᵀ

theorem block_flip (e f : ℂ) (W : ComplexMat 4) :
    (block e f W)ᵀ = block f e Wᵀ := by
  simp only [block,sidePart,transpose_sub,transpose_mul,transpose_smul,transpose_transpose,
    Matrix.mul_sub,Matrix.mul_smul,smul_sub,Matrix.mul_assoc,
    smul_smul,mul_comm f e]
  abel

private theorem one_side (h : e ≠ 0) (l : sidePart e W = 0) (r : sidePart (-e) W = 0) :
    W = 0 := by
  have v := (sub_eq_zero.mp l).symm.trans (sub_eq_zero.mp r)
  rw [neg_smul] at v
  apply (smul_eq_zero.mp (show e • W = 0 from ?_)).resolve_left h
  ext i j
  exact add_self_eq_zero.mp (congrArg (fun M => M i j) (eq_neg_iff_add_eq_zero.mp v))

private theorem row_hit (h : e * e = -1) (v : f ≠ 0) (a : Direction d W)
    (n : ¬ AlgBridge.Sector d W) (z : block e f W = 0) : block e (-f) W ≠ 0 := by
  intro r
  have b : (sidePart e W)ᵀ = 0 := one_side v z r
  exact n ⟨a,false,e,h,sub_eq_zero.mp (transpose_eq_zero.mp b)⟩

private theorem col_hit (h : f * f = -1) (v : e ≠ 0) (a : Direction d W)
    (n : ¬ AlgBridge.Sector d W) (z : block e f W = 0) : block (-e) f W ≠ 0 := by
  intro r
  have l : block f e Wᵀ = 0 := by rw [← block_flip,z,transpose_zero]
  have u : block f (-e) Wᵀ = 0 := by rw [← block_flip,r,transpose_zero]
  have b : (sidePart f Wᵀ)ᵀ = 0 := one_side v l u
  exact n ⟨a,true,f,h,sub_eq_zero.mp (transpose_eq_zero.mp b)⟩

def sign (b : Bool) : ℂ := if b then Complex.I else -Complex.I

theorem opposite (a : Direction d W) (n : ¬ AlgBridge.Sector d W) :
    ∃ b, block Complex.I (sign b) W ≠ 0 ∧ block (-Complex.I) (-(sign b)) W ≠ 0 := by
  have i : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have j : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg,i]
  by_cases p : block Complex.I Complex.I W = 0
  · refine ⟨false,row_hit i Complex.I_ne_zero a n p,?_⟩
    simpa only [sign,Bool.false_eq_true,ite_false,neg_neg] using col_hit i Complex.I_ne_zero a n p
  by_cases q : block (-Complex.I) (-Complex.I) W = 0
  · have u := neg_ne_zero.mpr Complex.I_ne_zero
    refine ⟨false,?_,?_⟩
    · simpa only [sign,Bool.false_eq_true,ite_false,neg_neg] using col_hit j u a n q
    · simpa only [sign,Bool.false_eq_true,ite_false,neg_neg] using row_hit j u a n q
  exact ⟨true,p,q⟩

abbrev Choice := Bool × Entry 4 × Entry 4 × Entry 4 × Entry 4
def test (W : ComplexMat 4) (a : Choice) : ℂ :=
  let A := flat (block Complex.I (sign a.1) W)
  let B := flat (block (-Complex.I) (-(sign a.1)) W)
  A a.2.1 * A a.2.2.1 * B a.2.2.2.1 * B a.2.2.2.2

theorem detects (a : Direction d W) (n : ¬ AlgBridge.Sector d W) : test W ≠ 0 := by
  obtain ⟨b,r,s⟩ := opposite a n
  have coord (X : ComplexMat 4) (t : X ≠ 0) : ∃ i, flat X i ≠ 0 := by
    by_contra! bad
    exact t (ext fun i j => bad (i,j))
  obtain ⟨i,p⟩ := coord _ r
  obtain ⟨j,q⟩ := coord _ s
  intro h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero p p) q) q (congrFun h (b,i,i,j,j))

theorem zero_block (a : AlgBridge.Sector d W) (b : Bool) :
    block Complex.I (sign b) W = 0 ∨ block (-Complex.I) (-(sign b)) W = 0 := by
  have u {x y : ℂ} (h : x*x = -1) (j : y*y = -1) : x = y ∨ x = -y := by
    have t : (x-y)*(x+y) = 0 := by linear_combination h-j
    exact (mul_eq_zero.mp t).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have l {X : ComplexMat 4} {e : ℂ} (v : std 4 ℂ * X = e • X) (f : ℂ) : block e f X = 0 := by
    simp only [block,sidePart,v,sub_self,transpose_zero,Matrix.mul_zero,smul_zero]
  have r {e : ℂ} (v : std 4 ℂ * Wᵀ = e • Wᵀ) (f : ℂ) : block f e W = 0 :=
    transpose_eq_zero.mp (by rw [block_flip,l v])
  obtain ⟨_,s,e,h,k⟩ := a
  cases s
  · change std 4 ℂ * W = e • W at k
    rcases u h Complex.I_mul_I with rfl|rfl
    · exact .inl (l k _)
    · exact .inr (l k _)
  change std 4 ℂ * Wᵀ = e • Wᵀ at k
  have j : sign b * sign b = -1 := by cases b <;> simp [sign]
  rcases u h j with rfl|rfl
  · exact .inl (r k _)
  · exact .inr (r k _)

/-- The four terms of the product rule along an arbitrary displacement. -/
def variation (W H : ComplexMat 4) (a : Choice) : ℂ :=
  let A := flat (block Complex.I (sign a.1) W)
  let B := flat (block (-Complex.I) (-(sign a.1)) W)
  let P := flat (block Complex.I (sign a.1) H)
  let Q := flat (block (-Complex.I) (-(sign a.1)) H)
  let i := a.2.1
  let j := a.2.2.1
  let k := a.2.2.2.1
  let l := a.2.2.2.2
  (P i * A j + A i * P j) * (B k * B l) + A i * A j * (Q k * B l + B k * Q l)

theorem jet_zero (a : AlgBridge.Sector d W) (H : ComplexMat 4) :
    test W = 0 ∧ variation W H = 0 := by
  constructor <;> funext i <;> rcases zero_block a i.1 with t|t <;>
    simp [test,variation,t,flat]

#print axioms detects
#print axioms jet_zero
end SP03.Series.ProjectiveCeil
end
