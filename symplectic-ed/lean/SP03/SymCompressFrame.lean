module
public import SP03.SymRankMarked
public import SP03.SymCompressHidden
public import SP03.SymHiddenInput

/-! Identify every row of the checked 64 by 64 frame with its geometric
linear form. The first half consists of infinitesimal orbit equations, and
the second half is the section used for the marked computation. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed.Marked
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress MvPolynomial Module Place
open SymRank

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev M₀ := Mat 4 k
def pixel (s : Fin 64) : Entry 4 := (ix (s.val/8),ix (s.val%8))

theorem pixel_inj : Function.Injective pixel := by
  have h : ∀ i j, pixel i = pixel j → i = j := by decide +kernel
  exact fun i j => h i j

def top (i : Reduced 4) : Fin 64 := ⟨i.val,by omega⟩
def bottom (i : Reduced 4) : Fin 64 := ⟨32+i.val,by omega⟩

def selectMat (r : Reduced 4) : M₀ :=
  let u := Matrix.single (left r) (right r) (1:k)
  let v := Matrix.single (right r) (left r) (1:k)
  if r.val < 8 then u else if r.val%2=0 then u+v else u-v

theorem select_form (r : Reduced 4) : Compress.form 4 k (selectMat r) = selector k r := by
  unfold selectMat selector
  split_ifs <;> simp only [map_add,map_sub,form_single]

def d := data sample

def orbit (r : Reduced 4) : M₀ :=
  let i : Fin 4 := ⟨r.val/8, by omega⟩
  let j : Fin 4 := ⟨r.val/2%4, by omega⟩
  let b := Matrix.single i j (1:k)
  if r.val%2=0 then Compress.action b * d else d * Compress.action b

theorem orbit_mem (r : Reduced 4) : orbit r ∈ (Compress.move d).range := by
  let i : Fin 4 := ⟨r.val/8, by omega⟩
  let j : Fin 4 := ⟨r.val/2%4, by omega⟩
  let b := Matrix.single i j (1:k)
  have z : Compress.action (0 : Block 4 k) = 0 := by
    ext a u; cases a <;> cases u <;> simp [Compress.action]
  by_cases t : r.val%2=0
  · refine ⟨(b,0),?_⟩
    change Compress.action b * d + d * Compress.action 0 = _
    rw [z,Matrix.mul_zero,add_zero,orbit,ite_eq_left t]
  refine ⟨(0,b),?_⟩
  change Compress.action 0 * d + d * Compress.action b = _
  rw [z,Matrix.zero_mul,zero_add,orbit,ite_eq_right t]

def sparseLeft (i j : Fin 4) (a b : I) : k :=
  (if .inl i = a then d (.inl j) b + d (.inr j) b else 0) +
  (if .inl j = a then d (.inr i) b - d (.inl i) b else 0) +
  (if .inr i = a then d (.inr j) b - d (.inl j) b else 0) +
  (if .inr j = a then -(d (.inr i) b + d (.inl i) b) else 0)

theorem action_entry (i j : Fin 4) (a b : I) :
    (Compress.action (Matrix.single i j (1:k)) * d) a b = sparseLeft i j a b := by
  cases a <;>
    simp [Matrix.mul_apply,Fintype.sum_sum_type,Compress.action,Matrix.single_apply,
      sparseLeft,add_mul,sub_mul,ite_mul,ite_and,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_neg_distrib] <;>
    split_ifs <;> ring

def orbitValue (r : Reduced 4) (s : Fin 64) :=
  let i : Fin 4 := ⟨r.val/8, by omega⟩
  let j : Fin 4 := ⟨r.val/2%4, by omega⟩
  let (a,b) := pixel s
  if r.val%2=0 then sparseLeft i j a b else -sparseLeft i j b a

theorem orbit_value (r : Reduced 4) (s : Fin 64) :
    orbit r (pixel s).1 (pixel s).2 = orbitValue r s := by
  have tr (B : Block 4 k) : d * Compress.action B = -(Compress.action B * d)ᵀ := by
    rw [transpose_mul,action_skew,show dᵀ = d from Residue.symmetric sample,
      Matrix.mul_neg,neg_neg]
  unfold orbit orbitValue
  dsimp only
  split_ifs
  · exact action_entry _ _ _ _
  rw [tr]
  exact congrArg Neg.neg (action_entry _ _ _ _)

theorem orbit_check : ∀ r s, orbitValue r s =
    (SymHidden.chartEntry (top r).val (s.val/8) (s.val%8) : k) := by decide +kernel

theorem select_check : ∀ (r : Reduced 4) (s : Fin 64),
    selectMat r (pixel s).1 (pixel s).2 =
      (SymHidden.chartEntry (bottom r).val (s.val/8) (s.val%8) : k) := by decide +kernel

def frame (i : Fin 64) : M₀ :=
  if h : i.val < 32 then orbit ⟨i.val,h⟩ else selectMat ⟨i.val-32,by omega⟩

theorem frame_top (r : Reduced 4) : frame (top r) = orbit r := by
  rw [frame,dite_eq_left (show (top r).val < 32 from r.isLt)]
  rfl

theorem frame_bottom (r : Reduced 4) : frame (bottom r) = selectMat r := by
  rw [frame,dite_eq_right (show ¬(bottom r).val < 32 by simp [bottom])]
  congr 1; apply Fin.ext; simp [bottom]

theorem frame_ok (i s : Fin 64) : frame i (pixel s).1 (pixel s).2 =
    SymHidden.mat 64 SymHidden.Data.chart i s := by
  rw [SymHidden.chart_ok]
  by_cases h : i.val < 32
  · obtain ⟨r,rfl⟩ : ∃ r, top r = i := ⟨⟨i.val,h⟩,rfl⟩
    rw [frame_top,orbit_value,orbit_check]
  obtain ⟨r,rfl⟩ : ∃ r, bottom r = i :=
    ⟨⟨i.val-32,by omega⟩,Fin.ext (show 32 + (i.val-32) = i.val by omega)⟩
  rw [frame_bottom,select_check]

#print axioms frame_ok

end SP03.SymmetricCut.Compressed.Marked
end
