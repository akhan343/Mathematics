module
public import SP03.JetFrameLyapVelocity
public import SP03.JetFrameCurveLinear

/-! The first coefficient rule for unramified Hahn blocks. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

open Jet HahnSeries

theorem gap_two {x : F} (t : turn x = x) {r : ℚ} (u : 0 ≤ r) (v : r < 2)
    (z : r ≠ 0) (w : r ≠ 1) : x.coeff r = 0 := by
  by_contra ne
  have k := turn_coeff x r
  rw [t] at k
  obtain ⟨n,rfl⟩ := (phase_one_iff r).mp (mul_right_cancel₀ ne (k.symm.trans (one_mul _).symm))
  norm_cast at u v z w
  omega

theorem coeff_diff_zero {x : F} {a : ℂ} (h : OverCoeff a x) (t : turn x=x) :
    ∀ r < 1, (x - single 0 a).coeff r = 0 := by
  intro r l
  rw [coeff_sub]
  rcases lt_trichotomy r 0 with p|p|p
  · simp [h.1 r p,p.ne]
  · simp [p,h.2]
  simp [gap_two t p.le (by linarith) p.ne' l.ne,p.ne']

theorem product_diff {x y : F} {a b : ℂ} (h : OverCoeff a x) (u : turn x=x)
    (g : OverCoeff b y) (v : turn y=y) :
    (x*y).coeff 1 = x.coeff 1 * b + a * y.coeff 1 := by
  have e := coeff_product (coeff_diff_zero h u) (coeff_diff_zero g v)
    (show (1:ℚ) ≤ 1+1 by norm_num)
  simp only [mul_sub,sub_mul,coeff_sub,coeff_mul_single,coeff_single_mul,sub_zero] at e
  simp at e
  linear_combination e

def readOne (X : B F) : B ℂ := of (fun i j => (X i j).coeff 1)

structure Diff (A : B ℂ) (X : B F) (V : B ℂ) : Prop where
  over : Over₂ A X
  fixed : FixedB X
  slope : readOne X = V

namespace Diff
variable {A C U V : B ℂ} {X Y : B F}

theorem fixed_entry (x : Diff A X U) (i j : Fin 2) : turn (X i j)=X i j :=
  congrArg (fun Z : B F => Z i j) x.fixed

theorem coeff (x : Diff A X U) (i j : Fin 2) : (X i j).coeff 1=U i j :=
  congrArg (fun Z : B ℂ => Z i j) x.slope

theorem tr (x : Diff A X U) : Diff Aᵀ Xᵀ Uᵀ :=
  ⟨x.over.tr,x.fixed.tr,congrArg Matrix.transpose x.slope⟩

theorem neg (x : Diff A X U) : Diff (-A) (-X) (-U) := by
  refine ⟨x.over.neg,x.fixed.neg,?_⟩
  ext i j
  change (-(X i j)).coeff 1 = -(U i j)
  rw [coeff_neg,x.coeff]

theorem add (x : Diff A X U) (y : Diff C Y V) : Diff (A+C) (X+Y) (U+V) := by
  refine ⟨x.over.add y.over,x.fixed.add y.fixed,?_⟩
  ext i j
  change (X i j + Y i j).coeff 1 = U i j + V i j
  rw [coeff_add,x.coeff,y.coeff]

theorem sub (x : Diff A X U) (y : Diff C Y V) : Diff (A-C) (X-Y) (U-V) := by
  simpa only [sub_eq_add_neg] using x.add y.neg

theorem mul (x : Diff A X U) (y : Diff C Y V) : Diff (A*C) (X*Y) (U*C+A*V) := by
  refine ⟨x.over.mul y.over,x.fixed.mul y.fixed,?_⟩
  ext i j
  change ((X*Y) i j).coeff 1 = _
  rw [Matrix.mul_apply,Fin.sum_univ_two,coeff_add,
    product_diff (x.over i 0) (x.fixed_entry i 0) (y.over 0 j) (y.fixed_entry 0 j),
    product_diff (x.over i 1) (x.fixed_entry i 1) (y.over 1 j) (y.fixed_entry 1 j)]
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,x.coeff,y.coeff]
  abel

theorem half (x : Diff A X U) : Diff (halfNeg A) (halfNeg X) (halfNeg U) := by
  refine ⟨x.over.half,x.fixed.half,?_⟩
  ext i j
  change ((2:F)⁻¹ * -(X i j)).coeff 1 = (2:ℂ)⁻¹ * -(U i j)
  have h : (2:F)⁻¹ = single 0 (2:ℂ)⁻¹ := by
    change _ = DiagPole.cst (2:ℂ)⁻¹
    rw [map_inv₀,map_ofNat]
  rw [h,coeff_single_mul,sub_zero,coeff_neg,x.coeff]

theorem const (A : B ℂ) : Diff A (putB A) 0 := by
  refine ⟨?_,FixedB.put _,?_⟩
  · intro i j
    change OverCoeff (A i j) (single 0 (A i j))
    exact ⟨fun r u => by simp [u.ne],by simp⟩
  ext i j
  change (single (0:ℚ) (A i j)).coeff 1 = 0
  simp

theorem zero : Diff 0 0 0 := by simpa only [map_zero] using const 0

theorem one : Diff 1 1 0 := by simpa only [map_one] using const 1

theorem pre_k (x : Diff A X U) : Diff (k*A) (k*X) (k*U) := by
  simpa only [put_k,Matrix.zero_mul,zero_add] using (const k).mul x

theorem sub_one (x : Diff A X U) : Diff (A-1) (X-1) U := by
  simpa only [sub_zero] using x.sub one

theorem one_sub (x : Diff A X U) : Diff (1-A) (1-X) (-U) := by
  simpa only [zero_sub] using one.sub x

theorem add_one (x : Diff A X U) : Diff (A+1) (X+1) U := by
  simpa only [add_zero] using x.add one

end Diff

end SP03.Series.JetFrame
end
