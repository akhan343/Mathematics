module
public import SP03.JetFrameCubeFormula
public import SP03.JetFrameCurve

/-! Differences of second coefficients for two arcs sharing their first jet. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

open Jet HahnSeries

def readTwo (X : B F) : B ℂ := of fun i j => (X i j).coeff 2

def linThird (P T : M ℂ) : M ℂ := of fun i j =>
  readTwo ((canonical (arc P T 0)).linear i j)

theorem linThird_30 (P T : M ℂ) : linThird P T 3 0 = 0 := rfl

theorem Diff.same {X Y : B F} {A V : B ℂ} (x : Diff A X V) (y : Diff A Y V)
    (i j : Fin 2) (r : ℚ) (u : r < 2) : (X i j - Y i j).coeff r = 0 := by
  have h := x.gap i j r u
  have k := y.gap i j r u
  rw [coeff_sub] at h k ⊢
  exact sub_eq_zero.mpr ((sub_eq_zero.mp h).trans (sub_eq_zero.mp k).symm)

theorem second_prod {x y w z : F} {a b : ℂ}
    (h : ∀ r < 2, (x-y).coeff r = 0) (e : ∀ r < 2, (w-z).coeff r = 0)
    (g : OverCoeff a y) (k : OverCoeff b w) :
    (x*w-y*z).coeff 2 = (x-y).coeff 2 * b + a * (w-z).coeff 2 := by
  rw [show x*w-y*z=(x-y)*w+y*(w-z) by ring,coeff_add,
    coeff_product h k.1 (show (2:ℚ) ≤ 2 + 0 by norm_num),
    coeff_product g.1 e (show (2:ℚ) ≤ 0 + 2 by norm_num)]
  simp [g.2,k.2]

structure Twin (A : B ℂ) (X Y : B F) (V : B ℂ) : Prop where
  same : ∃ U, Diff A X U ∧ Diff A Y U
  delta : readTwo (X-Y) = V

namespace Twin
variable {A C U V : B ℂ} {X Y W Z : B F}

theorem tr (x : Twin A X Y U) : Twin Aᵀ Xᵀ Yᵀ Uᵀ := by
  obtain ⟨_,a,b⟩ := x.same
  exact ⟨⟨_,a.tr,b.tr⟩,congrArg Matrix.transpose x.delta⟩

theorem coeff (x : Twin A X Y U) (i j : Fin 2) : (X i j - Y i j).coeff 2 = U i j :=
  congrArg (fun Z : B ℂ => Z i j) x.delta

theorem add (x : Twin A X Y U) (w : Twin C W Z V) : Twin (A+C) (X+W) (Y+Z) (U+V) := by
  obtain ⟨_,a,b⟩ := x.same
  obtain ⟨_,c,d⟩ := w.same
  refine ⟨⟨_,a.add c,b.add d⟩,?_⟩
  ext i j
  change (X i j + W i j - (Y i j + Z i j)).coeff 2 = U i j + V i j
  rw [show X i j + W i j - (Y i j + Z i j) = (X i j - Y i j)+(W i j - Z i j) by abel,
    coeff_add,x.coeff,w.coeff]

theorem neg (x : Twin A X Y U) : Twin (-A) (-X) (-Y) (-U) := by
  obtain ⟨_,a,b⟩ := x.same
  refine ⟨⟨_,a.neg,b.neg⟩,?_⟩
  ext i j
  change (-X i j - -Y i j).coeff 2 = -U i j
  rw [show -X i j - -Y i j = -(X i j-Y i j) by abel,coeff_neg,x.coeff]

theorem sub (x : Twin A X Y U) (w : Twin C W Z V) : Twin (A-C) (X-W) (Y-Z) (U-V) := by
  simpa only [sub_eq_add_neg] using x.add w.neg

theorem mul (x : Twin A X Y U) (w : Twin C W Z V) :
    Twin (A*C) (X*W) (Y*Z) (U*C+A*V) := by
  obtain ⟨_,a,b⟩ := x.same
  obtain ⟨_,c,d⟩ := w.same
  refine ⟨⟨_,a.mul c,b.mul d⟩,?_⟩
  ext i j
  change ((X*W) i j - (Y*Z) i j).coeff 2 = _
  rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two,
    add_sub_add_comm,coeff_add,
    second_prod (a.same b i 0) (c.same d 0 j) (b.over i 0) (c.over 0 j),
    second_prod (a.same b i 1) (c.same d 1 j) (b.over i 1) (c.over 1 j)]
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,x.coeff,w.coeff]
  abel

theorem half (x : Twin A X Y U) :
    Twin (halfNeg A) (halfNeg X) (halfNeg Y) (halfNeg U) := by
  obtain ⟨_,a,b⟩ := x.same
  refine ⟨⟨_,a.half,b.half⟩,?_⟩
  ext i j
  change ((2:F)⁻¹ * -X i j - (2:F)⁻¹ * -Y i j).coeff 2 = (2:ℂ)⁻¹ * -U i j
  have h : (2:F)⁻¹ = single 0 (2:ℂ)⁻¹ := by
    change _ = DiagPole.cst (2:ℂ)⁻¹
    rw [map_inv₀,map_ofNat]
  rw [← mul_sub,show -X i j - -Y i j = -(X i j-Y i j) by abel,h,
    coeff_single_mul,sub_zero,coeff_neg,x.coeff]

theorem const (A : B ℂ) : Twin A (putB A) (putB A) 0 :=
  ⟨⟨_,Diff.const _,Diff.const _⟩,by rw [sub_self];rfl⟩

theorem zero : Twin 0 0 0 0 := by simpa only [map_zero] using const 0

theorem one : Twin 1 1 1 0 := by simpa only [map_one] using const 1

theorem pre_k (x : Twin A X Y U) : Twin (k*A) (k*X) (k*Y) (k*U) := by
  simpa only [put_k,Matrix.zero_mul,zero_add] using (const k).mul x

theorem sub_one (x : Twin A X Y U) : Twin (A-1) (X-1) (Y-1) U := by
  simpa only [sub_zero] using x.sub one

theorem one_sub (x : Twin A X Y U) : Twin (1-A) (1-X) (1-Y) (-U) := by
  simpa only [zero_sub] using one.sub x

theorem add_one (x : Twin A X Y U) : Twin (A+1) (X+1) (Y+1) U := by
  simpa only [add_zero] using x.add one
end Twin

end SP03.Series.JetFrame
end
