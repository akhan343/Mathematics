module
public import SP03.MergeLimit
public import SP03.FlagRelation

/-! A single comparison with the signed index is sufficient. No information on the two individual leading coefficients is needed. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 500000


noncomputable section
open Filter Topology Series.Flags

def join (x y : Form) : Form :=
  Form.plus (Form.times (Form.const 4) x) (Form.times (Form.tpow 4) y).minus
def joint := join (Form.function 3) (Form.function 4)

theorem total_eq (r : ℕ) (h : clean r) :
    (total r : ℤ) ≡ (digit r:ℤ)*(radix:ℤ)^exponent r [ZMOD (radix:ℤ)^(exponent r+1)] := by
  rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul,Int.natCast_modEq_iff,← clean_eq h]
  exact (Nat.mod_mod _ _).symm

theorem join_n (x y : Form) :
    ((join x y).n:ℤ) ≡ 4*(x.n:ℤ)-(radix:ℤ)^4*(y.n:ℤ) [ZMOD (radix:ℤ)^26] := by
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_eq_intCast_iff _ _ md).mp
  change (((((4*x.n + (md-(radix^4*y.n)%md)):ℕ):ℤ):R)) = _
  push_cast
  rw [Form.cast_neg _ (Nat.mod_lt _ (by decide : 0<md)).le,ZMod.natCast_mod]
  push_cast
  ring

theorem joint_n :
    (joint.n:ℤ) ≡ 4*(total 3:ℤ)-(radix:ℤ)^4*(total 4:ℤ) [ZMOD (radix:ℤ)^26] := by
  rw [← Form.function_n,← Form.function_n]
  exact join_n _ _

theorem joint_value : (joint.n:ℤ) ≡ 8208*(radix:ℤ)^25 [ZMOD (radix:ℤ)^26] := by
  have a := total_eq 3 check3.1
  have b := total_eq 4 check4.1
  rw [check3.2,show exponent 3=25 by decide] at a
  rw [check4.2,show exponent 4=21 by decide] at b
  have c := b.mul_left' (c:=(radix:ℤ)^4)
  rw [← pow_add] at c
  exact joint_n.trans (((a.mul_left 4).sub c).trans (by decide))

def difference (z : ℂ) :=
  4*unscaled (Form.function 3) 25 z - unscaled (Form.function 4) 21 z

theorem join_eq (x y : Form) :
    (fun z => 4*unscaled x 25 z - unscaled y 21 z) =ᶠ[𝓝[≠] 0] unscaled (join x y) 25 := by
  have good (f : Form) : ∀ᶠ z in 𝓝[≠] (0:ℂ), atC z f.b ≠ 0 :=
    (show Tendsto (fun z => atC z f.b) (𝓝[≠] 0) (𝓝 (atC 0 f.b)) from
      (continuous_atC f.b).continuousAt.continuousWithinAt).eventually_ne (denom f)
  filter_upwards [self_mem_nhdsWithin,good x,good y] with z hz a b
  have h : z≠0 := hz
  simp only [unscaled,join,Form.plus,Form.times,Form.const,Form.minus,Form.tpow, map_add,
    map_mul,map_neg,map_pow,atC_C,atC_X,Nat.cast_ofNat,one_mul]
  field_simp
  ring

theorem difference_eq :
    difference =ᶠ[𝓝[≠] 0] unscaled joint 25 := join_eq _ _

theorem coefficient {b : ℤ} (h : Tendsto difference (𝓝[≠] 0) (𝓝 (b:ℂ))) :
    b ≡ 8208 [ZMOD (radix:ℤ)] := by
  have e := (leading_iff joint 25 b).mpr (h.congr' difference_eq)
  have a := (form_reduce e (by decide)).symm.trans joint_value
  rw [pow_succ'] at a
  exact Int.ModEq.mul_right_cancel' (pow_ne_zero _ (by decide : (radix:ℤ)≠0)) a

/-- Only the equality of one complex limit with one signed index is required. -/
def Integral {U : ComplexMat 4} (v : Choices U) : Prop :=
  Tendsto difference (𝓝[≠] 0) (𝓝 ((4*index v 3 - index v 4 : ℤ):ℂ))

theorem joint_q3 {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) {v : Choices U}
    (limit : Integral v) {w : Odd.Recursion.Weights 3} (i : AlgebraicIndependent ℚ w) :
    Odd.Recursion.remainder w=14608 ∧ GenericCount 4 31392 ∧
      ¬(∀ n, 1 ≤ n → GenericCount n (prediction n)) := by
  have h := (Int.ModEq.refl (23184:ℤ)).add (coefficient limit)
  rw [← measured a v] at h
  have t := rank_four_symmetry
  change (edDegree 4:ℤ) % 4294967297 = 31392 at h
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
  have e := generic_iff_degree.mpr (show edDegree 4=31392 by omega)
  exact ⟨(Odd.Recursion.four i).mp e,e,incompatible e⟩

end
end SP03.Merge
