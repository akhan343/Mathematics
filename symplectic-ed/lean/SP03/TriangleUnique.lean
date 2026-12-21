module
public import SP03.TriangleVanishing

/-! A single point on the remaining affine line. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


namespace Sym
def L : Sq C K := of (ten
  (ten 1 0 0 0 0 0 0 0 0 0)
  (ten 697 408 649 765 125 56 803 759 686 871)
  (ten 626 217 319 316 400 544 603 483 912 646)
  (ten 82 782 877 35 801 143 642 893 438 96)
  (ten 938 550 101 868 846 510 399 779 953 317)
  (ten 683 543 173 885 593 434 391 682 552 885)
  (ten 300 892 293 499 638 589 209 994 933 920)
  (ten 64 414 238 691 543 151 880 932 297 14)
  (ten 509 787 955 720 116 953 625 927 768 657)
  (ten 381 129 676 923 386 849 932 114 92 71))

set_option maxHeartbeats 4000000 in
theorem inv : L * mat cfg.chart exampleData=1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,
    Fintype.sum_prod_type,sum_bit,Matrix.one_apply]
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem test : (form cfg.chart exampleData L 0).d ≠ 0 := by decide +kernel

variable {f : Data ℂ} {M : Sq C ℂ}
theorem recover_one (m : M*mat cfg.chart f=1) {y : Z C → ℂ} {z : ℂ}
    (g : linSys cfg.chart f y z) : solution cfg.chart f M (firstKey y) 0 z=y := by
  have h : rhs cfg.chart f (firstKey y) 0 z =
      rhs cfg.chart f (firstKey y) (nextKey y) z := by
    funext i
    have a : ∀ i, cfg.chart.row i ≠ .inl 1 := by decide
    specialize a i
    unfold rhs
    cases e : cfg.chart.row i with
    | inr => rfl
    | inl b => rcases bits b with rfl|rfl; rfl; exact (a e).elim
  rw [solution,h]
  exact recover_sol m g

theorem restricted (m : M*mat cfg.chart f=1) {y : Z C → ℂ} {z : ℂ}
    (g : linSys cfg.chart f y z) (v : quad cfg.chart f 0 y z=0) :
    (form cfg.chart f M 0).eval (firstKey y) 0 z = 0 := by
  rw [form,← conic_quad,conic,recover_one m g,v]

theorem unique {s : Place} {p : Param ℂ} (h : p.diag=s.d) (v : AtParam s p) (w : p.reg) :
    Limit cfg.chart (cfg.data p.diag p.factors) 1 := by
  classical
  let f := cfg.data p.diag p.factors
  have t := fits h v
  obtain ⟨U,m,l⟩ := (t.mat cfg.chart).left L inv
  let F := form cfg.chart f U 0
  have n : F.d ≠ 0 := (same_form t l cfg.chart 0).d.ne test
  have a : F.a = 0 := by
    have q := restricted m (linear_direction w) (isotropic_direction w)
    change F.eval _ 0 0 = 0 at q
    simpa [Form.eval,head_ne v] using q
  refine ⟨{-F.f/F.d},by simp,?_,?_⟩
  · intro y b
    have q : F.eval (firstKey y) 0 1=0 := restricted m b.lin (b.conic 0)
    simp only [Form.eval,a,zero_mul,mul_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add,
      one_pow,mul_one,add_zero] at q
    rw [Finset.mem_singleton,eq_div_iff n,mul_comm]
    exact eq_neg_of_add_eq_zero_left q
  · intro y y' b c e
    exact (recover_one m b.lin).symm.trans (by rw [e,recover_one m c.lin])

end Sym

end SP03.Triple.Triangle
