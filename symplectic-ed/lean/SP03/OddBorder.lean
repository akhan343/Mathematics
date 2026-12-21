module
public import SP03.OddWitness

/-! A two-degree border for the odd part, and an upper bound needing no independence hypothesis. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open MvPolynomial Window Submodule
namespace Signs
variable {m d h : ℕ} {U : ComplexMat m} (u : Signs U)

variable {u} {B : Spc m}
theorem spans (s : B ≤ u.wordSpace d) (r : u.wordSpace (d+2) ≤ B ⊔ u.rowSpace h) (x : V m) :
    u.delta x ∈ B ⊔ relations (equations U) := by
  let S := B ⊔ relations (equations U)
  have a : u.wordSpace (d+2) ≤ S :=
    r.trans (sup_le_sup le_rfl (inf_le_left.trans (rows_le _ _)))
  have stay (w : u.Token) (p : V m) (k : u.delta p ∈ S) : u.delta (w.value*p) ∈ S := by
    rw [diff,map_mul,w.eq,← mul_sub,← diff]
    obtain ⟨y,b,z,t,e⟩ := Submodule.mem_sup.mp k
    rw [← e,mul_add]
    exact Submodule.add_mem _ (a (u.act_word w (s b)))
      (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ t))
  suffices u.delta x ∈ S ∧ ∀ i : u.Neg, u.delta (X i.val*x) ∈ S from this.1
  induction x using MvPolynomial.induction_on with
  | C c =>
    have k : C c ∈ words (Entry m) ℂ (d+1) := by
      rw [← mul_one (C c),← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (one_word _)
    exact ⟨a (u.delta_in (increasing _ (Nat.le_succ _) k)),fun _ => a (u.delta_in (times k _))⟩
  | add x y k l =>
    rw [map_add]
    refine ⟨S.add_mem k.1 l.1,fun i => ?_⟩
    rw [mul_add,map_add]; exact S.add_mem (k.2 i) (l.2 i)
  | mul_X x i g =>
    rw [mul_comm x]
    rcases u.subX i with e|e
    · refine ⟨stay (u.single i e) _ g.1,fun j => ?_⟩
      rw [mul_left_comm]; exact stay (u.single i e) _ (g.2 j)
    refine ⟨g.2 ⟨i,e⟩,fun j => ?_⟩
    rw [← mul_assoc]; exact stay (u.duo j ⟨i,e⟩) _ g.1

def oddMap (q : B ≤ u.minusSpace) : B →ₗ[ℂ] u.odd :=
  ((cls U).toLinearMap.comp B.subtype).codRestrict u.odd fun x => by
    apply u.action.mem.mpr
    change u.flip (cls U x.val)= -cls U x.val
    rw [flip_cl,(u.negative _).mp (q x.property),map_neg]

theorem lift_delta (y : u.odd) : ∃ p, cls U (u.delta p)=y.val := by
  obtain ⟨x,b⟩ := Ideal.Quotient.mk_surjective y.val
  change cls U x=y.val at b
  have e : u.flip y.val= -y.val := u.action.minus y
  refine ⟨(2:ℂ)⁻¹ • x,?_⟩
  rw [map_smul,map_smul,diff,map_sub,← flip_cl,b,e,sub_neg_eq_add,← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2:ℂ)≠0)]

theorem onto_odd (s : B ≤ u.wordSpace d) (r : u.wordSpace (d+2) ≤ B ⊔ u.rowSpace h) :
    Function.Surjective (oddMap (s.trans inf_le_right)) := by
  intro y
  obtain ⟨p,g⟩ := lift_delta y
  obtain ⟨b,w,z,l,e⟩ := Submodule.mem_sup.mp (spans s r p)
  refine ⟨⟨b,w⟩,Subtype.ext ?_⟩
  have j : cls U z=0 := Ideal.Quotient.eq_zero_iff_mem.mpr l
  rw [← e,map_add,j,add_zero] at g
  exact g

theorem faithful (q : B ≤ u.minusSpace) (a : Disjoint B (relations (equations U))) :
    Function.Injective (oddMap q) := by
  rw [injective_iff_map_eq_zero]
  intro x h
  have b : cls U x.val=0 := congrArg Subtype.val h
  exact Subtype.ext (Submodule.disjoint_def.mp a x.val x.property
    (Ideal.Quotient.eq_zero_iff_mem.mp b))

theorem upper (g : u.gainAt (d+2) h=u.gainAt d h) : finrank ℂ u.odd ≤ u.gainAt d h := by
  obtain ⟨B,s,_,r,f⟩ := Window.agreement (u.word_le (Nat.le_add_right d 2))
    (le_refl (u.rowSpace h)) g
  let : Module.Finite ℂ B := Module.Finite.iff_fg.mpr ((fg_words d).of_le (s.trans inf_le_left))
  rw [← show finrank ℂ B=u.gainAt d h from f]
  exact LinearMap.finrank_le_finrank_of_surjective (onto_odd s r)

end Signs

end SP03.Odd
