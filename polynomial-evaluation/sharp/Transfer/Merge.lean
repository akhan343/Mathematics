module
public import MF25.Main
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Sharing the first multiplication. A free constant shift supplies
a distinguished linear factor even in the case of two odd degrees. -/
@[expose] public section
namespace MF25
open Polynomial

namespace Merge
variable {m n r s : ℕ} {V W : Space ℝ} {f g : ℝ[X]}
noncomputable def quad : Space ℝ := extend (initial ℝ) (X*X)
theorem quad_reach : Reach 1 quad := by
  have x : X ∈ initial ℝ := mem_initial.mpr ⟨0,1,by simp⟩
  exact Reach.start.step x x

theorem first (h : Reach 1 V) : V ≤ quad := by
  cases h with
  | @step _ W base f g hf hg =>
    cases base
    refine sup_le (old _ _) ((Submodule.span_singleton_le_iff_mem ..).mpr ?_)
    obtain ⟨a,b,rfl⟩ := mem_initial.mp hf
    obtain ⟨c,d,rfl⟩ := mem_initial.mp hg
    refine mem_extend.mpr ⟨C (a*c) + C (a*d + b*c)*X,
      mem_initial.mpr ⟨_,_,rfl⟩,b*d,?_⟩
    simp only [map_mul,map_add]; ring

/-- Replay the other program, omitting its first product. -/
theorem combine (hV : Reach m V) (q : quad ≤ V)
    (hW : Reach (n+1) W) : ∃ U, Reach (m+n) U ∧ V ≤ U ∧ W ≤ U := by
  induction n generalizing W with
  | zero => exact ⟨V,hV,le_rfl,(first hW).trans q⟩
  | succ n ih =>
    cases hW with
    | @step _ W h f g hf hg =>
      obtain ⟨U,u,vw,wu⟩ := ih h
      exact ⟨_,u.step (wu hf) (wu hg),vw.trans (old _ _),sup_le_sup_right wu _⟩

theorem enlarge (h : Reach (m+1) V) : ∃ W, Reach (m+1) W ∧ quad ≤ W ∧ V ≤ W := by
  simpa [Nat.add_comm 1 m] using combine quad_reach le_rfl h

theorem product (a : Can (m+1) f) (b : Can (n+1) g) (c : ℝ) :
    Can (m+1+(n+1)) (f*g + C c) := by
  obtain ⟨V,v,hf⟩ := a.full
  obtain ⟨W,w,hg⟩ := b.full
  obtain ⟨V',v',q,i⟩ := enlarge v
  obtain ⟨U,u,j,k⟩ := combine v' q w
  have hc : C c ∈ initial ℝ := mem_initial.mpr ⟨c,0,by simp⟩
  exact ⟨_,le_rfl,_,u.step (j (i hf)) (k hg),
    Submodule.add_mem _ (fresh _ _) (old _ _ (j (q (old _ _ hc))))⟩

theorem splitX {r s : ℕ} {p : ℝ[X]} (nz : p ≠ 0) (h : p.natDegree + 1 = r+s) :
    ∃ f g : ℝ[X], f.natDegree = r ∧ g.natDegree = s ∧ X*p = f*g := by
  by_cases hr : r = 0
  · exact ⟨1,X*p,by simp [hr],by rw [natDegree_mul X_ne_zero nz,natDegree_X]; omega,by simp⟩
  by_cases hs : s = 0
  · exact ⟨X*p,1,by rw [natDegree_mul X_ne_zero nz,natDegree_X]; omega,by simp [hs],by simp⟩
  obtain ⟨a,ha,b,rfl⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos p (by omega)) nz
  have hb : b ≠ 0 := right_ne_zero_of_mul nz
  rw [natDegree_mul ha.ne_zero hb] at h
  have pos := ha.natDegree_pos
  have cap := ha.natDegree_le_two
  by_cases le : a.natDegree ≤ r
  · obtain ⟨f,g,hf,hg,e⟩ := splitX (r:=r-a.natDegree) (s:=s) hb (by omega)
    have nf : f ≠ 0 := left_ne_zero_of_mul (e ▸ mul_ne_zero X_ne_zero hb : f*g ≠ 0)
    exact ⟨a*f,g,by rw [natDegree_mul ha.ne_zero nf]; omega,hg,by rw [mul_left_comm,e,mul_assoc]⟩
  obtain ⟨f,g,hf,hg,e⟩ := splitX (r:=r) (s:=s-a.natDegree) hb (by omega)
  have ng : g ≠ 0 := right_ne_zero_of_mul (e ▸ mul_ne_zero X_ne_zero hb : f*g ≠ 0)
  exact ⟨f,a*g,hf,by rw [natDegree_mul ha.ne_zero ng]; omega,
    by rw [mul_left_comm,e,mul_left_comm a]⟩
termination_by r+s
decreasing_by all_goals omega

theorem decompose {p : ℝ[X]} (h : p.degree = ((r+s:ℕ) : WithBot ℕ)) (pos : 0 < r+s) :
    ∃ f g : ℝ[X], f.degree = (r : WithBot ℕ) ∧ g.degree = (s : WithBot ℕ) ∧
      p = f*g + C (p.coeff 0) := by
  have deg := natDegree_eq_of_degree_eq_some h
  have nz : p.divX ≠ 0 := by
    intro he
    have := divX_eq_zero_iff.mp he
    rw [this,natDegree_C] at deg; omega
  have hd : (X * p.divX + C (p.coeff 0)).natDegree = r+s := by rw [X_mul_divX_add,deg]
  rw [natDegree_add_C,natDegree_mul X_ne_zero nz,natDegree_X] at hd
  obtain ⟨f,g,hf,hg,e⟩ := splitX (r:=r) (s:=s) nz (by omega)
  have ne : f*g ≠ 0 := e ▸ mul_ne_zero X_ne_zero nz
  exact ⟨f,g,by rw [degree_eq_natDegree (left_ne_zero_of_mul ne),hf],
    by rw [degree_eq_natDegree (right_ne_zero_of_mul ne),hg], by rw [← e,X_mul_divX_add]⟩
end Merge
end MF25
