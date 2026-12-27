module
public import MF25.Budgets
public import MF25.Gap
public import MF25.Witness

/-! Transfer of an exact monic box to global coverage, and consequences
of the arithmetic screens. The numerical boxes themselves are external. -/
@[expose] public noncomputable section
namespace MF25
open Polynomial Filter Topology
variable {m r : ℕ} {V : Space ℝ} {p : ℝ[X]}

theorem Reach.dilate (h : Reach m V) (t : ℝ) :
    ∃ W, Reach m W ∧ ∀ f ∈ V, f.comp (C t*X) ∈ W := by
  induction h with
  | start =>
    refine ⟨_,Reach.start,?_⟩
    intro f hf
    obtain ⟨a,b,rfl⟩ := mem_initial.mp hf
    exact mem_initial.mpr ⟨a,b*t,by rw [add_comp,mul_comp,C_comp,C_comp,X_comp,map_mul,mul_assoc]⟩
  | @step n V _ f g hf hg ih =>
    obtain ⟨W,hW,inc⟩ := ih
    refine ⟨_,hW.step (inc f hf) (inc g hg),?_⟩
    intro u hu
    obtain ⟨v,hv,c,rfl⟩ := mem_extend.mp hu
    exact mem_extend.mpr ⟨_,inc v hv,c,by rw [add_comp,mul_comp,C_comp,mul_comp]⟩

theorem Can.dilate (h : Can m p) (t c : ℝ) : Can m (C c*p.comp (C t*X)) := by
  obtain ⟨V,hv,hp⟩ := h.full
  obtain ⟨W,hw,inc⟩ := hv.dilate t
  exact ⟨m,le_rfl,W,hw,cmul_mem (inc _ hp)⟩

theorem dilation_coeff (p : ℝ[X]) (t : ℝ) (i : ℕ) :
    (p.comp (C t*X)).coeff i = p.coeff i * t^i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,
      ← map_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp_all

/-- Uniform box on the monic slice. -/
def MonicBox (m r : ℕ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : Vec r, y (Fin.last r) = 1 →
    (∀ i : Fin (r+1), i.val < r → |y i| ≤ ρ) → y ∈ outputs m r

theorem MonicBox.exact (h : MonicBox m r) (y : Vec r) (hy : y (Fin.last r) ≠ 0) :
    y ∈ outputs m r := by
  obtain ⟨ρ,pos,box⟩ := h
  let a := y (Fin.last r)
  let z := fun (t : ℝ) (i : Fin (r+1)) => (y i / a) * t^(r-i.val)
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i : Fin (r+1), i.val < r → |z t i| ≤ ρ := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i.val < r
    · have cont : Continuous (fun t : ℝ => |z t i|) := by unfold z; fun_prop
      have h0 : |z 0 i| < ρ := by simp [z,zero_pow (show r-i.val ≠ 0 by omega),pos]
      have he := (cont.continuousAt (x:=0)).eventually (gt_mem_nhds h0)
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
      exact fun _ => ht.le
    exact Eventually.of_forall (fun _ e => False.elim (hi e))
  have positive : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,sm⟩ := (positive.and small).exists
  have nt : t ≠ 0 := ne_of_gt (show 0 < t from ht)
  obtain ⟨q,hq,dq,cq⟩ := box (z t) (by simp [z,a,hy]) sm
  have na : a ≠ 0 := hy
  let b := a/t^r
  have nb : b ≠ 0 := div_ne_zero na (pow_ne_zero _ nt)
  have val : ∀ i : Fin (r+1), (C b*q.comp (C t*X)).coeff i = y i := by
    intro i
    rw [coeff_C_mul,dilation_coeff,cq]
    dsimp only [z,b]
    rw [pow_sub₀ t nt (show i.val ≤ r by omega)]
    field_simp
  refine ⟨_,hq.dilate t b,?_,val⟩
  apply degree_eq_of_le_of_coeff_ne_zero
  · rw [← natDegree_le_iff_degree_le, natDegree_C_mul nb,natDegree_comp,
      natDegree_C_mul nt,natDegree_X,mul_one]
    exact (natDegree_eq_of_degree_eq_some dq).le
  · exact (val (Fin.last r)).symm ▸ hy

theorem MonicBox.covered (h : MonicBox m r) : Covered m r :=
  fun y hy => subset_closure (h.exact y hy)

theorem seven_alternatives (h : MonicBox 7 42) : d 7 = 42 ∨ d 7 = 44 := by
  have lo : 42 ≤ d 7 := (maximum 7).2 h.covered
  have hi := seven_upper
  have neq : d 7 ≠ 43 := by
    intro e
    exact missing43 (e ▸ (show Covered 7 (d 7) from (maximum 7).1))
  omega

theorem seven_forbidden {r : ℕ} (h : r = 43 ∨ 45 ≤ r) :
    witness r (Fin.last r) ≠ 0 ∧ witness r ∉ closure (outputs 7 r) := by
  have obs : Obstruction 7 r := by
    rcases h with rfl|h
    · exact seven_gap
    exact seven_equation h
  obtain ⟨q,qn,van⟩ := obs
  refine ⟨(independent r).ne_zero _,fun inside =>
    qn (algebraicIndependent_iff.mp (independent r) q ?_)⟩
  let P := MvPolynomial.map (algebraMap ℚ ℝ) q
  have incl : closure (outputs 7 r) ⊆ {y | MvPolynomial.eval y P = 0} := by
    apply closure_minimal _ (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
    intro y hy
    exact (convert_eval y q).trans (van y hy)
  rw [← convert_eval]
  exact incl inside

#print axioms MF25.seven_forbidden
#print axioms MF25.MonicBox.exact
#print axioms MF25.seven_alternatives
end MF25
