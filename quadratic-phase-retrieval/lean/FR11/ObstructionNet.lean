module
public import FR11.ObstructionForms

/-!
# Incidence of a distinguished linear factor in a net of binary forms
-/

@[expose] public section
noncomputable section
namespace FR11.Products

open Finset Polynomial NormedSpace
open FR11.ProductCover (V S)
open FR11.Sextic (Fac lin fac_rep fac_snd_ne key Sphere sphere_ne quotient_down sphere_even_constant)
variable {n : ℕ}

theorem continuous_facProd (s : (Block n)) (k : ℕ) :
    Continuous (fun y : (Label n) → Fac => (facProd y s).coeff k) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [facProd]; exact continuous_const
  | @insert i s hi ih =>
    have one (j : ℕ) : Continuous (fun y : (Label n) → Fac => (lin (y i)).coeff j) := by
      simp only [lin, coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs <;> fun_prop
    simp only [facProd, prod_insert hi, coeff_mul]
    exact continuous_finsetSum _ fun j _ => (one j.1).mul (ih j.2)

/-- A real subspace of binary forms, with a normed parameter space. -/
structure Net (n : ℕ) where
  p : V →ₗ[ℝ] ℂ[X]
  inj : Function.Injective p
  deg : ∀ x, (p x).natDegree ≤ 2*n

namespace Net

variable (N : Net n)



theorem ne (x : S) : N.p x.val ≠ 0 :=
  fun h => sphere_ne x (N.inj (h.trans (map_zero N.p).symm))

/-- The extra normalized pair represents the scalar c = b/a in p = c∏lᵢ. -/
abbrev Data (n : ℕ) := S × ((Label n) → Fac) × Fac

def factSet : Set (Data n) :=
  {d | C d.2.2.val.1 * N.p d.1.val = C d.2.2.val.2 * facProd d.2.1 univ}

abbrev Fact := ↥N.factSet


theorem fact_closed : IsClosed N.factSet := by
  have h (k : ℕ) : Continuous (fun d : Data n => (N.p d.1.val).coeff k) :=
    (((lcoeff ℂ k).restrictScalars ℝ).comp N.p).continuous_of_finiteDimensional.comp
      (continuous_subtypeVal.comp continuous_fst)
  have he (p q : ℂ[X]) : p = q ↔ ∀ n : ℕ, p.coeff n = q.coeff n :=
    ⟨by rintro rfl; exact fun _ => rfl, fun h => AddMonoidAlgebra.ext (Finsupp.ext h)⟩
  simp only [factSet, he, Set.ofPred_forall, coeff_C_mul]
  apply isClosed_iInter
  intro n
  apply isClosed_eq
  · exact Continuous.mul (by fun_prop) (h n)
  · exact Continuous.mul (by fun_prop)
      ((continuous_facProd univ n).comp (continuous_fst.comp continuous_snd))

instance fact_compact : CompactSpace N.Fact :=
  isCompact_iff_compactSpace.mp N.fact_closed.isCompact

def signal (d : N.Fact) : S := d.val.1
def factors (d : N.Fact) : (Label n) → Fac := d.val.2.1
def scale (d : N.Fact) : ℂ := d.val.2.2.val.2 / d.val.2.2.val.1

theorem first_ne (d : N.Fact) : d.val.2.2.val.1 ≠ 0 := by
  intro hz
  have h := d.property
  simp only [factSet, Set.mem_ofPred_eq, hz, map_zero, zero_mul] at h
  exact mul_ne_zero (C_ne_zero.mpr (fac_snd_ne _ hz)) (facProd_ne _ _) h.symm

theorem equation (d : N.Fact) :
    N.p (N.signal d).val = C (N.scale d) * facProd (N.factors d) univ := by
  apply mul_left_cancel₀ (C_ne_zero.mpr (N.first_ne d))
  rw [← mul_assoc, ← map_mul, scale, mul_div_cancel₀ _ (N.first_ne d)]
  exact d.property

theorem scale_ne (d : N.Fact) : N.scale d ≠ 0 := by
  intro e
  apply N.ne (N.signal d)
  rw [N.equation, e, map_zero, zero_mul]

theorem signal_cont : Continuous N.signal := continuous_subtypeVal.fst
theorem factors_cont : Continuous N.factors := continuous_subtypeVal.snd.fst
theorem scale_cont : Continuous N.scale :=
  Continuous.div (by fun_prop) (by fun_prop) N.first_ne

theorem mkFact (x : S) (y : (Label n) → Fac) (c : ℂ) (he : N.p x.val = C c * facProd y univ) :
    ∃ d : N.Fact, N.signal d = x ∧ N.factors d = y ∧ N.scale d = c := by
  obtain ⟨w,a,_,h₁,h₂⟩ := fac_rep 1 c (by simp)
  have h₃ : w.val.1 ≠ 0 := by intro h; rw [h,mul_zero] at h₁; exact one_ne_zero h₁
  have h₄ : w.val.1 * c = w.val.2 := by
    calc
      _ = w.val.1 * a * w.val.2 := by rw [mul_assoc, ← h₂]
      _ = _ := by rw [mul_comm _ a, ← h₁, one_mul]
  have hs : (x,y,w) ∈ N.factSet := by
    change C w.val.1 * N.p x.val = C w.val.2 * facProd y univ
    rw [he, ← mul_assoc, ← map_mul, h₄]
  refine ⟨⟨(x,y,w),hs⟩,rfl,rfl,?_⟩
  exact (div_eq_iff h₃).mpr (by rw [mul_comm, h₄])

theorem signal_surj : Function.Surjective N.signal := by
  intro x
  obtain ⟨y,c,hc⟩ := factorize (n := n) univ (N.p x.val) (N.ne x)
    (by simpa [Label] using N.deg x.val)
  obtain ⟨d,hd,_⟩ := N.mkFact x y c hc
  exact ⟨d,hd⟩

theorem reverse (d : N.Fact) :
    ∃ d' : N.Fact, (N.signal d').val = -(N.signal d).val ∧ N.factors d' = N.factors d ∧
      N.scale d' = -N.scale d := by
  let x : S := ⟨-(N.signal d).val, by simp⟩
  have h : N.p x.val = C (-N.scale d) * facProd (N.factors d) univ := by
    rw [show x.val = -(N.signal d).val from rfl, map_neg, N.equation, map_neg, neg_mul]
  obtain ⟨d',hd',he⟩ := N.mkFact x _ _ h
  exact ⟨d', by rw [hd'], he⟩

/-- Incidence of a marked unit factor, including the point at infinity. -/
def incidenceSet : Set (S × Fac) := {z | test n z.2 (N.p z.1.val) = 0}
abbrev Inc := ↥N.incidenceSet

variable [hnz : NeZero n]

def mark (t : N.Fact × (Label n)) : N.Inc :=
  ⟨(N.signal t.1, N.factors t.1 t.2), test_of_mem (N.equation t.1) t.2 rfl⟩

theorem mark_surj : Function.Surjective N.mark := by
  rintro ⟨⟨x,w⟩,hx⟩
  obtain ⟨y,c,h₀,hc⟩ := factorize_with (w := w) (N.ne x) (N.deg x.val) hx
  obtain ⟨d,hd,hy,_⟩ := N.mkFact x y c hc
  refine ⟨(d,0), Subtype.ext ?_⟩
  exact Prod.ext hd (by change N.factors d 0 = w; rw [hy, h₀])

theorem mark_cont : Continuous N.mark := by
  apply continuous_prod_of_discrete_right.mpr
  intro i
  apply Continuous.subtype_mk
  exact N.signal_cont.prodMk ((continuous_apply i).comp N.factors_cont)

instance inc_compact : CompactSpace N.Inc :=
  ⟨by rw [← Set.range_eq_univ.mpr N.mark_surj]; exact isCompact_range N.mark_cont⟩

omit hnz

def pole (u : N.Inc) := u.val.2
theorem pole_cont : Continuous N.pole := continuous_subtypeVal.snd

/-- The real kernel whose sphere is the marked fiber. -/
def testMap (w : Fac) : V →ₗ[ℝ] ℂ := ((test n w).restrictScalars ℝ).comp N.p

def point (w : Fac) (x : Sphere (N.testMap w).ker) : N.Inc :=
  ⟨(⟨x.val.val, x.property⟩, w),
    x.val.property⟩

theorem point_cont (w : Fac) : Continuous (N.point w) := by unfold point; fun_prop

theorem point_surj (u : N.Inc) :
    ∃ x : Sphere (N.testMap (N.pole u)).ker, N.point (N.pole u) x = u := by
  refine ⟨⟨⟨u.val.1.val, u.property⟩, ?_⟩, rfl⟩
  exact u.val.1.property


theorem pole_surj  : Function.Surjective N.pole := by
  intro w
  have hn : (N.testMap w).ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let z : (N.testMap w).ker := ⟨x,hx⟩
  have hz : z ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have hm : NormedSpace.normalize z ∈ Sphere (N.testMap w).ker := by
    rw [Sphere, Metric.mem_sphere, dist_zero_right, norm_normalize hz]
  exact ⟨N.point w ⟨_,hm⟩, rfl⟩

include hnz in
theorem mark_invariant 
    {F : N.Fact × (Label n) → ℤ} (hc : Continuous F)
    (hf : ∀ a b, N.signal a.1 = N.signal b.1 →
      N.factors a.1 a.2 = N.factors b.1 b.2 → F a = F b)
    (hn : ∀ a b, (N.signal b.1).val = -(N.signal a.1).val →
      N.factors b.1 = N.factors a.1 → N.scale b.1 = -N.scale a.1 → a.2 = b.2 → F a = F b)
    (a b : N.Fact × (Label n)) : F a = F b := by
  obtain ⟨g,hg,he⟩ := quotient_down N.mark_cont N.mark_surj hc
    (fun a b h => hf a b (congrArg (fun u => u.val.1) h) (congrArg (fun u => u.val.2) h))
  have hh (u v : N.Inc) (hw : N.pole u = N.pole v) : g u = g v := by
    obtain ⟨x,hx⟩ := N.point_surj u
    have ex := N.point_surj v
    rw [← hw] at ex
    obtain ⟨y,hy⟩ := ex
    refine (congrArg g hx).symm.trans (Eq.trans ?_ (congrArg g hy))
    apply sphere_even_constant (g ∘ N.point (N.pole u)) (hg.comp (N.point_cont _))
    intro i j h
    obtain ⟨⟨d,k⟩,hd⟩ := N.mark_surj (N.point (N.pole u) i)
    obtain ⟨d',hd',hy',hc'⟩ := N.reverse d
    have hj : N.mark (d',k) = N.point (N.pole u) j := by
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · have e : (N.signal d).val = i.val.val := congrArg (fun u => u.val.1.val) hd
        change (N.signal d').val = j.val.val
        rw [hd', e, h]
        simp
      · change N.factors d' k = N.pole u
        rw [hy']
        exact congrArg (fun u => u.val.2) hd
    change g (N.point _ i) = g (N.point _ j)
    rw [← hd, ← hj, he, he]
    exact hn _ _ hd' hy' hc' rfl
  obtain ⟨l,hl,hl'⟩ := quotient_down N.pole_cont (N.pole_surj) hg hh
  let : PreconnectedSpace Fac := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by
      rw [Module.finrank_prod, Complex.finrank_real_complex]; decide)) _ _)
  rw [← he, ← he, ← hl', ← hl']
  exact ((IsLocallyConstant.iff_continuous _).mpr hl).apply_eq_of_preconnectedSpace _ _

end Net
end FR11.Products
