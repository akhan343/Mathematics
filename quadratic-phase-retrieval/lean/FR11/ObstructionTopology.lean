module

public import FR11.ObstructionRoots

/-!
# The compact space of factorizations and its two projections

The root incidence is the image of the compact space of ordered factorizations
with a distinguished factor. The fiber over a given factor is the unit sphere
of a real linear kernel of codimension at most two. Its quotient by the
antipodal action is connected, even when the kernel has dimension one.
-/
@[expose] public section
noncomputable section
namespace FR11.Sextic

open Finset Polynomial NormedSpace

theorem continuous_facProd (s : Block) (k : ℕ) :
    Continuous (fun y : Label → Fac => (facProd y s).coeff k) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [facProd]; exact continuous_const
  | @insert i s hi ih =>
    have one (j : ℕ) : Continuous (fun y : Label → Fac => (lin (y i)).coeff j) := by
      simp only [lin, coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs <;> fun_prop
    simp only [facProd, prod_insert hi, coeff_mul]
    exact continuous_finsetSum _ fun j _ => (one j.1).mul (ih j.2)

/-- A real subspace of sextics, with a normed parameter space. -/
structure Net (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  p : V →ₗ[ℝ] ℂ[X]
  inj : Function.Injective p
  deg : ∀ x, (p x).natDegree ≤ 6

abbrev Sphere (V : Type) [NormedAddCommGroup V] := Metric.sphere (0 : V) 1

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem sphere_ne (x : Sphere V) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

theorem sphere_even_constant (f : Sphere V → ℤ) (hf : Continuous f)
    (he : ∀ x y : Sphere V, x.val = -y.val → f x = f y) (x y : Sphere V) : f x = f y := by
  by_cases h : 1 < Module.finrank ℝ V
  · let : PreconnectedSpace (Sphere V) :=
      isPreconnected_iff_preconnectedSpace.mp
        (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank h) _ _)
    exact ((IsLocallyConstant.iff_continuous _).mpr hf).apply_eq_of_preconnectedSpace _ _
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp (le_of_not_gt h)
  obtain ⟨a,ha⟩ := hv x.val
  obtain ⟨b,hb⟩ := hv y.val
  have hv0 : v ≠ 0 := by rintro rfl; exact sphere_ne x (by rw [← ha, smul_zero])
  have hn : |a| = |b| := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hv0)
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← norm_smul, ← norm_smul, ha, hb]
    simp
  rcases abs_eq_abs.mp hn with e | e
  · exact congrArg f (Subtype.ext (by rw [← ha, ← hb, e]))
  · exact he x y (by rw [← ha, ← hb, e, neg_smul])

theorem quotient_down {A B : Type} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [T2Space B] {q : A → B} (hq : Continuous q) (hs : Function.Surjective q)
    {f : A → ℤ} (hf : Continuous f) (he : ∀ a b, q a = q b → f a = f b) :
    ∃ g : B → ℤ, Continuous g ∧ ∀ a, g (q a) = f a := by
  have hQ := hq.isClosedMap.isQuotientMap hq hs
  choose r hr using hs
  have h : (f ∘ r) ∘ q = f := by funext a; exact he _ _ (hr (q a))
  refine ⟨f ∘ r, ?_, fun a => congrFun h a⟩
  rw [hQ.continuous_iff, h]
  exact hf

namespace Net

variable (N : Net V)

omit [FiniteDimensional ℝ V]

theorem ne (x : Sphere V) : N.p x.val ≠ 0 :=
  fun h => sphere_ne x (N.inj (h.trans (map_zero N.p).symm))

/-- The extra normalized pair represents the scalar c = b/a in p = c∏lᵢ. -/
abbrev Data (V : Type) [NormedAddCommGroup V] := Sphere V × (Label → Fac) × Fac

def factSet : Set (Data V) :=
  {d | C d.2.2.val.1 * N.p d.1.val = C d.2.2.val.2 * facProd d.2.1 univ}

abbrev Fact := ↥N.factSet

include fdV in
theorem fact_closed : IsClosed N.factSet := by
  have h (n : ℕ) : Continuous (fun d : Data V => (N.p d.1.val).coeff n) :=
    (((lcoeff ℂ n).restrictScalars ℝ).comp N.p).continuous_of_finiteDimensional.comp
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

def signal (d : N.Fact) : Sphere V := d.val.1
def factors (d : N.Fact) : Label → Fac := d.val.2.1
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

theorem mkFact (x : Sphere V) (y : Label → Fac) (c : ℂ) (he : N.p x.val = C c * facProd y univ) :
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
  obtain ⟨y,c,hc⟩ := factorize univ (N.p x.val) (N.ne x)
    (by simpa [Label] using N.deg x.val)
  obtain ⟨d,hd,_⟩ := N.mkFact x y c hc
  exact ⟨d,hd⟩

theorem reverse (d : N.Fact) :
    ∃ d' : N.Fact, (N.signal d').val = -(N.signal d).val ∧ N.factors d' = N.factors d ∧
      N.scale d' = -N.scale d := by
  let x : Sphere V := ⟨-(N.signal d).val, by simp⟩
  have h : N.p x.val = C (-N.scale d) * facProd (N.factors d) univ := by
    rw [show x.val = -(N.signal d).val from rfl, map_neg, N.equation, map_neg, neg_mul]
  obtain ⟨d',hd',he⟩ := N.mkFact x _ _ h
  exact ⟨d', by rw [hd'], he⟩

/-- Incidence of a marked unit factor, including the point at infinity. -/
def incidenceSet : Set (Sphere V × Fac) := {z | test z.2 (N.p z.1.val) = 0}
abbrev Inc := ↥N.incidenceSet

def mark (t : N.Fact × Label) : N.Inc :=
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

def pole (u : N.Inc) := u.val.2
theorem pole_cont : Continuous N.pole := continuous_subtypeVal.snd

/-- The real kernel whose sphere is the marked fiber. -/
def testMap (w : Fac) : V →ₗ[ℝ] ℂ := ((test w).restrictScalars ℝ).comp N.p

def point (w : Fac) (x : Sphere (N.testMap w).ker) : N.Inc :=
  ⟨(⟨x.val.val, x.property⟩, w),
    x.val.property⟩

theorem point_cont (w : Fac) : Continuous (N.point w) := by unfold point; fun_prop

theorem point_surj (u : N.Inc) :
    ∃ x : Sphere (N.testMap (N.pole u)).ker, N.point (N.pole u) x = u := by
  refine ⟨⟨⟨u.val.1.val, u.property⟩, ?_⟩, rfl⟩
  exact u.val.1.property

include fdV
theorem pole_surj (dim : 2 < Module.finrank ℝ V) : Function.Surjective N.pole := by
  intro w
  have hn : (N.testMap w).ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using dim)
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let z : (N.testMap w).ker := ⟨x,hx⟩
  have hz : z ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have hm : NormedSpace.normalize z ∈ Sphere (N.testMap w).ker := by
    rw [Sphere, Metric.mem_sphere, dist_zero_right, norm_normalize hz]
  exact ⟨N.point w ⟨_,hm⟩, rfl⟩

theorem mark_invariant (dim : 2 < Module.finrank ℝ V)
    {F : N.Fact × Label → ℤ} (hc : Continuous F)
    (hf : ∀ a b, N.signal a.1 = N.signal b.1 →
      N.factors a.1 a.2 = N.factors b.1 b.2 → F a = F b)
    (hn : ∀ a b, (N.signal b.1).val = -(N.signal a.1).val →
      N.factors b.1 = N.factors a.1 → N.scale b.1 = -N.scale a.1 → a.2 = b.2 → F a = F b)
    (a b : N.Fact × Label) : F a = F b := by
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
  obtain ⟨l,hl,hl'⟩ := quotient_down N.pole_cont (N.pole_surj dim) hg hh
  let : PreconnectedSpace Fac := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by
      rw [Module.finrank_prod, Complex.finrank_real_complex]; decide)) _ _)
  rw [← he, ← he, ← hl', ← hl']
  exact ((IsLocallyConstant.iff_continuous _).mpr hl).apply_eq_of_preconnectedSpace _ _

end Net
end FR11.Sextic
