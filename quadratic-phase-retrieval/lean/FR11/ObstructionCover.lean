module

public import Mathlib

/-!
# A continuous choice from an unbranched finite family over a two-sphere

A sphere is parametrized by an interval times a connected equator, with
each end circle collapsed. Lifting this homotopy gives a global section.
We will apply this to the classes of roots indistinguishable by transpositions.
-/

@[expose] public section
noncomputable section
open scoped Topology unitInterval
open Topology NormedSpace

namespace FR11.ProductCover

abbrev V := ℝ × (ℝ × ℝ)
abbrev S := Metric.sphere (0 : V) 1
abbrev Y := Metric.sphere (0 : ℝ × ℝ) 1

theorem dim : Module.finrank ℝ V = 3 := by simp [V, Module.finrank_prod]

theorem connected_S : ConnectedSpace S :=
  isConnected_iff_connectedSpace.mp <| isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (show 1 < Module.finrank ℝ V by rw [dim]; decide))
      0 (by norm_num)

theorem connected_Y : ConnectedSpace Y :=
  isConnected_iff_connectedSpace.mp <| isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (show 1 < Module.finrank ℝ (ℝ × ℝ) by
      simp [Module.finrank_prod])) 0 (by norm_num)

def a (t : I) : ℝ := 2 * t.val - 1
def r (t : I) : ℝ := 1 - |a t|
def raw (u : I × Y) : V := (a u.1, r u.1 • u.2.val)
def gauge (v : V) : ℝ := |v.1| + ‖v.2‖

theorem raw_gauge (u : I × Y) : gauge (raw u) = 1 := by
  have hr : 0 ≤ r u.1 := sub_nonneg.mpr <| abs_le.mpr (by
    unfold a
    constructor <;> linarith [u.1.property.1, u.1.property.2])
  simp only [gauge, raw, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  simp [r]

theorem raw_ne (u : I × Y) : raw u ≠ 0 := by
  intro h
  have e := raw_gauge u
  rw [h] at e
  simp [gauge] at e

def suspend : C(I × Y, S) where
  toFun u := ⟨NormedSpace.normalize (raw u), by
    rw [Metric.mem_sphere, dist_zero_right, norm_normalize (raw_ne u)]⟩
  continuous_toFun := by
    have hc : Continuous raw := by unfold raw r a; fun_prop
    apply Continuous.subtype_mk
    exact (hc.norm.inv₀ (fun u => norm_ne_zero_iff.mpr (raw_ne u))).smul hc

theorem raw_eq {u v : I × Y} (h : suspend u = suspend v) : raw u = raw v := by
  have he : NormedSpace.normalize (raw u) = NormedSpace.normalize (raw v) :=
    congrArg Subtype.val h
  have hg (w : I × Y) : gauge (NormedSpace.normalize (raw w)) = ‖raw w‖⁻¹ := by
    have hmul (x : V) (s : ℝ) : gauge (s • x) = |s| * gauge x := by
      simp [gauge, norm_smul, Real.norm_eq_abs, abs_mul, mul_add]
    rw [NormedSpace.normalize, hmul, raw_gauge, mul_one, abs_of_nonneg (by positivity)]
  have e := congrArg gauge he
  rw [hg, hg] at e
  have he' := inv_injective e
  exact (norm_smul_normalize (raw u)).symm.trans (by rw [he, he', norm_smul_normalize])

theorem suspend_surj : Function.Surjective suspend := by
  let : ConnectedSpace Y := connected_Y
  intro x
  let k := gauge x.val
  have hk : 0 < k := by
    have hn : ‖x.val‖ = 1 := by simp
    rw [Prod.norm_def, Real.norm_eq_abs] at hn
    unfold k gauge
    rcases max_choice |x.val.1| ‖x.val.2‖ with h | h <;>
      linarith [norm_nonneg x.val.2, abs_nonneg x.val.1]
  have ha : |x.val.1/k| ≤ 1 := by
    rw [abs_div, abs_of_pos hk, div_le_iff₀ hk, one_mul]
    unfold k gauge
    linarith [norm_nonneg x.val.2]
  let t : I := ⟨(x.val.1/k+1)/2, by
    have := abs_le.mp ha
    constructor <;> linarith [this.1,this.2]⟩
  have ht : a t = x.val.1/k := by dsimp [a,t]; ring
  have hr : r t = k⁻¹ * ‖x.val.2‖ := by
    rw [r,ht,abs_div,abs_of_pos hk]
    field_simp
    unfold k gauge
    ring
  obtain ⟨y,hy⟩ : ∃ y : Y, ‖x.val.2‖ • y.val = x.val.2 := by
    by_cases hn : x.val.2 = 0
    · exact ⟨Classical.arbitrary Y, by rw [hn, norm_zero, zero_smul]⟩
    · exact ⟨⟨NormedSpace.normalize x.val.2, by
        rw [Metric.mem_sphere, dist_zero_right, norm_normalize hn]⟩, norm_smul_normalize _⟩
  have he : raw (t,y) = k⁻¹ • x.val := by
    apply Prod.ext
    · change a t = k⁻¹ * x.val.1
      rw [ht, div_eq_inv_mul]
    · change r t • y.val = k⁻¹ • x.val.2
      rw [hr, mul_smul, hy]
  refine ⟨(t,y), Subtype.ext ?_⟩
  change NormedSpace.normalize (raw (t,y)) = x.val
  rw [he, normalize_smul_of_pos (inv_pos.mpr hk), normalize_eq_self_of_norm_eq_one (by simp)]

theorem sphere_section {E : Type} [TopologicalSpace E] {q : E → S}
    (hc : IsCoveringMap q) (hs : Function.Surjective q) :
    ∃ s : S → E, Continuous s ∧ ∀ x, q (s x) = x := by
  let : ConnectedSpace Y := connected_Y
  obtain ⟨b,hb⟩ := hs (suspend (0,Classical.arbitrary Y))
  let f : C(Y,E) := ContinuousMap.const Y b
  have hz : ∀ y : Y, suspend (0,y) = q (f y) := by
    intro y
    change suspend (0,y) = q b
    rw [hb]
    apply Subtype.ext
    change NormedSpace.normalize (raw (0,y)) = NormedSpace.normalize (raw (0,_))
    simp [raw,r,a]
  let g := hc.liftHomotopy suspend f hz
  have hg (u : I × Y) : q (g u) = suspend u := congrFun (hc.liftHomotopy_lifts suspend f hz) u
  have same (u v : I × Y) (he : suspend u = suspend v) : g u = g v := by
    rcases u with ⟨t,y⟩
    rcases v with ⟨t',y'⟩
    have h := raw_eq he
    have h₁ : a t = a t' := congrArg Prod.fst h
    have h₂ : t = t' := by apply Subtype.ext; unfold a at h₁; linarith
    subst t'
    by_cases h₃ : r t = 0
    · refine hc.const_of_comp (g := fun w : Y => g (t,w)) (by fun_prop) ?_ y y'
      intro i j
      rw [hg,hg]
      apply Subtype.ext
      change NormedSpace.normalize (raw (t,i)) = NormedSpace.normalize (raw (t,j))
      simp [raw,h₃]
    · have he' : r t • y.val = r t • y'.val := congrArg Prod.snd h
      rw [show y = y' from Subtype.ext (smul_right_injective _ h₃ he')]
  have hQ := suspend.continuous.isClosedMap.isQuotientMap suspend.continuous suspend_surj
  choose v hv using suspend_surj
  refine ⟨g ∘ v,?_,fun x => (hg _).trans (hv x)⟩
  rw [hQ.continuous_iff]
  have he : (g ∘ v) ∘ suspend = g := by funext u; exact same _ _ (hv _)
  rw [he]
  exact g.continuous

end FR11.ProductCover
