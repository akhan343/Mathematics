module
public import Mathlib

/-!
# A dichotomy for pairs of real quadratic forms

If two quadratic forms have no simultaneous zero off the origin and the
first form has two null lines distinguished by opposite signs of the second,
the ambient space is exactly a plane and the two polar forms are nonsingular.
-/

@[expose] public section
noncomputable section
open scoped Quaternion

namespace FR11.Hopf

abbrev V := ℍ[ℝ]
abbrev Form := V →ₗ[ℝ] V →ₗ[ℝ] ℝ

structure Pair where
  a : Form
  b : Form
  sa : ∀ x y, a x y = a y x
  sb : ∀ x y, b x y = b y x

def Pair.Regular (F : Pair) (K : Submodule ℝ V) : Prop :=
  ∀ x ∈ K, F.a x x = 0 → F.b x x = 0 → x = 0

def Pair.Split (F : Pair) (K : Submodule ℝ V) : Prop :=
  ∃ x ∈ K, ∃ y ∈ K, F.a x x = 0 ∧ F.a y y = 0 ∧ 0 < F.b x x ∧ F.b y y < 0

def Pair.Full (F : Pair) (K : Submodule ℝ V) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, F.a x y = 0 → F.b x y = 0 → x = 0 ∨ y = 0

theorem cont_form (A : Form) {X : Type*} [TopologicalSpace X] {f g : X → V}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => A (f x) (g x)) :=
  (A.toContinuousBilinearMap.continuous.comp hf).clm_apply hg

variable {F : Pair} {K : Submodule ℝ V}

private theorem null_cross (hF : F.Regular K) {x y : V} (hx : x ∈ K) (hy : y ∈ K)
    (ax : F.a x x = 0) (ay : F.a y y = 0)
    (bx : 0 < F.b x x) (byy : F.b y y < 0) : F.a x y ≠ 0 := by
  intro hxy
  let u : ℝ → V := fun t => (1 - t) • x + t • y
  have hu : Continuous u := by unfold u; fun_prop
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    (cont_form F.b hu hu).continuousOn (show (0 : ℝ) ∈ _ from by
      simp only [u, Set.mem_Icc, sub_self, sub_zero, zero_smul, one_smul, add_zero, zero_add]
      exact ⟨byy.le, bx.le⟩)
  have hz : u t = 0 := by
    refine hF _ (K.add_mem (K.smul_mem _ hx) (K.smul_mem _ hy)) ?_ ht
    simp [u, F.sa y x, hxy, ax, ay]
  have hv : (1 - t) • x = -(t • y) := eq_neg_of_add_eq_zero_left hz
  have he := congrArg (fun z => F.b z z) hv
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_neg, LinearMap.neg_apply] at he
  by_cases ht1 : t = 1
  · subst t; simp at he; linarith
  · nlinarith [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ht1))) bx,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) byy.le]

private theorem radical (hF : F.Regular K) {x y : V} (hx : x ∈ K) (hy : y ∈ K)
    (ax : F.a x x = 0) (ay : F.a y y = 0)
    (bx : 0 < F.b x x) (byy : F.b y y < 0)
    {z : V} (hz : z ∈ K) (xz : F.a x z = 0) (yz : F.a y z = 0) : z = 0 := by
  have ha := null_cross hF hx hy ax ay bx byy
  by_cases az : F.a z z = 0
  · rcases lt_trichotomy (F.b z z) 0 with hn | he | hp
    · exact (null_cross hF hx hz ax az bx hn xz).elim
    · exact hF z hz az he
    · exact (null_cross hF hz hy az ay hp byy (by rw [F.sa, yz])).elim
  let c := -F.a z z / (2 * F.a x y)
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr az) (by positivity)
  have hca : 2 * c * F.a x y = -F.a z z := by unfold c; field_simp
  let u : ℝ → V := fun t => (1-t)^2 • x + (t*(1-t)) • z + (c*t^2) • y
  have hu : Continuous u := by unfold u; fun_prop
  have hu0 : u 0 = x := by simp [u]
  have hu1 : u 1 = c • y := by simp [u]
  have hb1 : F.b (u 1) (u 1) < 0 := by
    simp only [hu1, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) byy
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    (cont_form F.b hu hu).continuousOn (show (0 : ℝ) ∈ _ from
      ⟨hb1.le, by simpa only [hu0] using bx.le⟩)
  have hv : u t = 0 := by
    refine hF _ (K.add_mem (K.add_mem (K.smul_mem _ hx) (K.smul_mem _ hz))
      (K.smul_mem _ hy)) ?_ ht
    simp only [u, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, F.sa y x, F.sa z x, F.sa z y, xz, yz, ax, ay]
    linear_combination ((1 - t)^2 * t^2) * hca
  have ha' := congrArg (F.a y) hv
  simp only [u, map_add, map_smul, smul_eq_mul, ay, yz, mul_zero, add_zero,
    map_zero, F.sa y x] at ha'
  have ht1 : t = 1 := by
    have hw := (mul_eq_zero.mp ha').resolve_right ha
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hw)).symm
  subst t
  change F.b (u 1) (u 1) = 0 at ht
  rw [ht] at hb1
  exact (lt_irrefl _ hb1).elim

private theorem plane_coords (hF : F.Regular K) {x y : V} (hx : x ∈ K) (hy : y ∈ K)
    (ax : F.a x x = 0) (ay : F.a y y = 0)
    (bx : 0 < F.b x x) (byy : F.b y y < 0)
    {z : V} (hz : z ∈ K) : ∃ s t : ℝ, z = s • x + t • y := by
  have ha := null_cross hF hx hy ax ay bx byy
  refine ⟨F.a y z / F.a x y, F.a x z / F.a x y, sub_eq_zero.mp ?_⟩
  apply radical hF hx hy ax ay bx byy
  · exact K.sub_mem hz (K.add_mem (K.smul_mem _ hx) (K.smul_mem _ hy))
  · simp only [map_sub, map_add, map_smul, smul_eq_mul, ax, mul_zero, zero_add]
    field_simp
    ring
  · simp only [map_sub, map_add, map_smul, smul_eq_mul, ay, mul_zero, add_zero, F.sa y x]
    field_simp
    ring

theorem Pair.Split.full (h : F.Split K) (hr : F.Regular K) : F.Full K := by
  obtain ⟨x, hx, y, hy, ax, ay, bx, byy⟩ := h
  have ha := null_cross hr hx hy ax ay bx byy
  intro z hz w hw azw bzw
  obtain ⟨s, t, rfl⟩ := plane_coords hr hx hy ax ay bx byy hz
  obtain ⟨u, v, rfl⟩ := plane_coords hr hx hy ax ay bx byy hw
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, F.sa y x, F.sb y x, ax, ay] at azw bzw
  have h1 : s * v + t * u = 0 := by
    apply (mul_eq_zero.mp (show (s * v + t * u) * F.a x y = 0 from by
      linear_combination azw)).resolve_right ha
  have h2 : F.b x x * s * u + F.b y y * t * v = 0 := by
    linear_combination bzw - F.b x y * h1
  by_cases hs : s = 0 ∧ t = 0
  · left; simp [hs.1, hs.2]
  have hd : 0 < F.b x x * s^2 - F.b y y * t^2 := by
    rcases not_and_or.mp hs with h | h
    · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg byy.le (sq_nonneg t)).trans_lt
        (mul_pos bx (sq_pos_of_ne_zero h)))
    · exact sub_pos.mpr ((mul_neg_of_neg_of_pos byy (sq_pos_of_ne_zero h)).trans_le
        (mul_nonneg bx.le (sq_nonneg s)))
  have hu : u = 0 := by
    apply (mul_eq_zero.mp (show (F.b x x * s^2 - F.b y y * t^2) * u = 0 from by
      linear_combination s * h2 - F.b y y * t * h1)).resolve_left hd.ne'
  have hv : v = 0 := by
    apply (mul_eq_zero.mp (show (F.b x x * s^2 - F.b y y * t^2) * v = 0 from by
      linear_combination F.b x x * s * h1 - t * h2)).resolve_left hd.ne'
  right; simp [hu, hv]

private theorem vanish_of_proportional {x y : V} (hx : x ∈ K) (hn : x ≠ 0)
    (hr : F.Regular K) (ha : F.a x x + F.a y y = 0) (hb : F.b x x + F.b y y = 0)
    (t : ℝ) : (1 - t) • x + t • y ≠ 0 := by
  intro hz
  have h : (1 - t) • x = -(t • y) := eq_neg_of_add_eq_zero_left hz
  have aux (L : Form) (hL : L x x + L y y = 0) : L x x = 0 := by
    have he := congrArg (fun z => L z z) h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_neg, LinearMap.neg_apply] at he
    have hp : 0 < (1 - t)^2 + t^2 := by nlinarith [sq_nonneg (2*t-1)]
    apply (mul_eq_zero.mp (show ((1 - t)^2 + t^2) * L x x = 0 from by
      linear_combination he + t^2 * hL)).resolve_left hp.ne'
  exact hn (hr x hx (aux F.a ha) (aux F.b hb))

theorem split_of_opposite (hr : F.Regular K) {x y : V} (hx : x ∈ K) (hy : y ∈ K)
    (hn : x ≠ 0) (ha : F.a x x + F.a y y = 0) (hb : F.b x x + F.b y y = 0) :
    F.Split K := by
  let u : ℝ → V := fun t => (1 - t) • x + t • y
  have hu : Continuous u := by unfold u; fun_prop
  have he : ∃ t : ℝ, F.a (u t) (u t) = 0 := by
    have h := cont_form F.a hu hu
    have hsum : F.a (u 0) (u 0) + F.a (u 1) (u 1) = 0 := by simpa [u] using ha
    rcases le_total 0 (F.a (u 0) (u 0)) with hp | hp
    · exact intermediate_value_univ 1 0 h ⟨by linarith, hp⟩
    · exact intermediate_value_univ 0 1 h ⟨hp, by linarith⟩
  obtain ⟨t, ht⟩ := he
  let v := t • x - (1 - t) • y
  have hv : v ∈ K := K.sub_mem (K.smul_mem t hx) (K.smul_mem _ hy)
  have htu : u t ∈ K := K.add_mem (K.smul_mem _ hx) (K.smul_mem _ hy)
  have htb : F.b (u t) (u t) ≠ 0 := fun h =>
    vanish_of_proportional hx hn hr ha hb t (hr _ htu ht h)
  have aux (L : Form) (hL : L x x + L y y = 0) : L (u t) (u t) + L v v = 0 := by
    simp only [u, v, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination ((1-t)^2+t^2) * hL
  have hav : F.a v v = 0 := by have := aux F.a ha; linarith
  have hbv := aux F.b hb
  rcases htb.lt_or_gt with h | h
  · exact ⟨v, hv, u t, htu, hav, ht, by linarith, h⟩
  exact ⟨u t, htu, v, hv, ht, hav, h, by linarith⟩

theorem Pair.Full.regular (h : F.Full K) : F.Regular K := by
  intro x hx ha hb
  exact (h x hx x hx ha hb).elim id id

private theorem coefficients (a b c d : ℝ) (hp : 0 < a^2 + b^2) :
    ∃ u v : ℝ, c = u*a + 2*v*(-b) ∧ d = u*b + 2*v*a := by
  refine ⟨(a*c + b*d) / (a^2+b^2), (a*d-b*c)/(2*(a^2+b^2)), ?_, ?_⟩
  all_goals field_simp; ring

theorem Pair.Full.split_of_surj (h : F.Full K) {x : V} (hx : x ∈ K) (hn : x ≠ 0)
    (hs : ∀ a b : ℝ, ∃ y ∈ K, F.a x y = a ∧ F.b x y = b) : F.Split K := by
  have hp : 0 < (F.a x x)^2 + (F.b x x)^2 := by
    by_cases ha : F.a x x = 0
    · have hb : F.b x x ≠ 0 := fun hb => hn (h.regular _ hx ha hb)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
  obtain ⟨y, hy, hya, hyb⟩ := hs (-F.b x x) (F.a x x)
  obtain ⟨u, v, hu, hv⟩ := coefficients _ _ (F.a y y) (F.b y y) hp
  let z := y - v • x
  have hz : z ∈ K := K.sub_mem hy (K.smul_mem _ hx)
  have hne (t : ℝ) : z ≠ t • x := by
    intro he
    have h1 := congrArg (F.a x) he
    have h2 := congrArg (F.b x) he
    simp only [z, map_sub, map_smul, smul_eq_mul, hya, hyb] at h1 h2
    have hh : (F.a x x)^2 + (F.b x x)^2 = 0 := by
      linear_combination F.a x x * h2 - F.b x x * h1
    exact hp.ne' hh
  let k := u + v^2
  have ha : F.a z z = k * F.a x x := by
    simp only [z, k, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, F.sa y x, hya, hu]
    ring
  have hb : F.b z z = k * F.b x x := by
    simp only [z, k, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, F.sb y x, hyb, hv]
    ring
  rcases lt_or_ge k 0 with hk | hk
  · have hsqrt := Real.sq_sqrt (neg_nonneg.mpr hk.le)
    refine split_of_opposite h.regular hz (K.smul_mem (Real.sqrt (-k)) hx)
      (fun e => hne 0 (by simpa using e)) ?_ ?_
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ha]
      linear_combination F.a x x * hsqrt
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hb]
      linear_combination F.b x x * hsqrt
  have hsqrt := Real.sq_sqrt hk
  have hm := K.smul_mem (Real.sqrt k) hx
  have hn1 : F.a (z + Real.sqrt k • x) (z - Real.sqrt k • x) = 0 := by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, F.sa x z, ha]
    linear_combination -F.a x x * hsqrt
  have hn2 : F.b (z + Real.sqrt k • x) (z - Real.sqrt k • x) = 0 := by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, F.sb x z, hb]
    linear_combination -F.b x x * hsqrt
  rcases h _ (K.add_mem hz hm) _ (K.sub_mem hz hm) hn1 hn2 with he | he
  · exact (hne (-Real.sqrt k) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left he)).elim
  exact (hne (Real.sqrt k) (sub_eq_zero.mp he)).elim

end FR11.Hopf
