module
public import FR11.HopfPath

/-!
# A hyperplane obstruction for three quaternionic Hopf blocks

Consider three imaginary quaternion measurements on the two entries and
their sum. No two extra scalar quadratics suffice for phase retrieval on
a real hyperplane of quaternionic two-space. The axes can be arbitrary.
-/

@[expose] public section
noncomputable section
open scoped Quaternion
namespace FR11.Hopf

abbrev Space := V × V
abbrev Extra := Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ

def block (u x : V) := star x * u * x

def cross (u x y : V) := star x * u * y + star y * u * x

structure Axis (u : V) : Prop where
  sq : u * u = -1
  imag : star u = -u

variable {u v w : V}

theorem Axis.ne (hu : Axis u) : u ≠ 0 := by
  intro h
  have hs := hu.sq
  simp [h] at hs

theorem Axis.block_imag (hu : Axis u) (x : V) : star (block u x) = -block u x := by
  simp [block, star_mul, hu.imag, mul_assoc]

theorem Axis.cross_zero (hu : Axis u) (t : ℝ) (x : V) :
    cross u x (t • (u * x)) = 0 := by
  simp [cross, star_mul, hu.imag, mul_assoc]

structure Frame (u v w : V) where
  X : ℝ → V →ₗ[ℝ] Space
  Y : ℝ → V →ₗ[ℝ] Space
  J : V → V
  cX : Continuous (fun p : ℝ × V => X p.1 p.2)
  cY : Continuous (fun p : ℝ × V => Y p.1 p.2)
  X1 : ∀ z, X 1 z = X 0 z
  Y1 : ∀ z, Y 1 z = -Y 0 z
  JX : ∀ z, X 0 (J z) = Y 0 z
  JY : ∀ z, Y 0 (J z) = -X 0 z
  Xne : ∀ (t : ℝ) (z : V), z ≠ 0 → X t z ≠ 0
  Yne : ∀ (t : ℝ) (z : V), z ≠ 0 → Y t z ≠ 0
  z1 : ∀ t z, cross u (X t z).1 (Y t z).1 = 0
  z2 : ∀ t z, cross v (X t z).2 (Y t z).2 = 0
  z3 : ∀ t z, cross w ((X t z).1 + (X t z).2) ((Y t z).1 + (Y t z).2) = 0

namespace Frame
variable (P : Frame u v w) (h : Space →ₗ[ℝ] ℝ) (E F : Extra)

def polar (t : ℝ) : Form :=
  (E.compl₁₂ (P.X t) (P.Y t)) + (E.compl₁₂ (P.X t) (P.Y t)).flip

theorem polar_apply (t : ℝ) (z z' : V) :
    P.polar E t z z' = E (P.X t z) (P.Y t z') + E (P.X t z') (P.Y t z) := rfl

theorem polar_sym (t : ℝ) (z z' : V) : P.polar E t z z' = P.polar E t z' z := add_comm _ _

theorem polar_cont : Continuous (fun p : ℝ × V × V => P.polar E p.1 p.2.1 p.2.2) := by
  have ht : Continuous (fun p : ℝ × V × V => p.1) := continuous_fst
  have hx : Continuous (fun p : ℝ × V × V => p.2.1) := by fun_prop
  have hy : Continuous (fun p : ℝ × V × V => p.2.2) := by fun_prop
  have he := E.toContinuousBilinearMap.continuous
  exact ((he.comp (P.cX.comp (ht.prodMk hx))).clm_apply (P.cY.comp (ht.prodMk hy))).add
    ((he.comp (P.cX.comp (ht.prodMk hy))).clm_apply (P.cY.comp (ht.prodMk hx)))

theorem polar_flip (z z' : V) : P.polar E 1 z z' = -P.polar E 0 z z' := by
  rw [polar_apply, polar_apply, P.X1, P.X1, P.Y1, P.Y1, map_neg, map_neg, neg_add]

def system : System where
  c t := h.comp (P.X t)
  d t := h.comp (P.Y t)
  F t := ⟨P.polar E t, P.polar F t, P.polar_sym E t, P.polar_sym F t⟩
  cc := h.continuous_of_finiteDimensional.comp P.cX
  cd := h.continuous_of_finiteDimensional.comp P.cY
  ca := P.polar_cont E
  cb := P.polar_cont F
  c1 z := by simp [P.X1]
  d1 z := by simp [P.Y1]
  a1 := P.polar_flip E
  b1 := P.polar_flip F

theorem polar_opposite (he : ∀ x y, E x y = E y x) (z : V) :
    P.polar E 0 z z + P.polar E 0 (P.J z) (P.J z) = 0 := by
  simp only [polar_apply, P.JX, P.JY, map_neg, he (P.Y 0 z) (P.X 0 z)]
  ring

include P in
theorem collision (he : ∀ x y, E x y = E y x) (hf : ∀ x y, F x y = F y x) :
    ∃ x y : Space, x ≠ 0 ∧ y ≠ 0 ∧ h x = 0 ∧ h y = 0 ∧
      cross u x.1 y.1 = 0 ∧ cross v x.2 y.2 = 0 ∧ cross w (x.1 + x.2) (y.1 + y.2) = 0 ∧
      E x y = 0 ∧ F x y = 0 := by
  let S := P.system h E F
  have hmem (t : ℝ) (z : V) : z ∈ S.K t ↔ h (P.X t z) = 0 ∧ h (P.Y t z) = 0 := S.mem t z
  by_contra hn
  have hr : ∀ t, (S.F t).Regular (S.K t) := by
    intro t z hz ha hb
    by_contra hz'
    obtain ⟨hx, hy⟩ := (hmem _ _).mp hz
    refine hn ⟨P.X t z, P.Y t z, P.Xne t z hz', P.Yne t z hz', hx, hy,
      P.z1 t z, P.z2 t z, P.z3 t z, ?_, ?_⟩
    · change E (P.X t z) (P.Y t z) + E (P.X t z) (P.Y t z) = 0 at ha
      linarith
    · change F (P.X t z) (P.Y t z) + F (P.X t z) (P.Y t z) = 0 at hb
      linarith
  apply S.impossible hr
  obtain ⟨z, hz, hz'⟩ := S.exists_ne 0
  obtain ⟨hx, hy⟩ := (hmem _ _).mp hz
  have hj : P.J z ∈ S.K 0 := by simp [hmem, P.JX, P.JY, hx, hy]
  exact split_of_opposite (hr 0) hz hj hz' (P.polar_opposite E he z) (P.polar_opposite F hf z)

end Frame

namespace Rotation

def a (t : ℝ) := 1 - 2*t
def b (t : ℝ) := a t + t*(1-t)
def c (t : ℝ) := a t + 2*t*(1-t)

theorem bc (t : ℝ) (hb : b t = 0) (hc : c t = 0) : False := by
  unfold c b a at *
  apply one_ne_zero (α := ℝ)
  linear_combination (-2-4*t)*hb + (2*t+3)*hc

theorem ab (t : ℝ) (ha : a t = 0) (hb : b t = 0) : False :=
  bc t hb (by unfold b c at *; linarith)

theorem ac (t : ℝ) (ha : a t = 0) (hc : c t = 0) : False :=
  bc t (by unfold b c at *; linarith) hc

def diff (u w : V) (t : ℝ) := a t • u - c t • w
def denom (v w : V) (t : ℝ) := b t • v - c t • w
def ratio (u v w : V) (t : ℝ) := -((denom v w t)⁻¹ * diff u w t)

def Independent (v w : V) : Prop := ∀ s t : ℝ, s • v = t • w → s = 0 ∧ t = 0

theorem den_ne (h : Independent v w) (t : ℝ) : denom v w t ≠ 0 := by
  intro he
  obtain ⟨hb,hc⟩ := h _ _ (sub_eq_zero.mp he)
  exact bc t hb hc

theorem ratio_eq (h : Independent v w) (t : ℝ) :
    denom v w t * ratio u v w t = -diff u w t := by
  unfold ratio
  rw [mul_neg, mul_inv_cancel_left₀ (den_ne h t)]

theorem ratio_cont (u : V) (h : Independent v w) : Continuous (ratio u v w) := by
  have hc : Continuous (denom v w) := by unfold denom b c a; fun_prop
  have ha : Continuous (diff u w) := by unfold diff c a; fun_prop
  exact (((hc.inv₀ (den_ne h)).mul ha).neg)

theorem ratio_flip (u v w : V) : ratio u v w 1 = ratio u v w 0 := by
  have hd : denom v w 1 = -denom v w 0 := by norm_num [denom,b,c,a]; abel
  have hf : diff u w 1 = -diff u w 0 := by norm_num [diff,c,a]; abel
  simp [ratio, hd, hf]

theorem ratio_sum (u : V) (h : Independent v w) (t : ℝ) (z : V) :
    a t • (u*z) + b t • (v*(ratio u v w t*z)) =
      c t • (w*(z + ratio u v w t*z)) := by
  have he := congrArg (fun p => p * z) (ratio_eq (u := u) h t)
  simp only [denom, diff, sub_mul, neg_mul, smul_mul_assoc, mul_assoc] at he
  rw [mul_add, smul_add]
  rw [neg_sub] at he
  rw [add_comm]
  exact sub_eq_sub_iff_add_eq_add.mp he

theorem ratio_intertwine (hu : Axis u) (hv : Axis v) (hw : Axis w)
    (h : Independent v w) : ratio u v w 0 * u = v * ratio u v w 0 := by
  have he : (v-w)*ratio u v w 0 = -(u-w) := by
    simpa [denom, diff, a, b, c] using (ratio_eq (u := u) h 0)
  have hn : v - w ≠ 0 := by simpa [denom,b,c,a] using den_ne h 0
  have aux {z : V} (hz : Axis z) : (z-w)*z = -w*(z-w) := by
    rw [sub_mul, hz.sq, neg_mul, mul_sub, hw.sq]
    abel
  apply mul_left_cancel₀ hn
  rw [← mul_assoc, he, neg_mul, aux hu, ← mul_assoc, aux hv, mul_assoc, he, mul_neg]

def X (u v w : V) (t : ℝ) : V →ₗ[ℝ] Space :=
  LinearMap.prod LinearMap.id (LinearMap.mulLeft ℝ (ratio u v w t))

def Y (u v w : V) (t : ℝ) : V →ₗ[ℝ] Space :=
  (a t • LinearMap.mulLeft ℝ u).prod
    (b t • (LinearMap.mulLeft ℝ v).comp (LinearMap.mulLeft ℝ (ratio u v w t)))

theorem X_apply (u v w : V) (t : ℝ) (z : V) :
    X u v w t z = (z, ratio u v w t*z) := rfl

theorem Y_apply (u v w : V) (t : ℝ) (z : V) :
    Y u v w t z = (a t • (u*z), b t • (v*(ratio u v w t*z))) := rfl

theorem JX (hu : Axis u) (hv : Axis v) (hw : Axis w)
    (h : Independent v w) (z : V) : X u v w 0 (u*z) = Y u v w 0 z := by
  simp [X_apply, Y_apply, a, b, ← mul_assoc, ratio_intertwine hu hv hw h]

theorem Yne (hu : Axis u) (hv : Axis v) (hw : Axis w)
    (h : Independent v w) (t : ℝ) (z : V) (hz : z ≠ 0) : Y u v w t z ≠ 0 := by
  intro he
  have h₁ : a t • (u*z) = 0 := congrArg Prod.fst he
  have ha : a t = 0 := (smul_eq_zero.mp h₁).resolve_right (mul_ne_zero hu.ne hz)
  have h₂ : b t • (v*(ratio u v w t*z)) = 0 := congrArg Prod.snd he
  have hb := ab t ha
  have hc := ac t ha
  have hr : ratio u v w t = 0 := by
    have hm := (smul_eq_zero.mp h₂).resolve_left hb
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hv.ne)).resolve_right hz
  have hd := ratio_eq (u := u) h t
  simp [hr, diff, ha] at hd
  exact hc ((smul_eq_zero.mp hd.symm).resolve_right hw.ne)

def generic (hu : Axis u) (hv : Axis v) (hw : Axis w)
    (h : Independent v w) : Frame u v w where
  X := X u v w
  Y := Y u v w
  J z := u*z
  cX := by
    simp only [X_apply]
    exact continuous_snd.prodMk (((ratio_cont u h).comp continuous_fst).mul continuous_snd)
  cY := by
    simp only [Y_apply]
    have hr := ratio_cont u h
    unfold b a
    fun_prop
  X1 z := by rw [X_apply, X_apply, ratio_flip]
  Y1 z := by norm_num [Y_apply, ratio_flip, b, a]
  JX := JX hu hv hw h
  JY z := by rw [← JX hu hv hw h, ← mul_assoc, hu.sq, neg_one_mul, map_neg]
  Xne _ _ hn := fun he => hn (congrArg Prod.fst he)
  Yne := Yne hu hv hw h
  z1 t z := hu.cross_zero (a t) z
  z2 t z := hv.cross_zero (b t) (ratio u v w t*z)
  z3 t z := by
    simp only [X_apply, Y_apply, ratio_sum u h t z]
    exact hw.cross_zero (c t) _

theorem axis_parallel (hv : Axis v) (hw : Axis w) (h : ¬Independent v w) :
    v = w ∨ v = -w := by
  unfold Independent at h
  push Not at h
  obtain ⟨s, t, he, hn⟩ := h
  have hs : s ≠ 0 := by
    intro hs
    have ht := (smul_eq_zero.mp (show t • w = 0 from by rw [← he,hs,zero_smul])).resolve_right hw.ne
    exact hn hs ht
  have hs2 : s^2 = t^2 := by
    apply smul_left_injective ℝ (show (-1 : V) ≠ 0 from neg_ne_zero.mpr one_ne_zero)
    have hp := congrArg (fun z => z*z) he
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hv.sq, hw.sq] at hp
    simpa only [sq] using hp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs2 with hs' | hs'
  · left
    exact smul_right_injective V hs (by change s • v = s • w; rw [he,hs'])
  · right
    exact smul_right_injective V hs (by change s • v = s • (-w); rw [he,hs',neg_smul,smul_neg,neg_neg])

theorem same_cross {v u x y : V} (h : v = u ∨ v = -u) (he : cross u x y = 0) :
    cross v x y = 0 := by
  rcases h with rfl | rfl
  · exact he
  · simp [cross, ← neg_add, show star x * u * y + star y * u * x = 0 from he]

def parallel (hu : Axis u) (hv : v = u ∨ v = -u) (hw : w = u ∨ w = -u) :
    Frame u v w where
  X _ := LinearMap.id.prod LinearMap.id
  Y t := (a t • LinearMap.mulLeft ℝ u).prod (b t • LinearMap.mulLeft ℝ u)
  J z := u*z
  cX := by exact continuous_snd.prodMk continuous_snd
  cY := by
    change Continuous (fun p : ℝ × V => (a p.1 • (u*p.2), b p.1 • (u*p.2)))
    unfold b a
    fun_prop
  X1 _ := rfl
  Y1 z := by
    change (a 1 • (u*z), b 1 • (u*z)) = -(a 0 • (u*z), b 0 • (u*z))
    norm_num [a,b]
  JX z := by
    change (u*z, u*z) = (a 0 • (u*z), b 0 • (u*z))
    norm_num [a,b]
  JY z := by
    change (a 0 • (u*(u*z)), b 0 • (u*(u*z))) = -(z,z)
    simp [a,b,← mul_assoc,hu.sq]
  Xne _ _ hn := fun he => hn (congrArg Prod.fst he)
  Yne t z hz he := by
    have h₁ : a t • (u*z) = 0 := congrArg Prod.fst he
    have h₂ : b t • (u*z) = 0 := congrArg Prod.snd he
    exact ab t ((smul_eq_zero.mp h₁).resolve_right (mul_ne_zero hu.ne hz))
      ((smul_eq_zero.mp h₂).resolve_right (mul_ne_zero hu.ne hz))
  z1 t z := hu.cross_zero (a t) z
  z2 t z := same_cross hv (hu.cross_zero (b t) z)
  z3 t z := by
    apply same_cross hw
    change cross u (z + z) (a t • (u*z) + b t • (u*z)) = 0
    have he : a t • (u*z) + b t • (u*z) = ((a t + b t)/2) • (u*(z + z)) := by
      rw [mul_add]
      module
    rw [he, hu.cross_zero]

end Rotation

def Frame.swap (P : Frame v u w) : Frame u v w where
  X t := (LinearEquiv.prodComm ℝ V V).toLinearMap.comp (P.X t)
  Y t := (LinearEquiv.prodComm ℝ V V).toLinearMap.comp (P.Y t)
  J := P.J
  cX := P.cX.snd.prodMk P.cX.fst
  cY := P.cY.snd.prodMk P.cY.fst
  X1 z := by simp only [LinearMap.comp_apply, P.X1]
  Y1 z := by simp only [LinearMap.comp_apply, P.Y1, map_neg]
  JX z := by simp only [LinearMap.comp_apply, P.JX]
  JY z := by simp only [LinearMap.comp_apply, P.JY, map_neg]
  Xne t z hz := fun he => P.Xne t z hz (congrArg Prod.swap he)
  Yne t z hz := fun he => P.Yne t z hz (congrArg Prod.swap he)
  z1 := P.z2
  z2 := P.z1
  z3 t z := by
    change cross w ((P.X t z).2 + (P.X t z).1) ((P.Y t z).2 + (P.Y t z).1) = 0
    rw [add_comm, add_comm (P.Y t z).2, P.z3]

open Rotation in
theorem frame_exists (hu : Axis u) (hv : Axis v) (hw : Axis w) :
    Nonempty (Frame u v w) := by
  by_cases h : Independent v w
  · exact ⟨generic hu hv hw h⟩
  by_cases h' : Independent u w
  · exact ⟨(generic hv hu hw h').swap⟩
  apply Nonempty.intro
  apply parallel hu
  · rcases axis_parallel hv hw h with e | e <;>
      rcases axis_parallel hu hw h' with e' | e' <;> simp [e,e']
  · rcases axis_parallel hu hw h' with e' | e' <;> simp [e']

theorem three_blocks_collision (hu : Axis u) (hv : Axis v) (hw : Axis w)
    (h : Space →ₗ[ℝ] ℝ) (E F : Extra)
    (he : ∀ x y, E x y = E y x) (hf : ∀ x y, F x y = F y x) :
    ∃ x y : Space, x ≠ 0 ∧ y ≠ 0 ∧ h x = 0 ∧ h y = 0 ∧
      cross u x.1 y.1 = 0 ∧ cross v x.2 y.2 = 0 ∧ cross w (x.1 + x.2) (y.1 + y.2) = 0 ∧
      E x y = 0 ∧ F x y = 0 := by
  obtain ⟨P⟩ := frame_exists hu hv hw
  exact P.collision h E F he hf

theorem block_eq {x y : V} (hz : cross u x y = 0) :
    block u (x + y) = block u (x - y) := by
  have he : star x * u * y = -(star y * u * x) := eq_neg_of_add_eq_zero_left hz
  simp only [block, star_add, star_sub, sub_mul, mul_sub, add_mul, mul_add, he]
  abel

theorem extra_eq {x y : Space} {E : Extra} (he : ∀ z z', E z z' = E z' z) (hz : E x y = 0) :
    E (x + y) (x + y) = E (x - y) (x - y) := by
  simp [he y x, hz]

/-- Three quaternionic Hopf measurements and two arbitrary real quadratic forms
always give two signals in a prescribed real hyperplane, distinct up to sign,
with identical data. Each Hopf output has three real coordinates. -/
theorem three_blocks_fail (hu : Axis u) (hv : Axis v) (hw : Axis w)
    (h : Space →ₗ[ℝ] ℝ) (E F : Extra)
    (he : ∀ x y, E x y = E y x) (hf : ∀ x y, F x y = F y x) :
    ∃ x y : Space, h x = 0 ∧ h y = 0 ∧ y ≠ x ∧ y ≠ -x ∧
      block u x.1 = block u y.1 ∧ block v x.2 = block v y.2 ∧
      block w (x.1 + x.2) = block w (y.1 + y.2) ∧ E x x = E y y ∧ F x x = F y y := by
  obtain ⟨x,y,hx,hy,h1,h2,h3,h4,h5,h6,h7⟩ := three_blocks_collision hu hv hw h E F he hf
  refine ⟨x+y, x-y, by simp [h1,h2], by simp [h1,h2], ?_, ?_,
    block_eq h3, block_eq h4, ?_, extra_eq he h6, extra_eq hf h7⟩
  · intro h'
    apply hy
    have hh : (2 : ℝ) • y = 0 := by
      rw [two_smul, show y+y = (x+y)-(x-y) from by abel, h', sub_self]
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  · intro h'
    apply hx
    have hh : (2 : ℝ) • x = 0 := by
      rw [two_smul, show x + x = (x-y)+(x+y) from by abel, h', neg_add_cancel]
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  · change block w ((x.1+y.1)+(x.2+y.2)) = block w ((x.1-y.1)+(x.2-y.2))
    rw [show (x.1+y.1)+(x.2+y.2) = (x.1+x.2)+(y.1+y.2) from by abel,
      show (x.1-y.1)+(x.2-y.2) = (x.1+x.2)-(y.1+y.2) from by abel, block_eq h5]

#print axioms three_blocks_collision
#print axioms three_blocks_fail

end FR11.Hopf
