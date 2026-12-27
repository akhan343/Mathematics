module
public import RA18.SphereMass
public import RA18.SphereScreen
@[expose] public section

/-! Converses and the equality characterization under the same finite replay obligation. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

def Safe (a b c : Vec) :=
  (a ⬝ᵥ b)^2 < 4/9 → (a ⬝ᵥ c)^2 < 4/9 → (b ⬝ᵥ c)^2 < 4/9 →
    4/9 ≤ F (a ⬝ᵥ b) (a ⬝ᵥ c) (b ⬝ᵥ c)

variable {a b c u v w p q s : Vec} {x y z : ℝ} {i j k m : Idx}

lemma Safe.neg (h : Safe a b c) : Safe (-a) b c := by
  simpa only [Safe,neg_dotProduct,neg_sq,F,mul_neg,neg_mul,neg_neg] using h

lemma Safe.rot (h : Safe a b c) : Safe b c a := by
  intro h1 h2 h3
  rw [dotProduct_comm b a] at h2 ⊢
  rw [dotProduct_comm c a] at h3 ⊢
  specialize h h2 h3 h1
  unfold F at *
  linarith only [h]

lemma Safe.lines (h : Safe a b c) (hu : Line u a) (hv : Line v b) (hw : Line w c) :
    Safe u v w := by
  have hu' : Safe u b c := by rcases hu with rfl|rfl; exact h; exact h.neg
  have hv' : Safe v c u := by rcases hv with rfl|rfl; exact hu'.rot; exact hu'.rot.neg
  have hw' : Safe w u v := by rcases hw with rfl|rfl; exact hv'.rot; exact hv'.rot.neg
  exact hw'.rot

lemma StrictQ.rot (h : StrictQ x y z) : StrictQ z x y := by
  intro p q r hn
  have he := h r p q (fun e f g => hn f g e)
  unfold QF at *
  linarith only [he]

lemma StrictQ.small (h : StrictQ x y z) : x^2 < 4/9 := by
  have he := pow_lt_pow_left₀ h.conditions.1 (abs_nonneg _) (show 2 ≠ 0 by decide)
  rw [sq_abs] at he
  linarith only [he]

lemma Safe.no_strict (h : Safe a b c) (ha : unitVec a) (hb : unitVec b) (hc : unitVec c) :
    ¬Strict (tri a b c) := by
  intro hs
  have hq := (strict_iff ha hb hc).mp hs
  exact hq.conditions.2.not_ge (h hq.small hq.rot.rot.small hq.rot.small)

lemma Regular.safe_vertices (h : Regular a b c) (hu : VertexLine a b c u)
    (hv : VertexLine a b c v) (hw : VertexLine a b c w) : Safe u v w := by
  obtain ⟨p,hp,ep⟩ := hu
  obtain ⟨q,hq,eq⟩ := hv
  obtain ⟨s,hs,es⟩ := hw
  refine Safe.lines ?_ ep eq es
  intro h1 h2 h3
  have aux (x : ℝ) (hl : x=1 ∨ x= -1/3) (hg : x^2 < 4/9) : x= -1/3 :=
    hl.resolve_left fun he => by rw [he] at hg; norm_num at hg
  rw [aux _ (h.vertex_pair hp hq) h1,aux _ (h.vertex_pair hp hs) h2,
    aux _ (h.vertex_pair hq hs) h3]
  norm_num [F]

lemma pair_limit (hx : x^2 ≤ 1/9) (hy : y^2=1/3) (hz : z^2=1/3) : 4/9 ≤ F x y z := by
  have h1 : |x| ≤ 1/3 := by nlinarith only [hx,sq_abs x]
  have h2 : 3*x*y*z ≤ |x| := by
    have he : (3*x*y*z)^2=|x|^2 := by
      rw [mul_pow,mul_pow,mul_pow,hy,hz,sq_abs]
      ring
    nlinarith only [he,abs_nonneg x]
  unfold F
  linarith only [hy,hz,h2,sq_abs x,mul_nonneg (sub_nonneg.mpr h1)
    (show 0 ≤ 2/3-|x| by linarith only [h1])]

lemma Regular.mixed (h : Regular a b c) (hu : VertexLine a b c u)
    (hv : unitVec v) (ha : AxisLine a b c v i) : (u ⬝ᵥ v)^2=1/3 := by
  rw [dotProduct_comm,h.axis_dot hv ha,h.vertex_proj hu i]
  norm_num

lemma Regular.safe_one (h : Regular a b c) (hu : VertexLine a b c u)
    (hv : VertexLine a b c v) (hw : unitVec w) (ha : AxisLine a b c w i) : Safe u v w := by
  intro he _ _
  have hx := h.line_pair hu hv
  exact pair_limit (by rcases hx with hx|hx <;> linarith only [hx,he])
    (h.mixed hu hw ha) (h.mixed hv hw ha)

lemma Regular.safe_two (h : Regular a b c) (hu : unitVec u) (hv : unitVec v)
    (ha : AxisLine a b c u i) (hb : AxisLine a b c v j) (hw : VertexLine a b c w) : Safe u v w := by
  intro he _ _
  have hx := h.axis_pair hu hv ha hb
  rw [dotProduct_comm u w,dotProduct_comm v w]
  apply pair_limit _ (h.mixed hw hu ha) (h.mixed hw hv hb)
  split at hx <;> linarith only [he,hx]

lemma Regular.safe_axes (h : Regular a b c) (hu : unitVec u) (hv : unitVec v) (hw : unitVec w)
    (ha : AxisLine a b c u i) (hb : AxisLine a b c v j) (hc : AxisLine a b c w k)
    (hi : i ≠ m) (hj : j ≠ m) (hk : k ≠ m) : Safe u v w := by
  intro h1 h2 h3
  have aux {i j : Idx} {x : ℝ} (h0 : x^2 = if i=j then 1 else 0) (hh : x^2 < 4/9) : i ≠ j := by
    intro e
    rw [ite_eq_left e] at h0
    linarith only [hh,h0]
  have h12 := aux (h.axis_pair hu hv ha hb) h1
  have h13 := aux (h.axis_pair hu hw ha hc) h2
  have h23 := aux (h.axis_pair hv hw hb hc) h3
  have aux3 : ∀ i j k m : Fin 3, i ≠ j → i ≠ k → j ≠ k → i ≠ m → j ≠ m → k ≠ m → False := by
    intro α β γ δ
    fin_cases α <;> fin_cases β <;> fin_cases γ <;> fin_cases δ <;> decide
  exact False.elim (aux3 i j k m h12 h13 h23 hi hj hk)

lemma Regular.allowed_safe (h : Regular a b c) (hu : unitVec u) (hv : unitVec v) (hw : unitVec w)
    (ha : Allowed a b c m u) (hb : Allowed a b c m v) (hc : Allowed a b c m w) : Safe u v w := by
  rcases ha with a1|⟨i,hi,a2⟩ <;> rcases hb with b1|⟨j,hj,b2⟩ <;> rcases hc with c1|⟨k,hk,c2⟩
  · exact h.safe_vertices a1 b1 c1
  · exact h.safe_one a1 b1 hw c2
  · exact (h.safe_one c1 a1 hv b2).rot
  · exact (h.safe_two hv hw b2 c2 a1).rot.rot
  · exact (h.safe_one b1 c1 hu a2).rot.rot
  · exact (h.safe_two hw hu c2 a2 b1).rot
  · exact h.safe_two hu hv a2 b2 c1
  · exact h.safe_axes hu hv hw a2 b2 c2 hi hj hk

variable {ι : Type} [Fintype ι] {A : Frame ι 3} {d : ι → ℝ}

theorem configuration_no_strict (hu : UnitFamily A) (h : Configuration A d) : ¬StrictWinner A := by
  obtain ⟨a,b,c,hr,_,_,m,ha⟩ := h
  rintro ⟨e,he⟩
  have hs := hr.allowed_safe (hu (e 0)) (hu (e 1)) (hu (e 2)) (ha _) (ha _) (ha _)
  rw [show rows A e = tri (A (e 0)) (A (e 1)) (A (e 2)) by ext i j; fin_cases i <;> rfl] at he
  exact hs.no_strict (hu _) (hu _) (hu _) he

theorem equality_of_replay (h : Fixed.ReducedReplay) (A : Frame ι 3) (d : ι → ℝ)
    (hu : ∀ i, A i ⬝ᵥ A i=1) (hn : ∀ i, 0 ≤ d i) (hi : Volume.isotropic A d) :
    ¬StrictWinner A ↔ Configuration A d :=
  ⟨configuration_of_no_strict (Fixed.weak_of_reduced h) hu ⟨hn,total hu hi,hi⟩,
    configuration_no_strict hu⟩

#print axioms configuration_no_strict
#print axioms equality_of_replay
end RA18.Sphere
