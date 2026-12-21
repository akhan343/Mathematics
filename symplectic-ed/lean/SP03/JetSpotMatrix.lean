module
public import SP03.JetSpotPlace

/-! Transport of the Lyapunov solve and matrix operations through a partial place. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

open PrimeFiber Jet
variable {α β γ : Type} {s : Place}
def Match (s : Place) (A : Matrix α β ℂ) (B : Matrix α β K) :=
  ∀ i j, At s (A i j) (B i j)

variable {A : Matrix α β ℂ} {a : Matrix α β K}
namespace Match

theorem lift (s : Place) (a : Matrix α β K) : Match s (of fun i j => ((a i j).val:ℂ)) a :=
  fun _ _ => At.coeff _ _

theorem mul [Fintype β] {B : Matrix β γ ℂ} {b : Matrix β γ K}
    (h : Match s A a) (g : Match s B b) : Match s (A*B) (a*b) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact At.sum fun k => (h _ _).mul (g _ _)


theorem tr (h : Match s A a) : Match s Aᵀ aᵀ := fun i j => h j i

theorem zero : Match s (0 : Matrix α β ℂ) 0 := fun _ _ => At.zero s
theorem one [DecidableEq α] : Match s (1 : Matrix α α ℂ) 1 := by
  intro i j
  simp only [Matrix.one_apply]
  split
  · exact At.one s
  exact At.zero s

theorem neg (h : Match s A a) : Match s (-A) (-a) := fun i j => (h i j).neg
theorem add {C : Matrix α β ℂ} {c : Matrix α β K} (h : Match s A a)
    (k : Match s C c) : Match s (A+C) (a+c) := fun i j => (h i j).add (k i j)
theorem sub {C : Matrix α β ℂ} {c : Matrix α β K} (h : Match s A a)
    (k : Match s C c) : Match s (A-C) (a-c) := fun i j => (h i j).sub (k i j)
theorem scale {x : ℂ} {y : K} (h : Match s A a) (k : At s x y) : Match s (x • A) (y • a) :=
  fun i j => k.mul (h i j)

theorem diag [DecidableEq α] {x : α → ℂ} {y : α → K} (h : ∀ i, At s (x i) (y i)) :
    Match s (diagonal x) (diagonal y) := by
  intro i j
  simp only [diagonal_apply]
  split
  · exact h _
  exact At.zero s

variable [Fintype β] [DecidableEq β] {B : Matrix β β ℂ} {b : Matrix β β K}

theorem det (h : Match s B b) : At s B.det b.det := by
  unfold Match At at h
  choose M v u using h
  let L : Matrix β β (O p) := of M
  have x : s.j.mapMatrix L=B := Matrix.ext v
  have y : (red p).mapMatrix L=s.g.mapMatrix b := Matrix.ext u
  exact ⟨L.det, by rw [RingHom.map_det,x],by rw [RingHom.map_det,y,← RingHom.map_det]⟩

theorem adj (h : Match s B b) : Match s B.adjugate b.adjugate := by
  unfold Match At at h
  choose M v u using h
  let L : Matrix β β (O p) := of M
  have x : s.j.mapMatrix L=B := Matrix.ext v
  have y : (red p).mapMatrix L=s.g.mapMatrix b := Matrix.ext u
  intro i j
  refine ⟨L.adjugate i j,?_,?_⟩
  · change s.j.mapMatrix L.adjugate i j=_
    rw [RingHom.map_adjugate,x]
  · change (red p).mapMatrix L.adjugate i j=s.g.mapMatrix b.adjugate i j
    rw [RingHom.map_adjugate,RingHom.map_adjugate,y]


theorem inv (h : Match s B b) (d : b.det ≠ 0) : Match s B⁻¹ b⁻¹ := by
  rw [Matrix.inv_def,Matrix.inv_def,Ring.inverse_eq_inv,Ring.inverse_eq_inv]
  exact h.adj.scale (h.det.inv d)

end Match

theorem At.two (s : Place) : At s 2 2 := by
  simpa only [one_add_one_eq_two] using (At.one s).add (At.one s)

theorem At.half {x : ℂ} {y : K} (h : At s x y) : At s (x/2) (y/2) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul ((At.two s).inv (by decide +kernel))

namespace Match
variable {M₀ B₀ : Jet.Block ℂ} {M B : Jet.Block K}
theorem half (h : Match s M₀ M) : Match s (halfNeg M₀) (halfNeg M) :=
  h.neg.scale ((At.two s).inv (by decide +kernel))

theorem k : Match s JetFrame.k JetFrame.k := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact At.zero s
  · exact (At.one s).neg
  · exact At.one s
  exact At.zero s

theorem trace (h : Match s M₀ M) : At s M₀.trace M.trace := by
  rw [trace_fin_two,trace_fin_two]
  exact (h 0 0).add (h 1 1)

theorem num (h : Match s M₀ M) (k : Match s B₀ B) :
    Match s (lyapNum M₀ B₀) (lyapNum M B) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lyapNum] <;>
    repeat first | exact h _ _ | exact k _ _ | apply At.mul |
      apply At.add | apply At.sub

theorem left (hm : Match s M₀ M) (hb : Match s B₀ B)
    (hd : M.det ≠ 0) (ht : M.trace ≠ 0) :
    Match s (lyapLeft M₀ B₀) (lyapLeft M B) := by
  intro i j
  exact ((hm.det.mul hm.trace).inv (mul_ne_zero hd ht)).mul (hm.num hb i j)

theorem right (hm : Match s M₀ M) (hb : Match s B₀ B)
    (hd : M.det ≠ 0) (ht : M.trace ≠ 0) :
    Match s (lyapRight M₀ B₀) (lyapRight M B) :=
  hm.tr.left hb.tr (by simpa using hd) (by simpa using ht)


end Match

end SP03.Series.JetSpot
end
