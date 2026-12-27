module
public import RA18.SphereScript
@[expose] public section

/-! A smaller Boolean obligation using exact root-scale arithmetic. -/
open Matrix Finset RA18.NearTetra

namespace RA18.Sphere.Fixed
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

def addr (i j m : ℕ) (positive : Bool) : ℤ × ℤ × ℤ :=
  (i,j,if positive then (m:ℤ) else -(m:ℤ)-1)

def small (i j m : ℕ) := 32*(i*i+j*j+m*m)
def large (i j m : ℕ) := small (i+1) (j+1) (m+1)
def lowP (i j m : ℕ) := i*j*m
def highP (i j m : ℕ) := lowP (i+1) (j+1) (m+1)

def survives (i j m : ℕ) (positive : Bool) : Bool :=
  let a := small i j m
  let b := large i j m
  let l := lowP i j m
  let h := highP i j m
  if positive then
    decide (27*(b+2*h) ≥ 11*32768 ∧ 25*(a+2*l) ≤ 13*32768 ∧ 9*(b+3*h) ≥ 4*32768)
  else
    decide (27*b ≥ 11*32768+54*l ∧ 25*a ≤ 13*32768+50*h ∧ 9*b ≥ 4*32768+27*l)

def layer (i : ℕ) : List (ℤ × ℤ × ℤ) :=
  (List.range (i+1)).flatMap fun j => (List.range (j+1)).flatMap fun m =>
    ([true,false].filter (survives i j m)).map (addr i j m)

def survivors := ((List.range 14).map (·+10)).flatMap layer

variable {x y z : ℝ} {i j m : ℕ} {positive : Bool}

lemma grid_bounds (p q : ℕ) {a : ℝ} (ha : (p:ℝ) ≤ a) (hb : a ≤ q) :
    ((p:ℝ))^2 ≤ a^2 ∧ a^2 ≤ ((q:ℝ))^2 := by
  have hp : (0:ℝ) ≤ p := by positivity
  exact ⟨pow_le_pow_left₀ hp ha _,pow_le_pow_left₀ (hp.trans ha) hb _⟩

lemma coarse (hx : (i:ℝ) ≤ 32*x ∧ 32*x ≤ i+1)
    (hy : (j:ℝ) ≤ 32*y ∧ 32*y ≤ j+1)
    (hz : (m:ℝ) ≤ 32*|z| ∧ 32*|z| ≤ m+1) :
    (small i j m:ℝ) ≤ 32768*(x^2+y^2+z^2) ∧
    32768*(x^2+y^2+z^2) ≤ large i j m ∧
    (lowP i j m:ℝ) ≤ 32768*x*y*|z| ∧
    32768*x*y*|z| ≤ highP i j m := by
  have h1 := grid_bounds i (i+1) hx.1 (by simpa using hx.2)
  have h2 := grid_bounds j (j+1) hy.1 (by simpa using hy.2)
  have h3 := grid_bounds m (m+1) hz.1 (by simpa using hz.2)
  have hx0 : (0:ℝ) ≤ 32*x := le_trans (by positivity) hx.1
  have hy0 : (0:ℝ) ≤ 32*y := le_trans (by positivity) hy.1
  have hz0 : (0:ℝ) ≤ 32*|z| := by positivity
  have hp := mul_le_mul (mul_le_mul hx.1 hy.1 (by positivity) hx0) hz.1 (by positivity)
    (mul_nonneg hx0 hy0)
  have hq := mul_le_mul (mul_le_mul hx.2 hy.2 hy0 (by positivity)) hz.2 hz0 (by positivity)
  unfold large small highP lowP
  push_cast at *
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [h1.1,h2.1,h3.1,sq_abs z]
  · linarith only [h1.2,h2.2,h3.2,sq_abs z]
  · linarith only [hp]
  · linarith only [hq]

lemma survives_of_domain (h : Domain x y z) (hx : (i:ℝ) ≤ 32*x ∧ 32*x ≤ i+1)
    (hy : (j:ℝ) ≤ 32*y ∧ 32*y ≤ j+1)
    (hz : (m:ℝ) ≤ 32*|z| ∧ 32*|z| ≤ m+1)
    (hs : if positive then 0 ≤ z else z ≤ 0) :
    survives i j m positive = true := by
  obtain ⟨a,b,l,u⟩ := coarse hx hy hz
  have hd := h.lo
  have hh := h.hi
  have hf := h.fail
  unfold D at hd hh
  cases positive
  · simp only [Bool.false_eq_true,ite_false] at hs
    rw [abs_of_nonpos hs] at l u
    dsimp [survives]
    exact decide_eq_true ⟨by exact_mod_cast
      (show 27*(large i j m:ℝ) ≥ 11*32768+54*(lowP i j m:ℝ) by linarith only [hh,b,l]),
      by exact_mod_cast (show 25*(small i j m:ℝ) ≤ 13*32768+50*(highP i j m:ℝ) by linarith only [hd,a,u]),
      by exact_mod_cast (show 9*(large i j m:ℝ) ≥ 4*32768+27*(lowP i j m:ℝ) by linarith only [hf,b,l])⟩
  · simp only [ite_true] at hs
    rw [abs_of_nonneg hs] at l u
    dsimp [survives]
    exact decide_eq_true ⟨by exact_mod_cast
      (show 27*((large i j m:ℝ)+2*(highP i j m:ℝ)) ≥ 11*32768 by linarith only [hh,b,u]),
      by exact_mod_cast (show 25*((small i j m:ℝ)+2*(lowP i j m:ℝ)) ≤ 13*32768 by linarith only [hd,a,l]),
      by exact_mod_cast (show 9*((large i j m:ℝ)+3*(highP i j m:ℝ)) ≥ 4*32768 by linarith only [hf,b,u])⟩

lemma mem_layer {i j m : ℕ} (hi : 10 ≤ i) (hu : i ≤ 23) (hj : j ≤ i) (hm : m ≤ j)
    (hs : survives i j m positive=true) : addr i j m positive ∈ survivors := by
  have h1 : i ∈ (List.range 14).map (·+10) :=
    List.mem_map.mpr ⟨i-10,List.mem_range.mpr (by omega),by omega⟩
  exact List.mem_flatMap.mpr ⟨i,h1,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨m,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨positive,List.mem_filter.mpr ⟨by cases positive <;> simp,hs⟩,rfl⟩⟩⟩⟩

theorem survives_root {I J K : ℤ} (hi : Initial I J K) (hb : InBox I J K x y z)
    (hd : Domain x y z) : (I,J,K) ∈ survivors := by
  unfold Initial at hi
  have hx : (I.toNat:ℝ) ≤ 32*x ∧ 32*x ≤ (I.toNat:ℝ)+1 := by
    have he : (I.toNat:ℝ) = I := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ I by omega)
    rw [he]
    exact ⟨hb.1,hb.2.1⟩
  have hy : (J.toNat:ℝ) ≤ 32*y ∧ 32*y ≤ (J.toNat:ℝ)+1 := by
    have he : (J.toNat:ℝ) = J := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ J by omega)
    rw [he]
    exact ⟨hb.2.2.1,hb.2.2.2.1⟩
  obtain ⟨hl,hu⟩ := hb.2.2.2.2
  by_cases hk : 0 ≤ K
  · have hk' : (K.toNat:ℝ) = K := by exact_mod_cast Int.toNat_of_nonneg hk
    have hz : 0 ≤ z := by linarith only [hl,show (0:ℝ) ≤ K by exact_mod_cast hk]
    have hs := survives_of_domain (m:=K.toNat) (positive:=true) hd hx hy
      (by rw [hk',abs_of_nonneg hz]; exact ⟨hl,hu⟩) hz
    have he : addr I.toNat J.toNat K.toNat true=(I,J,K) := by simp [addr]; omega
    exact he ▸ mem_layer (by omega) (by omega) (by omega) (by omega) hs
  · let m := (-K-1).toNat
    have hk' : (m:ℝ) = -(K:ℝ)-1 := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -K-1 by omega)
    have hz : z ≤ 0 := by linarith only [hu,show (K:ℝ) ≤ -1 by exact_mod_cast (show K ≤ -1 by omega)]
    have hs := survives_of_domain (m:=m) (positive:=false) hd hx hy
      (by rw [hk',abs_of_nonpos hz]; constructor <;> linarith only [hl,hu]) hz
    have he : addr I.toNat J.toNat m false=(I,J,K) := by simp [addr,m]; omega
    exact he ▸ mem_layer (by omega) (by omega) (by omega) (by omega) hs

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem initial_ok : prepared=true := by decide +kernel

def ReducedReplay := ∀ a ∈ survivors, ∃ p, check (gridI a.1 a.2.1 a.2.2) initial p=true

theorem reduced_cover (h : ReducedReplay) : Cover := by
  intro i j k hi x y z hb hd
  obtain ⟨p,hp⟩ := h _ (survives_root hi hb hd)
  have he : checkRoot i j k p=true := by
    rw [checkRoot,initial_ok,Bool.true_and]
    exact hp
  by_cases h3 : Separated x y z none (First x y z)
  · exact Or.inl h3
  right
  intro v hv
  obtain ⟨u,w,hr⟩ := roots hv.nonzero
  exact ((root_sound he u w).sound hb.grid_has hd hr hv).resolve_left h3

theorem of_reduced (h : ReducedReplay) : Statement := of_cover (reduced_cover h)
theorem weak_of_reduced (h : ReducedReplay) : WeakStatement := weak_of_cover (reduced_cover h)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem survivor_count : survivors.length=1145 := by decide +kernel

#print axioms initial_ok
#print axioms survivor_count
#print axioms survives_root
#print axioms of_reduced
end RA18.Sphere.Fixed
