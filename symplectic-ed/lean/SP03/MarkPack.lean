module
public import SP03.CutTen

/-! Carry-free integer encoding of sparse linear combinations in characteristic 1009. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut.Verify


abbrev p := 1009
abbrev base := 1099511627776
variable {K : Type} [CommRing K] [CharP K p]
variable {v : ℕ → K} {n c : ℕ} {z : K}

/-- Each base digit is at most c when c is smaller than the radix. -/
inductive Rep {L : Type} [CommRing L] (v : ℕ → L) : ℕ → ℕ → L → Prop
  | zero (a : ℕ) : Rep v 0 a 0
  | unit (i a : ℕ) : Rep v (a * base ^ i) a (a * v i)
  | add {n m a b x y} : Rep v n a x → Rep v m b y → Rep v (n+m) (a+b) (x+y)
  | times (a : ℕ) {n b x} : Rep v n b x → Rep v (a*n) (a*b) (a*x)

omit [CharP K p] in
theorem Rep.trivial (h : Rep v n c z) : n=0 → z=0 := by
  induction h with
  | zero => simp
  | unit i a =>
    simp
    rintro rfl
    simp
  | add h g a b =>
    intro e
    obtain ⟨x,y⟩ := Nat.add_eq_zero_iff.mp e
    rw [a x,b y,add_zero]
  | times k _ t =>
    intro e
    rcases Nat.mul_eq_zero.mp e with rfl | e
    · simp
    · rw [t e,mul_zero]

omit [CharP K p] in
theorem Rep.split (h : Rep v n c z) :
    ∃ a b x, a ≤ c ∧ n = a + base*b ∧ z=(a:ℕ)*v 0+x ∧ Rep (fun i => v (i+1)) b c x := by
  induction h with
  | zero => exact ⟨0,0,0,by simp,by simp,by simp,.zero _⟩
  | unit i a =>
    cases i with
    | zero =>
      refine ⟨a,0,0,le_rfl,by simp,by simp,?_⟩
      exact .zero _
    | succ i =>
      exact ⟨0,a * base ^ i,a*v (i+1),Nat.zero_le _,by rw [pow_succ]; ring,
        by simp,.unit i a⟩
  | add _ _ hi hj =>
    obtain ⟨a,b,x,u,l,e,h⟩ := hi
    obtain ⟨d,f,y,w,r,g,j⟩ := hj
    exact ⟨a+d,b+f,x+y,add_le_add u w,by rw [l,r]; ring,
      by rw [e,g,Nat.cast_add]; ring,.add h j⟩
  | times k _ ih =>
    obtain ⟨a,b,x,u,l,e,h⟩ := ih
    exact ⟨k*a,k*b,k*x,Nat.mul_le_mul_left k u,by rw [l]; ring,
      by rw [e,Nat.cast_mul]; ring,.times k h⟩

def clean : ℕ → ℕ → Bool
  | 0, n => n == 0
  | d+1, n => (n % base) % p == 0 && clean d (n/base)

theorem Rep.vanish (h : Rep v n c z) (hc : c < base) {d} (e : clean d n=true) : z=0 := by
  induction d generalizing v n z with
  | zero => exact h.trivial (eq_of_beq e)
  | succ d ih =>
    obtain ⟨a,b,x,u,r,g,t⟩ := h.split
    have l := lt_of_le_of_lt u hc
    rw [clean,r,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
      Nat.add_mul_div_left _ _ (by decide : base > 0),Nat.div_eq_of_lt l,zero_add] at e
    have f : (a:K)=0 := (CharP.cast_eq_zero_iff K p _).mpr
      (Nat.dvd_of_mod_eq_zero (eq_of_beq (Bool.and_eq_true _ _ |>.mp e).1))
    rw [g,f,zero_mul,zero_add]
    exact ih t (Bool.and_eq_true _ _ |>.mp e).2

end SP03.Series.Gauge.Plane.Pole.Cut.Verify
