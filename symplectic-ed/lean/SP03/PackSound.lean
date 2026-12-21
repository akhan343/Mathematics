module
public import SP03.PackNorm

/-! A code represents a scaled polynomial jet. The invariant includes an integral congruence, a coefficient bound, and agreement of the packed integer. -/
@[expose] public section
namespace SP03.Merge.Pack
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000


set_option exponentiation.threshold 17000
open Polynomial
noncomputable section
abbrev RingM := ZMod modulus
def red : ℤ[X] →+* RingM := eval₂RingHom (Int.castRingHom RingM) (base : RingM)
@[simp] theorem red_C (n : ℤ) : red (C n) = n := by simp [red]
@[simp] theorem red_X : red X = base := by simp [red]

theorem cut_mod (x : ℕ) : cut x = x % modulus := Nat.and_two_pow_sub_one_eq_mod _ _
@[simp] theorem cast_cut (x : ℕ) : (cut x : RingM) = (x:RingM) := by
  rw [cut_mod,ZMod.natCast_mod]

@[simp] theorem cast_opp (x : ℕ) : (opposite x : RingM) = -(x:RingM) := by
  have t : cut x < modulus := by rw [cut_mod]; exact Nat.mod_lt _ (by decide)
  rw [opposite,Nat.cast_sub t.le,cast_cut,ZMod.natCast_self,zero_sub]

def Rep (f : Form) (z : Code) : Prop :=
  0 < z.d ∧ ∃ p : ℤ[X], mass p ≤ (z.d:ℚ)*z.b ∧ red p = z.v ∧
    X^26 ∣ C (z.d:ℤ)*f.a - p*f.b

variable {f g : Form} {x y : Code}

theorem rep_const (n : ℕ) : Rep (Form.const n) (scalar n) := by
  refine ⟨by simp [scalar],C (n:ℤ),?_,?_,?_⟩
  · rw [mass_C]; simp [scalar]
  · rw [red_C]; simp [scalar]
  · simp [scalar,Form.const]

theorem rep_num (n : ℕ) : Rep (OfNat.ofNat n) (OfNat.ofNat n) :=
  rep_const n

theorem Rep.trim (u : Rep f x) : Rep f.trim x := u

theorem Rep.minus (u : Rep f x) : Rep f.minus (minus x) := by
  obtain ⟨l,p,b,r,d⟩ := u
  refine ⟨l,-p,?_,?_,?_⟩
  · rw [mass_neg]; exact b
  · rw [map_neg,r,Pack.minus,cast_opp]
  · change X^26 ∣ C (x.d:ℤ)*(-f.a) - -p*f.b
    convert d.neg_right using 1
    ring

theorem Rep.mul (u : Rep f x) (v : Rep g y) : Rep (f*g) (x*y) := by
  obtain ⟨l,p,b,r,d⟩ := u
  obtain ⟨j,q,c,s,e⟩ := v
  refine ⟨Nat.mul_pos l j,p*q,?_,?_,?_⟩
  · refine (mass_mul p q).trans ?_
    change _ ≤ ((x.d*y.d:ℕ):ℚ) * ((x.b*y.b:ℕ):ℚ)
    push_cast
    exact (mul_le_mul b c (mass_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  · change red (p*q) = (cut (x.v*y.v):RingM)
    rw [map_mul,r,s,cast_cut,Nat.cast_mul]
  · change X^26 ∣ C ((x.d*y.d:ℕ):ℤ)*(f.a*g.a) - (p*q)*(f.b*g.b)
    rw [Nat.cast_mul,map_mul]
    convert dvd_add (dvd_mul_of_dvd_left d (C (y.d:ℤ)*g.a))
      (dvd_mul_of_dvd_left e (p*f.b)) using 1
    ring

theorem Rep.add (u : Rep f x) (v : Rep g y) : Rep (f+g) (x+y) := by
  obtain ⟨l,p,b,r,d⟩ := u
  obtain ⟨j,q,c,s,e⟩ := v
  let k := Nat.gcd x.d y.d
  let a := y.d / k
  let w := x.d / k
  have ha : a*k=y.d := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hw : w*k=x.d := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have pos : 0<a := Nat.pos_of_ne_zero (fun t => by rw [t,zero_mul] at ha; omega)
  have eq : a*x.d=w*y.d := calc
    _ = a*(w*k) := by rw [hw]
    _ = w*(a*k) := by ring
    _ = _ := by rw [ha]
  refine ⟨Nat.mul_pos l pos,C (a:ℤ)*p+C (w:ℤ)*q,?_,?_,?_⟩
  · refine (mass_add _ _).trans ?_
    rw [mass_scale,mass_scale]
    change _ ≤ ((x.d*a:ℕ):ℚ)*((x.b+y.b:ℕ):ℚ)
    have h : (a:ℚ)*x.d=(w:ℚ)*y.d := by exact_mod_cast eq
    push_cast
    refine (add_le_add (mul_le_mul_of_nonneg_left b (by positivity : (0:ℚ)≤a))
      (mul_le_mul_of_nonneg_left c (by positivity : (0:ℚ)≤w))).trans (le_of_eq ?_)
    rw [← mul_assoc (w:ℚ),← h]
    ring
  · change _ = (cut (a*x.v+w*y.v):RingM)
    rw [map_add,map_mul,map_mul,red_C,red_C,r,s,cast_cut]
    push_cast
    rfl
  · change X^26 ∣ C ((x.d*a:ℕ):ℤ)*(f.a*g.b+f.b*g.a) -
        (C (a:ℤ)*p+C (w:ℤ)*q)*(f.b*g.b)
    have h : C (a:ℤ)*C (x.d:ℤ)=C (w:ℤ)*C (y.d:ℤ) := by
      rw [← map_mul,← map_mul,← Nat.cast_mul,← Nat.cast_mul,eq]
    rw [Nat.cast_mul,map_mul]
    convert dvd_add (dvd_mul_of_dvd_left d (C (a:ℤ)*g.b))
      (dvd_mul_of_dvd_left e (C (w:ℤ)*f.b)) using 1
    linear_combination f.b*g.a*h

end
end SP03.Merge.Pack
