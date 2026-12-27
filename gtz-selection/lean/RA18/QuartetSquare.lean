module
public import RA18.Stable
@[expose] public section
/-! Four deleted leaves and three incompatible splits. The estimates
are scalar sum of squares identities followed by a strictness test. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Cuts
open Contact Complete
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)

def err (y z x : V) :=
  4*((z-x) ⬝ᵥ (z-x)) + 12*(y ⬝ᵥ x)^2 - 3*(y ⬝ᵥ z)^2

lemma err_identity {y : V} (hy : y ⬝ᵥ y = 1) (z x : V) :
    let d := y ⬝ᵥ (z-x)
    let v := (z-x)-d • y
    err y z x = 4*(v ⬝ᵥ v) + (d - 3*(y ⬝ᵥ x))^2 := by
  dsimp only
  simp only [err,smul_dotProduct,dotProduct_smul,smul_eq_mul,hy,sub_dotProduct,dotProduct_sub,dotProduct_comm z y,dotProduct_comm x y]
  ring

lemma err_pos {y : V} (hy : y ⬝ᵥ y = 1) (z x : V) : 0 ≤ err y z x := by
  rw [err_identity hy]
  exact add_nonneg (mul_nonneg (by norm_num) (self_nn _)) (sq_nonneg _)

lemma err_zero {y : V} (hy : y ⬝ᵥ y = 1) {z x : V} (h : err y z x = 0) :
    z-x = (y ⬝ᵥ (z-x)) • y ∧ y ⬝ᵥ (z-x) = 3*(y ⬝ᵥ x) := by
  rw [err_identity hy] at h
  have ht := self_nn (z-x - (y ⬝ᵥ (z-x)) • y)
  have e : (y ⬝ᵥ (z-x) - 3*(y ⬝ᵥ x))^2 = 0 := by
    linarith only [h,ht,sq_nonneg (y ⬝ᵥ (z-x) - 3*(y ⬝ᵥ x))]
  refine ⟨sub_eq_zero.mp (dotProduct_self_eq_zero.mp ?_),sub_eq_zero.mp (sq_eq_zero_iff.mp e)⟩
  linarith only [h,e]

lemma err_pair {a b y v z x : V} (hy : y ⬝ᵥ y = 1) (hv : v ⬝ᵥ v = 1)
    (h1 : 0 < a ⬝ᵥ y) (h2 : 0 < a ⬝ᵥ v)
    (h3 : 0 < b ⬝ᵥ y) (h4 : b ⬝ᵥ v < 0)
    (he : err y z x = 0) (hf : err v z x = 0) : z = x := by
  have hz := ((err_zero hy he).1.symm.trans (err_zero hv hf).1)
  have ha := congrArg (fun p => a ⬝ᵥ p) hz
  have hb := congrArg (fun p => b ⬝ᵥ p) hz
  simp only [dotProduct_smul,smul_eq_mul] at ha hb
  have hn : a ⬝ᵥ y * (b ⬝ᵥ v) - a ⬝ᵥ v * (b ⬝ᵥ y) ≠ 0 :=
    (sub_neg.mpr ((mul_neg_of_pos_of_neg h1 h4).trans (mul_pos h2 h3))).ne
  have hz0 : y ⬝ᵥ (z-x) = 0 := by
    apply (mul_eq_zero.mp (show y ⬝ᵥ (z-x) *
      (a ⬝ᵥ y * (b ⬝ᵥ v) - a ⬝ᵥ v * (b ⬝ᵥ y)) = 0 from ?_)).resolve_right hn
    linarith only [congrArg (fun s => s * (b ⬝ᵥ v)) ha,
      congrArg (fun s => s * (a ⬝ᵥ v)) hb]
  exact sub_eq_zero.mp (by rw [(err_zero hy he).1,hz0,zero_smul])

lemma four_bound {y v t z x a b : V} {s l m n o p q : ℝ}
    (hy : y ⬝ᵥ y = 1) (hv : v ⬝ᵥ v = 1) (ht : t ⬝ᵥ t = 1)
    (h1 : 0 < a ⬝ᵥ y) (h2 : 0 < a ⬝ᵥ v)
    (h3 : 0 < b ⬝ᵥ y) (h4 : b ⬝ᵥ v < 0)
    (hs : z ⬝ᵥ x = s)
    (hz : z ⬝ᵥ z = s + l*m + n*o + p*q)
    (e : y ⬝ᵥ z = l+m) (f : v ⬝ᵥ z = n+o) (g : t ⬝ᵥ z = p+q)
    (h : x ⬝ᵥ x + (y ⬝ᵥ x)^2 + (v ⬝ᵥ x)^2 + (t ⬝ᵥ x)^2 ≤ s) :
    l = 0 ∧ m = 0 ∧ n = 0 ∧ o = 0 ∧ p = 0 ∧ q = 0 := by
  have h0 : err y z x + err v z x + err t z x +
      3*((l-m)^2+(n-o)^2+(p-q)^2) ≤ 0 := by
    simp only [err,sub_dotProduct,dotProduct_sub,dotProduct_comm x z,hs,hz,e,f,g]
    linarith only [h]
  have e1 := err_pos hy z x
  have e2 := err_pos hv z x
  have e3 := err_pos ht z x
  have e4 := sq_nonneg (l-m)
  have e5 := sq_nonneg (n-o)
  have e6 := sq_nonneg (p-q)
  have he : err y z x = 0 := by linarith only [h0,e1,e2,e3,e4,e5,e6]
  have hf : err v z x = 0 := by linarith only [h0,e1,e2,e3,e4,e5,e6]
  have hg : err t z x = 0 := by linarith only [h0,e1,e2,e3,e4,e5,e6]
  have h7 := sq_eq_zero_iff.mp (show (l-m)^2 = 0 by linarith only [h0,e1,e2,e3,e4,e5,e6])
  have h8 := sq_eq_zero_iff.mp (show (n-o)^2 = 0 by linarith only [h0,e1,e2,e3,e4,e5,e6])
  have h9 := sq_eq_zero_iff.mp (show (p-q)^2 = 0 by linarith only [h0,e1,e2,e3,e4,e5,e6])
  obtain rfl := err_pair hy hv h1 h2 h3 h4 he hf
  have a1 := (err_zero hy he).2
  have a2 := (err_zero hv hf).2
  have a3 := (err_zero ht hg).2
  simp only [sub_self,dotProduct_zero] at a1 a2 a3
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [a1,a2,a3,e,f,g,h7,h8,h9]

lemma four_zero {a b c d u v s t i j p q : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (ht : 0 < t)
    (hi : i < 0) (hj : j < 0) (hq : 0 < q)
    (h1 : a*u + b*v = 0) (h2 : a*s + c*t = 0)
    (h3 : b*i + c*j = 0) (h4 : a*p + d*q = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha : a = 0 := by
    rcases lt_trichotomy a 0 with h|h|h
    · have hb : 0 < b := pos_of_mul_pos_left (by linarith [mul_neg_of_neg_of_pos h hu] : 0 < b*v) hv.le
      have hc : 0 < c := pos_of_mul_pos_left (by linarith [mul_neg_of_neg_of_pos h hs] : 0 < c*t) ht.le
      linarith only [h3,mul_neg_of_pos_of_neg hb hi,mul_neg_of_pos_of_neg hc hj]
    · exact h
    have hb : b < 0 := neg_of_mul_neg_left (by linarith [mul_pos h hu] : b*v < 0) hv.le
    have hc : c < 0 := neg_of_mul_neg_left (by linarith [mul_pos h hs] : c*t < 0) ht.le
    linarith only [h3,mul_pos_of_neg_of_neg hb hi,mul_pos_of_neg_of_neg hc hj]
  subst a
  simp only [zero_mul,zero_add,mul_eq_zero,hv.ne',ht.ne',hq.ne',or_false] at h1 h2 h4
  exact ⟨rfl,h1,h2,h4⟩

end RA18.Cuts
