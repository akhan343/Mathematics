module
public import RA18.QuartetSquare
@[expose] public section
/-! Three incompatible orientations of a quartet imply strict selection. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Cuts
open Contact Complete
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)

structure Pattern (a b c d y : V) : Prop where
  unit : y ⬝ᵥ y = 1
  pa : 0 < a ⬝ᵥ y
  pb : 0 < b ⬝ᵥ y
  nc : c ⬝ᵥ y < 0
  nd : d ⬝ᵥ y < 0
  ac : a ⬝ᵥ c = (a ⬝ᵥ y)*(c ⬝ᵥ y)
  ad : a ⬝ᵥ d = (a ⬝ᵥ y)*(d ⬝ᵥ y)
  bc : b ⬝ᵥ c = (b ⬝ᵥ y)*(c ⬝ᵥ y)
  bd : b ⬝ᵥ d = (b ⬝ᵥ y)*(d ⬝ᵥ y)

variable {a b c d y v t : Fin r → ℝ}
def pair (a b x y : V) := (a ⬝ᵥ x)*(a ⬝ᵥ y)+(b ⬝ᵥ x)*(b ⬝ᵥ y)
def mix (a b c d x : V) :=
  (a ⬝ᵥ x) • a + (b ⬝ᵥ x) • b + (c ⬝ᵥ x) • c + (d ⬝ᵥ x) • d

set_option maxHeartbeats 800000 in
lemma joined (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hc : c ⬝ᵥ c = 1) (hd : d ⬝ᵥ d = 1)
    (A : Pattern a b c d y) (B : Pattern a c b d v) (C : Pattern a d b c t) (x : V) :
    mix a b c d x ⬝ᵥ mix a b c d x =
    ((a ⬝ᵥ x)^2+(b ⬝ᵥ x)^2+(c ⬝ᵥ x)^2+(d ⬝ᵥ x)^2) +
      pair a b x y * pair c d x y + pair a c x v * pair b d x v +
      pair a d x t * pair b c x t := by
  simp only [pair,mix,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,ha,hb,hc,hd,dotProduct_comm b a,dotProduct_comm c a,dotProduct_comm d a,
    dotProduct_comm c b,dotProduct_comm d b,dotProduct_comm d c]
  linarith only [congrArg (fun h => h*(a ⬝ᵥ x)*(b ⬝ᵥ x)) B.ac,
    congrArg (fun h => h*(a ⬝ᵥ x)*(b ⬝ᵥ x)) C.ac,
    congrArg (fun h => h*(a ⬝ᵥ x)*(c ⬝ᵥ x)) A.ac,
    congrArg (fun h => h*(a ⬝ᵥ x)*(c ⬝ᵥ x)) C.ad,
    congrArg (fun h => h*(a ⬝ᵥ x)*(d ⬝ᵥ x)) A.ad,
    congrArg (fun h => h*(a ⬝ᵥ x)*(d ⬝ᵥ x)) B.ad,
    congrArg (fun h => h*(b ⬝ᵥ x)*(c ⬝ᵥ x)) A.bc,
    congrArg (fun h => h*(b ⬝ᵥ x)*(c ⬝ᵥ x)) (show b ⬝ᵥ c = (c ⬝ᵥ v)*(b ⬝ᵥ v) by rw [dotProduct_comm b c,B.bc]),
    congrArg (fun h => h*(b ⬝ᵥ x)*(d ⬝ᵥ x)) A.bd,
    congrArg (fun h => h*(b ⬝ᵥ x)*(d ⬝ᵥ x)) (show b ⬝ᵥ d = (d ⬝ᵥ t)*(b ⬝ᵥ t) by rw [dotProduct_comm b d,C.bc]),
    congrArg (fun h => h*(c ⬝ᵥ x)*(d ⬝ᵥ x)) B.bd,
    congrArg (fun h => h*(c ⬝ᵥ x)*(d ⬝ᵥ x)) (show c ⬝ᵥ d = (d ⬝ᵥ t)*(c ⬝ᵥ t) by rw [dotProduct_comm c d,C.bd])]

theorem quartet (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hc : c ⬝ᵥ c = 1) (hd : d ⬝ᵥ d = 1)
    (A : Pattern a b c d y) (B : Pattern a c b d v) (C : Pattern a d b c t)
    (x : V) (hx : x ≠ 0) :
    (a ⬝ᵥ x)^2+(b ⬝ᵥ x)^2+(c ⬝ᵥ x)^2+(d ⬝ᵥ x)^2 <
      x ⬝ᵥ x + (y ⬝ᵥ x)^2 + (v ⬝ᵥ x)^2 + (t ⬝ᵥ x)^2 := by
  by_contra! hf
  have hz := joined ha hb hc hd A B C x
  have h0 : mix a b c d x ⬝ᵥ x =
      (a ⬝ᵥ x)^2+(b ⬝ᵥ x)^2+(c ⬝ᵥ x)^2+(d ⬝ᵥ x)^2 := by
    simp only [mix,add_dotProduct,smul_dotProduct,smul_eq_mul,sq]
  have hj (u : V) : u ⬝ᵥ mix a b c d x = pair a b x u + pair c d x u := by
    simp only [mix,pair,dotProduct_add,dotProduct_smul,smul_eq_mul,
      dotProduct_comm u a,dotProduct_comm u b,dotProduct_comm u c,dotProduct_comm u d]
    ring
  obtain ⟨h1,_,h2,_,h3,h4⟩ :=
    four_bound A.unit B.unit C.unit A.pa B.pa A.pb B.nc h0 hz (hj y)
      (by rw [hj]; unfold pair; ring) (by rw [hj]; unfold pair; ring) hf
  obtain ⟨ha',hb',hc',hd'⟩ := four_zero A.pa A.pb B.pa B.pb C.nc C.nd C.pb h1 h2 h4 h3
  rw [ha',hb',hc',hd'] at hf
  linarith only [hf,self_pos hx,sq_nonneg (y ⬝ᵥ x),sq_nonneg (v ⬝ᵥ x),sq_nonneg (t ⬝ᵥ x)]

#print axioms quartet
end RA18.Cuts
