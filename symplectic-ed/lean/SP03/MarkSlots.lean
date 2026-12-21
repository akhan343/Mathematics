module
public import SP03.MarkForms

/-! Checked monomial indices for homogeneous degree four. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut.Verify


abbrev Tuple := ℕ × ℕ × ℕ × ℕ
variable {K : Type} [CommRing K]
def eval4 (v : ℕ → K) (a : Tuple) := v a.1 * v a.2.1 * (v a.2.2.1 * v a.2.2.2)

def order (a b c d : ℕ) : Tuple :=
  let u := min (min a b) (min c d)
  let v := max (min a b) (min c d)
  let w := min (max a b) (max c d)
  let x := max (max a b) (max c d)
  (u,min v w,max v w,x)

theorem ordered (v : ℕ → K) (i j k l : ℕ) :
    eval4 v (order i j k l)=v i*v j*(v k*v l) := by
  have pair (a b) : v (min a b)*v (max a b)=v a*v b := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,mul_comm]
  let a := min i j
  let b := min k l
  let c := max i j
  let d := max k l
  calc
    _ = v (min a b) * (v (min (max a b) (min c d))*v (max (max a b) (min c d))) *
        v (max c d) := by simp only [eval4,order,a,b,c,d,mul_assoc]
    _ = (v (min a b)*v (max a b))*(v (min c d)*v (max c d)) := by rw [pair]; ring
    _ = _ := by rw [pair,pair]; unfold a b c d; rw [mul_mul_mul_comm,pair,pair]

def lookup (tab k : ℕ) : Tuple :=
  let w := tab >>> (20*k)
  (w%32, (w/32)%32, (w/1024)%32, (w/32768)%32)

def mon (tab : ℕ) (v : ℕ → K) (k : ℕ) := eval4 v (lookup tab k)

def convert : ℕ → Pairs → Row
  | _, [] => []
  | w, (_,_,a)::l => (w%1024,a)::convert (w/1024) l

def agrees (tab i j : ℕ) : ℕ → Pairs → Bool
  | _, [] => true
  | w, (k,l,_)::s =>
    decide (lookup tab (w%1024) = order i j k l) && agrees tab i j (w/1024) s

theorem agree (tab : ℕ) (v : ℕ → K) (i j w : ℕ) (s : Pairs) (e : agrees tab i j w s=true) :
    val (mon tab v) (convert w s)=v i*v j*value v s := by
  induction s generalizing w with
  | nil => simp [convert,val,value]
  | cons t _ ih =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp e
    rw [convert,val,mon,of_decide_eq_true a,ordered,ih _ b,value]
    ring

end SP03.Series.Gauge.Plane.Pole.Cut.Verify
