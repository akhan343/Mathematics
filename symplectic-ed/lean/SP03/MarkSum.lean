module
public import SP03.MarkPack

/-! Exact sparse rows and linear combinations encoded by ten-bit coefficients. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut.Verify


abbrev Row := List (ℕ × ℕ)
abbrev Word := ℕ × ℕ
variable {K : Type} [CommRing K]
def val (v : ℕ → K) : Row → K
  | [] => 0
  | (i,a)::l => a*v i + val v l

def plus (x y : Word) : Word := (x.1 + y.1, x.2 + y.2)
def times (a : ℕ) (x : Word) : Word := (a*x.1, a*x.2)

def encode : Row → Word
  | [] => (0,0)
  | (i,a)::l => plus (a * base ^ i, a) (encode l)

def combine : List Word → ℕ → Word
  | [], _ => (0,0)
  | x::xs, c => plus (times (c % 1024) x) (combine xs (c/1024))

def Good (v : ℕ → K) (x : Word) := Rep v x.1 x.2 0
theorem pack (v : ℕ → K) (r : Row) : Rep v (encode r).1 (encode r).2 (val v r) := by
  induction r with
  | nil => exact .zero _
  | cons t _ ih => exact .add (.unit t.1 t.2) ih

theorem good_row (v : ℕ → K) (r : Row) (h : val v r=0) : Good v (encode r) := by
  simpa only [Good,h] using pack v r

theorem combination (v : ℕ → K) (l : List Word) (h : ∀ w∈l, Good v w) (c : ℕ) :
    Good v (combine l c) := by
  induction l generalizing c with
  | nil => exact Rep.zero _
  | cons w l ih =>
    have a : Rep v w.1 w.2 0 := h w (by simp)
    have b : Good v (combine l (c / 1024)) :=
      ih (fun y e => h y (List.mem_cons_of_mem _ e)) _
    simpa only [Good,combine,times,plus,mul_zero,add_zero] using (a.times (c % 1024)).add b

def test (d : ℕ) (x : Word) := decide (x.2 < base) && clean d x.1

theorem checked [CharP K p] {v : ℕ → K} {l : List Word} (h : ∀ w∈l, Good v w)
    (r : Row) (d c : ℕ) (e : test d (plus (encode r) (combine l c))=true) : val v r=0 := by
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp e
  have t := (pack v r).add (combination v l h c)
  exact (add_zero _).symm.trans (t.vanish (of_decide_eq_true a) b)

theorem val_append (v : ℕ → K) (a b : Row) : val v (a++b)=val v a+val v b := by
  induction a with
  | nil => simp [val]
  | cons t _ ih => simp [val,ih,add_assoc]

theorem val_map (v : ℕ → K) (g : ℕ → ℕ) (a : Row) :
    val v (a.map fun t => (g t.1,t.2))=val (fun i => v (g i)) a := by
  induction a with
  | nil => rfl
  | cons t _ ih => simp [val,ih]

theorem neg_p [CharP K p] : ((1008:ℕ):K) = -1 := by
  have h := CharP.cast_eq_zero K p
  rw [show p=1008+1 from rfl,Nat.cast_add,Nat.cast_one] at h
  exact eq_neg_of_add_eq_zero_left h

end SP03.Series.Gauge.Plane.Pole.Cut.Verify
