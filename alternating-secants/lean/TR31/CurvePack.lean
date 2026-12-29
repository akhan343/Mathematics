module
public import TR31.Curve
public import TR31.CubeAnchorDelete

/-! A small calculus for the width and three varying tag counts of cubic
two-block witnesses. An extension operation can be composed or repeated. -/
@[expose] public section
namespace TR31.CubeAnchor

open Split (InBlock)
theorem W.reindex {h n u : ℕ} {a : Counts} {e e' : ℕ → ℕ}
    (hx : W e h n a u) (he : ∀ t, t ≤ h → e t = e' t) :
    W e' h n a u := by
  have eq (t : ℕ) (ht : t ≤ h) (i : ℕ) : InBlock e' t i ↔ InBlock e t i := by
    simp only [InBlock, he t ht, he (t-1) (by omega)]
  obtain ⟨r,c,hr,hc,x,hd⟩ := hx
  refine ⟨r,c,?_,?_,x,?_⟩
  · intro i
    refine ⟨(hr i).1,(hr i).2.1,fun t ht hu => ?_⟩
    obtain ⟨j,hj⟩ := (hr i).2.2 t ht hu
    exact ⟨j,(eq t hu _).mpr hj⟩
  · intro j
    obtain ⟨ht,hj,hi,hb,hq,hv⟩ := hc j
    refine ⟨ht,hj,hi,fun hne => (eq _ ht _).mpr (hb hne),hq,fun hq' => ?_⟩
    obtain ⟨hh,hne,hl⟩ := hv hq'
    exact ⟨hh,hne,fun h' => ⟨(hl h').1,(eq _ hh _).mpr (hl h').2⟩⟩
  · suffices mat e' x r c = mat e x r c by rwa [this]
    ext i j
    change entry e' x (r i) (c j) = entry e x (r i) (c j)
    unfold entry
    congr 1
    ext k l
    by_cases hq : 2 ≤ (c j).q.val
    · have hh := ((hc j).2.2.2.2.2 hq).1
      simp only [Matrix.of_apply,eq _ (hc j).1,eq _ hh]
    · simp only [Matrix.of_apply,eq _ (hc j).1,hq,false_and]

namespace Cell
theorem mono (k r h : ℕ) : Monotone (cuts k r h) := by
  intro a b hab
  unfold cuts
  split_ifs <;> omega
end Cell

namespace Curve
open Cell (counts)

structure Bag where
  z : ℕ
  a : ℕ
  d : ℕ
  e : ℕ
deriving DecidableEq, Repr

def empty : Bag := ⟨0,0,0,0⟩
def plus (x y : Bag) : Bag := ⟨x.z+y.z,x.a+y.a,x.d+y.d,x.e+y.e⟩
def times (t : ℕ) (x : Bag) : Bag := ⟨t*x.z,t*x.a,t*x.d,t*x.e⟩

def Two (k r f y b c : ℕ) (B : Bag) (l : ℕ) : Prop :=
  W (Cell.cuts k r 0) 2 (k+r+B.z) (counts f y B.a b c B.d B.e 0 0) l

def Pump (k r f y : ℕ) (s : Bag) : Prop :=
  ∀ (b c : ℕ) (B : Bag) (l : ℕ), Two k r f y b c B l →
    Two k r f y b c (plus B s) (l+k*r*s.z)

variable {k r f y : ℕ} {s t : Bag}

theorem pump_empty (k r f y : ℕ) : Pump k r f y empty := by
  intro b c B l h
  simpa [empty,plus] using h

theorem Pump.add (hs : Pump k r f y s) (ht : Pump k r f y t) :
    Pump k r f y (plus s t) := by
  intro b c B l h
  simpa [plus,mul_add,add_assoc] using ht _ _ _ _ (hs _ _ _ _ h)

theorem Pump.mul (hs : Pump k r f y s) (i : ℕ) : Pump k r f y (times i s) := by
  induction i with
  | zero => simpa [times,empty] using pump_empty k r f y
  | succ i ih => simpa [times,plus,add_mul] using Pump.add ih hs

theorem pump_atom {h a d e : ℕ} (hh : 0 < h)
    (hc : k*r*h ≤ Cell.capacity k r h 0 0 0 a 0 0 d e f y)
    (ha : Cell.Valid k r h 0 0 0 a 0 0 d e f y) :
    Pump k r f y ⟨h,a,d,e⟩ := by
  intro b c B l H
  have first : W (Cell.cuts k r h) 2 (k+r+B.z)
      (counts f y B.a b c B.d B.e 0 0) l := W.reindex H (by
    intro i hi
    interval_cases i <;> rfl)
  have last : W (Cell.cuts k r h) 3 (k+r+B.z+h)
      (counts 0 0 a 0 0 d e f y) (k*r*h) := by
    unfold Cell.Valid at ha
    rw [Cell.height, ite_eq_left (ne_of_gt hh), Cell.order, Cell.rows, ite_eq_left (ne_of_gt hh), min_eq_left hc] at ha
    exact ha.extend (by omega) (by intros; exact le_rfl)
  have G := glue (h := 2) (k := h) (Cell.mono k r h) rfl rfl
    (by intro t ht q hq hu; omega)
    (by intro q; rfl) first last
  have G' := G.reindex (e' := Cell.cuts k r 0) (by
    intro i hi
    interval_cases i <;> rfl)
  refine G'.extend (by simp [plus,add_assoc]) ?_
  intro i hi q
  interval_cases i <;> fin_cases q <;> simp [plus,counts]

/-- Table rows use literal natural numbers. Their validity means the specified
integer minor exists. Only entries referenced by the table need to be proved. -/
structure Job where
  k : ℕ
  r : ℕ
  h : ℕ
  z : ℕ
  f : ℕ
  y : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  v : ℕ
  w : ℕ
deriving DecidableEq, Repr

def Job.checked (j : Job) : Prop :=
  Cell.Valid j.k j.r j.h j.z j.f j.y j.a j.b j.c j.d j.e j.v j.w

def Job.order (j : Job) :=
  Cell.order j.k j.r j.h j.z j.f j.y j.a j.b j.c j.d j.e j.v j.w

def Job.portion (j : Job) : Bag := ⟨j.h,j.a,j.d,j.e⟩
def Job.start (j : Job) : Bag := ⟨j.z,j.a,j.d,j.e⟩

def Job.fits (j : Job) (k r f y : ℕ) : Bool :=
  j.k == k && j.r == r && 0 < j.h && j.z == 0 && j.f == 0 && j.y == 0 &&
  j.b == 0 && j.c == 0 && j.v == f && j.w == y &&
  decide (k*r*j.h ≤ Cell.capacity k r j.h 0 0 0 j.a 0 0 j.d j.e f y)

theorem Job.pump {j : Job} (hj : j.checked) (hf : j.fits k r f y) :
    Pump k r f y j.portion := by
  rcases j with ⟨k',r',h,z,f',y',a,b,c,d,e,v,w⟩
  simp only [fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk,hr⟩,hh⟩,hz⟩,hf⟩,hy⟩,hb⟩,hc⟩,hv⟩,hw⟩,ho⟩ := hf
  subst_vars
  exact pump_atom hh ho hj

abbrev Plan := List (ℕ × ℕ)

def amount (jobs : ℕ → Job) (P : Plan) : Bag :=
  P.foldr (fun (i,t) b => plus (times t (jobs i).portion) b) empty

def planOK (jobs : ℕ → Job) (k r f y : ℕ) (P : Plan) : Bool :=
  P.all (fun (i,_) => (jobs i).fits k r f y)

theorem amount_pump {jobs : ℕ → Job} (hj : ∀ i, (jobs i).checked)
    (P : Plan) (hp : planOK jobs k r f y P) : Pump k r f y (amount jobs P) := by
  induction P with
  | nil => exact pump_empty _ _ _ _
  | cons p ps ih =>
    rcases p with ⟨i,t⟩
    simp only [planOK,List.all_cons,Bool.and_eq_true] at hp
    exact Pump.add (Pump.mul (Job.pump (hj i) hp.1) t) (ih hp.2)

end Curve
end TR31.CubeAnchor
