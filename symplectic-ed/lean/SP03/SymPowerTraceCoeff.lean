module
public import SP03.SymPowerTraceTest
public import SP03.SymPowerTraceOuter

/-! A packed matrix is accompanied by bounds for all its digits and
by a specification of the 64 matrix entries. This is preserved by the
polarization sums and by the symmetrized mixed product. -/
@[expose] public section
noncomputable section
namespace SP03.SymPower.Trace
open Matrix SymHidden SymBoundary
open SymmetricCut.Compressed SymmetricCut.Place.TracePole.Macaulay.Steps
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

structure Models (x : ℕ) (A : V) (n : ℕ) : Prop where
  bound : ∀ s < 96, digit x s ≤ n
  val : ∀ i j : Ix, (digit x (coord i j) : F) = A i j

theorem Models.add {x y n m : ℕ} {A B : V}
    (a : Models x A n) (b : Models y B m) (h : n + m < base) :
    Models (x+y) (A+B) (n+m) := by
  have e (s : ℕ) (hs : s < 96) : digit (x+y) s = digit x s + digit y s := by
    simpa using SymWord.digit_add_mul (c:=1) a.bound b.bound (by simpa using h) s hs
  constructor
  · intro s hs
    rw [e _ hs]
    exact Nat.add_le_add (a.bound s hs) (b.bound s hs)
  intro i j
  rw [e _ ((coord_lt i j).trans (by decide)),Nat.cast_add,a.val,b.val,Matrix.add_apply]

theorem Models.zero (n : ℕ) : Models 0 0 n := by
  constructor <;> intros <;> simp [digit]

theorem ordered_model {u v : Array ℕ} {f g : Frame}
    (fu : all 32 (Trace.frameTest u f) = true)
    (gv : all 32 (Trace.frameTest v g) = true)
    (a b : Letter) : Models (ordered f g a.val b.val) (decode u a * decode v b) (8*lim) := by
  let ca (k i : Small) := get (row u a.val) i.val k.val
  let cb (k j : Small) := get (row v b.val) k.val j.val
  let term (k : Small) := row f.columns (8*a.val+k.val) * row g.rows (8*b.val+k.val)
  have term_eq (k : Small) : term k = spaced (ca k) 8 * spaced (cb k) 1 := by
    have hu := (Bool.and_eq_true_iff.mp (each (each fu _ a.isLt) _ k.isLt)).1
    have hv := (Bool.and_eq_true_iff.mp (each (each gv _ b.isLt) _ k.isLt)).2
    dsimp only [term]
    rw [beq_iff_eq.mp hu,beq_iff_eq.mp hv,total_eq,total_eq]
    rfl
  have h (k : Small) (s : ℕ) (hs : s < 96) :
      digit (term k) s ≤ lim ∧ ∀ i j : Small, s = 8*i.val+j.val →
        digit (term k) s = ca k i * cb k j := by
    rw [term_eq]
    exact outer _ _ (fun _ => (Nat.mod_lt _ (by decide : 0<1024)).le)
      (fun _ => (Nat.mod_lt _ (by decide : 0<1024)).le) _ hs
  have summed := SymFourth.Fast.digit_sum term (fun k s hs => (h k s hs).1) (by decide)
  have z : ordered f g a.val b.val = ∑ k, term k := total_eq _ _
  rw [z]
  refine ⟨fun s hs => (summed s hs).2,?_⟩
  intro i j
  have hs := (coord_lt i j).trans (by decide : 64<96)
  rw [(summed _ hs).1]
  have e : ∑ k, digit (term k) (coord i j) = total 8 (fun k =>
      get (row u a.val) (num i) k * get (row v b.val) k (num j)) := by
    rw [total_eq]
    exact Finset.sum_congr rfl fun k _ => (h k _ hs).2
      ⟨num i,num_lt i⟩ ⟨num j,num_lt j⟩ rfl
  rw [e,cast_total,Matrix.mul_apply]
  simp only [Nat.cast_mul,decode,Matrix.of_apply]

abbrev Column := Fin 528

def upperM (u v : Array ℕ) (k : Column) : V :=
  let a := (pair Tables.cols k).1
  let b := (pair Tables.cols k).2
  decode u a * decode v b + if a = b then 0 else decode u b * decode v a

def coeffM (p : Bool) (k : Column) : V :=
  if p then upperM Tables.C Tables.B k + upperM Tables.B Tables.C k
  else upperM Tables.B Tables.B k

theorem upper_model {u v : Array ℕ} {f g : Frame}
    (fu : all 32 (Trace.frameTest u f) = true) (gv : all 32 (Trace.frameTest v g) = true)
    (k : Column) : Models (upper f g k.val) (upperM u v k) (16*lim) := by
  let a := (pair Tables.cols k).1
  let b := (pair Tables.cols k).2
  have x : row Tables.cols k.val / 32 = a.val := (pair_spec Tables.shape_ok k).1.symm
  have y : row Tables.cols k.val % 32 = b.val := rfl
  simp only [upper,x,y,Fin.val_inj]
  have r : Models (if a=b then 0 else ordered f g b.val a.val)
      (if a=b then 0 else decode u b * decode v a) (8*lim) := by
    split
    · exact Models.zero _
    exact ordered_model fu gv b a
  exact (ordered_model fu gv a b).add r (by decide)

variable {b c : Frame}
    (fb : all 32 (Trace.frameTest Tables.B b) = true)
    (fc : all 32 (Trace.frameTest Tables.C c) = true)

include fb fc in
theorem quad_value (p : Bool) (k : Column) (i j : Ix) :
    (digit (quad p b c k.val) (coord i j) : F) = coeffM p k i j := by
  cases p
  · exact (upper_model fb fb k).val i j
  exact ((upper_model fc fb k).add (upper_model fb fc k) (by decide)).val i j

def ordEquiv : (Ix × Ix) ≃ Fin 64 where
  toFun z := ⟨coord z.1 z.2,coord_lt _ _⟩
  invFun := Marked.pixel
  left_inv z := pixel_num _ _
  right_inv s := by
    apply Fin.ext
    change coord (Marked.pixel s).1 (Marked.pixel s).2 = s.val
    rw [coord,(num_pixel s).1,(num_pixel s).2,Nat.div_add_mod]

theorem sum_coord (f : ℕ → F) :
    ∑ s : Fin 64, f s.val = ∑ i : Ix, ∑ j : Ix, f (coord i j) := by
  rw [← Equiv.sum_comp ordEquiv (fun s => f s.val),Fintype.sum_prod_type]
  rfl

variable {u : Bool → Array ℕ} {v : Array ℕ}
    (left : ∀ p, between 0 528 (leftTest p b c (u p)))
    (right : between 0 64 (rightTest (u false) v))
    (checked : ∀ p, between 0 528 (traceTest p (u p) v))

include fb fc left in
theorem left_value (p : Bool) (k : Column) (i j : Ix) :
    (read (row (u p) k.val) (coord i j) : F) = coeffM p k i j := by
  exact (compare_ok (left p _ (Nat.zero_le _) k.isLt) _
    ((coord_lt i j).trans (by decide))).trans (quad_value fb fc p k i j)

include fb fc left right checked in
theorem coefficient (p : Bool) (a k : Column) :
    (read (row (table p) a.val) k.val : F) = (coeffM p a * coeffM false k).trace := by
  have fit (s : ℕ) (hs : s < 64) := (Bool.and_eq_true_iff.mp (right s (Nat.zero_le _) hs)).1
  have data (i j : Ix) :
      digit (row v (coord i j)) k.val = read (row (u false) k.val) (coord j i) := by
    have e := each (Bool.and_eq_true_iff.mp (right _ (Nat.zero_le _) (coord_lt i j))).2
      _ k.isLt
    have h := num_lt j
    have z : 8*(coord i j%8) + coord i j/8 = coord j i := by unfold coord; omega
    simpa only [z] using beq_iff_eq.mp e
  rw [blocks_ok (checked p _ (Nat.zero_le _) a.isLt) _ k.isLt,
    rectangular (by decide : 64<256) _ _ fit k.isLt]
  rw [sum_coord (fun l => (read (row (u p) a.val) l : F) * (digit (row v l) k.val : F))]
  simp only [data,left_value fb fc left,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]

#print axioms coefficient
end SP03.SymPower.Trace
end
