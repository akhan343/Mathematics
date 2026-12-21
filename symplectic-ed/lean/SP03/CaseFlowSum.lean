module
public import SP03.CaseFlowContract

/-! Equivalence between contraction and summation over orders in every size. -/
@[expose] public section
namespace SP03.CaseFlow
noncomputable section
variable {K α β : Type*} [Field K]

def orders : List α → List (List α)
  | [] => [[]]
  | x::l => (orders l).flatMap (insertions x)

theorem order_perm {l w : List α} (h : w ∈ orders l) : w.Perm l := by
  induction l generalizing w with
  | nil => simp [orders] at h; rw [h]
  | cons x l ih =>
    obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp h
    exact (insertions_perm hw).trans ((ih hv).cons x)

theorem interchange (f : α → β → K) (l : List α) (m : List β) :
    (l.map fun x => (m.map (f x)).sum).sum =
    (m.map fun y => (l.map fun x => f x y).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [List.sum_map_add]

variable (z : α → K)

def words (l : List α) (f : Walls α K) := ((orders l).map (score z f.wt)).sum

theorem collect (x : α) (f : Walls α K) (l : List (List α)) :
    ((l.flatMap (insertions x)).map (score z f.wt)).sum =
      (l.map (addUp z f.wt x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,
      List.sum_cons]; rfl

variable [DecidableEq α]
def weight (f : Walls α K) (x y : α) := jumps (f.pair x y) / (z y-z x)

/-- Sum over successive contractions. Parallel walls are taken in list order. -/
def contract : List α → Walls α K → K
  | [], _ => 1
  | [_], _ => 1
  | x::y::l, f => ((y::l).map fun u => weight z f x u * contract (y::l) (f.fuse x u)).sum

theorem first_step (x : α) (l : List α) (f : Walls α K) (n : l ≠ [])
    (d : (x::l).Nodup) (e : Function.Injective z) :
    words z (x::l) f =
      (l.map fun u => weight z f x u * words z l (f.fuse x u)).sum := by
  let b (v : List α) (u : α) := weight z f x u * score z (f.fuse x u).wt v
  have h (v) (hv : v ∈ orders l) :
      addUp z f.wt x v = (l.map (b v)).sum := by
    have p := order_perm hv
    have t : v ≠ [] := by rintro rfl; exact n (List.nil_perm.mp p)
    rw [eliminate z _ _ _ t ((p.cons x).nodup_iff.mpr d) e]
    simp only [b,weight,Walls.jump,Walls.fuse_wt,residue]
    exact (p.map _).sum_eq
  rw [words,orders,collect,List.map_congr_left h,interchange b]
  simp only [b,List.sum_map_mul_left,words]

theorem contract_eq (l : List α) (f : Walls α K) (d : l.Nodup)
    (e : Function.Injective z) : contract z l f = words z l f := by
  induction l generalizing f with
  | nil => simp [contract,words,orders,score]
  | cons x l ih =>
    cases l with
    | nil => simp [contract,words,orders,insertions,score,gap,row]
    | cons y l =>
      rw [contract,first_step z x _ f (by simp) d e]
      exact congrArg List.sum (List.map_congr_left fun u _ =>
        congrArg (weight z f x u * ·) (ih _ (List.nodup_cons.mp d).2))

end
end SP03.CaseFlow
