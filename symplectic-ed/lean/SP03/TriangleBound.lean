module
public import SP03.TriangleResultant

/-! Counting solutions of a chart using the finite-field tests. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


variable {R T : Type} [Field R] [Fintype T]
def form (H : Chart T) (f : Data R) (L : Sq T R) (q : B) := extract (conic H f L q)
def elim (H : Chart T) (f : Data R) (L : Sq T R) := reduce (form H f L 0) (form H f L 1)
def firstKey (y : Z T → R) := y (.inl (key 0))
def nextKey (y : Z T → R) := y (.inl (key 1))

variable {s : Place} {f : Data ℂ} {g : Data K} {L : Sq T ℂ} {M : Sq T K} {H : Chart T}

theorem same_form (h : Fits s f g) (m : Match s L M) (H : Chart T) (q : B) :
    Same s (form H f L q) (form H g M q) := by
  have a := transport h m H q (At.one s) (At.zero s) (At.zero s)
  have b := transport h m H q (At.zero s) (At.one s) (At.zero s)
  have c := transport h m H q (At.zero s) (At.zero s) (At.one s)
  have d := transport h m H q (At.one s) (At.one s) (At.zero s)
  have e := transport h m H q (At.one s) (At.zero s) (At.one s)
  have k := transport h m H q (At.zero s) (At.one s) (At.one s)
  exact ⟨a,(d.sub a).sub b,b,(e.sub a).sub c,(k.sub b).sub c,c⟩

variable [DecidableEq T]

theorem Valid.relation {y : Z T → ℂ} (w : L*mat H f=1) (v : Valid H f y) :
    (elim H f L).rel (firstKey y) (nextKey y) := by
  have h (q : B) : (form H f L q).eval (firstKey y) (nextKey y) 1=0 := by
    rw [form,← conic_quad,Triangle.conic,firstKey,nextKey,recover_sol w v.lin]
    exact v.conic q
  exact reduced (h 0) (h 1)

def Limit (H : Chart T) (f : Data ℂ) (k : ℕ) :=
  ∃ t : Finset ℂ, t.card ≤ k ∧ (∀ y, Valid H f y → firstKey y ∈ t) ∧
    ∀ y y', Valid H f y → Valid H f y' → firstKey y=firstKey y' → y=y'

theorem four (h : Fits s f g) (inv : M*mat H g=1) (check : (elim H g M).ok) :
    Limit H f 4 := by
  classical
  obtain ⟨L,w,m⟩ := (h.mat H).left M inv
  have k := transfer_test (same_form h m H 0) (same_form h m H 1) check
  have n := Elim.nonzero k
  refine ⟨(elim H f L).pol.roots.toFinset,
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Elim.deg _)),
    fun y v => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots n).mpr
      (Elim.root (v.relation w))),?_⟩
  intro y z a b e
  have j := b.relation w
  rw [← e] at j
  have p := Elim.same k (a.relation w) j
  unfold firstKey at e
  unfold nextKey at p
  exact (recover_sol w a.lin).symm.trans (by rw [e,p,recover_sol w b.lin])

end SP03.Triple.Triangle
