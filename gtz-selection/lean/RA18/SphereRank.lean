module
public import RA18.SphereComplement
@[expose] public section

/-! Equal-length rank and corank three, including the equality classification. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

variable {n r : ℕ} {U : Frame (Fin n) r} {V : Frame (Fin n) 3}

open Classical in
def lineCount (V : Frame (Fin n) 3) (p : Vec) := (univ.filter fun i => Line (directions V i) p).card

def Repeated (V : Frame (Fin n) 3) :=
  ∃ a b c, Regular a b c ∧ (∀ i, VertexLine a b c (directions V i)) ∧
    ∀ p, Vertex a b c p → n=4*lineCount V p

lemma count_eq (V : Frame (Fin n) 3) (p : Vec) (hn : 0 < n) :
    lineMass (directions V) (fun _ => 3/n) p=3/4 ↔ n=4*lineCount V p := by
  classical
  unfold lineMass lineCount
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  norm_cast
  omega

theorem balanced_iff (hn : 0 < n) : Balanced V ↔ Repeated V := by
  constructor
  · rintro ⟨a,b,c,hr,hm,hv,_⟩
    exact ⟨a,b,c,hr,fun i => hv i (by positivity),fun p h => (count_eq _ _ hn).mp (hm p h)⟩
  rintro ⟨a,b,c,hr,hv,hm⟩
  exact ⟨a,b,c,hr,fun p h => (count_eq _ _ hn).mpr (hm p h),fun i _ => hv i,
    0,fun i => Or.inl (hv i)⟩

theorem three_equality (h : Fixed.ReducedReplay) (hn : 0 < n) (ho : ortho V) (he : EqualLength V) :
    ¬Selected true V ↔ Repeated V := (rank_three_strict h hn ho he).trans (balanced_iff hn)

theorem corank_three (h : Statement) (hn : n=r+3) (ho : ortho U) (he : EqualLength U) :
    Selected false U := by
  obtain ⟨V,hv,hc⟩ := completion hn ho
  exact hc.transfer hn (by omega) ho
    (rank_three h (by omega) hv (hc.length hn (by omega) he))

theorem corank_three_equality (h : Fixed.ReducedReplay) (hn : n=r+3) (ho : ortho U)
    (he : EqualLength U) :
    ¬Selected true U ↔ ∃ V : Frame (Fin n) 3, ortho V ∧ Complement U V ∧ Repeated V := by
  constructor
  · obtain ⟨V,hv,hc⟩ := completion hn ho
    intro hs
    refine ⟨V,hv,hc,(three_equality h (by omega) hv (hc.length hn (by omega) he)).mp ?_⟩
    exact fun h1 => hs (hc.transfer hn (by omega) ho h1)
  rintro ⟨V,hv,hc,hr⟩ hs
  have h1 := (three_equality h (by omega) hv (hc.length hn (by omega) he)).mpr hr
  exact h1 (hc.symm.transfer (by omega) (by omega) hv hs)

/-- The spectral inverse guarantee in the notation of RA18. -/
theorem equal_length_bound (h : Fixed.ReducedReplay) (hr : 1 ≤ r) (hn : r < n)
    (hk : min r (n-r)=3) (U : Frame (Fin n) r) (ho : ortho U) (he : EqualLength U) :
    ∃ e : Fin r ↪ Fin n, inverseBound n (rows U e) := by
  apply selected_floor.mp
  rcases show r=3 ∨ n=r+3 by omega with h3|h3
  · subst r
    exact rank_three (Fixed.of_reduced h) (by omega) ho he
  exact corank_three (Fixed.of_reduced h) h3 ho he

theorem strict_unless_four (h : Fixed.ReducedReplay) (hr : 1 ≤ r) (hn : r < n)
    (hk : min r (n-r)=3) (U : Frame (Fin n) r) (ho : ortho U) (he : EqualLength U)
    (h4 : ¬4 ∣ n) : Selected true U := by
  by_contra hs
  apply h4
  rcases show r=3 ∨ n=r+3 by omega with h3|h3
  · subst r
    exact ((rank_three_strict h (by omega) ho he).mp hs).divides (by omega)
  obtain ⟨V,_,_,ha⟩ := (corank_three_equality h h3 ho he).mp hs
  exact ((balanced_iff (by omega)).mpr ha).divides (by omega)

#print axioms three_equality
#print axioms corank_three_equality
#print axioms equal_length_bound
#print axioms strict_unless_four
end RA18.Sphere
