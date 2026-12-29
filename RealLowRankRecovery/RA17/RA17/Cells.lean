import RA17.Words

/-! Lift quantified truth, one real coordinate at a time, above an arbitrary
connected sign-invariant base. No sample point routine is assumed. -/
noncomputable section
namespace RA17.Cells
open TauCeti MvPolynomial

abbrev Family (n : ℕ) := Finset (MvPolynomial (Fin n) ℤ)
abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n k : ℕ}

def Tracks (P : Family n) (p : Vec n → Prop) : Prop :=
  ∀ S : Set (Vec n), IsConnected S →
    (∀ f ∈ P, SignInvariant (fun x => eval₂ (Int.castRingHom ℝ) x f) S) →
    ∀ x ∈ S, ∀ y ∈ S, p x → p y

theorem Tracks.neg {P : Family n} {p : Vec n → Prop} (hp : Tracks P p) :
    Tracks P (fun x => ¬ p x) :=
  fun S hS h x hx y hy hnx hpy => hnx (hp S hS h y hy x hx hpy)

theorem Tracks.drop {P : Family (n+1)} {p : Vec (n+1) → Prop} (hp : Tracks P p) :
    Tracks P.integerProjection (fun x => ∃ t : ℝ, p (Fin.cons t x)) := by
  intro S hS hs x hx y hy hex
  obtain ⟨t, ht⟩ := hex
  obtain ⟨D⟩ := nonempty_delineation_integerFamily_of_signInvariant_integerProjection
    (P := P) hS.isPreconnected hs
  have hmem : Fin.cons t x ∈ ⋃₀ stackCells S D.root := by
    rw [sUnion_stackCells (fun z => (D.strictMono_root z).monotone)]
    simpa
  obtain ⟨E,hE,hxE⟩ := hmem
  have hy' : y ∈ Fin.tail '' E := by rw [image_tail_of_mem_stackCells D.strictMono_root hE]; exact hy
  obtain ⟨z,hz,rfl⟩ := hy'
  refine ⟨z 0, ?_⟩
  rw [Fin.cons_self_tail]
  refine hp E (isConnected_of_mem_stackCells hS D.continuous_root D.strictMono_root hE)
    ?_ _ hxE _ hz ht
  intro f hf
  have hf' : finSuccEquiv ℝ n (f.map (Int.castRingHom ℝ)) ∈ P.integerFamily :=
    Finset.mem_integerFamily.mpr ⟨_,hf,rfl⟩
  have h := D.signInvariant_eval₂_of_mem_stackCells (φ := RingHom.id ℝ) hf' hE
  simpa only [eval₂_id, eval_map] using h

def cut (n : ℕ) : (k : ℕ) → Family (n+k) → Family n
  | 0, P => P
  | k+1, P => cut n k P.integerProjection

def front (n : ℕ) (i : Fin k) : Fin (n+k) := ⟨i.val, by omega⟩
def back (k : ℕ) (i : Fin n) : Fin (n+k) := i.addNat k

def join (u : Vec k) (v : Vec n) : Vec (n+k) :=
  fun i => if h : i.val < k then u ⟨i.val,h⟩ else v ⟨i.val-k, by omega⟩

@[simp] theorem join_front (u : Vec k) (v : Vec n) (i : Fin k) :
    join u v (front n i) = u i := by simp [join, front]

@[simp] theorem join_back (u : Vec k) (v : Vec n) (i : Fin n) :
    join u v (back k i) = v i := by simp [join, back]

theorem join_cons (u : Vec (k+1)) (v : Vec n) :
    join u v = Fin.cons (u 0) (join (Fin.tail u) v) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [join]
  | succ j =>
    rw [Fin.cons_succ]
    by_cases h : j.val < k
    · simp [join, h, Fin.tail]
    · simp [join, h]

theorem Tracks.existsBlock (k : ℕ) {P : Family (n+k)} {p : Vec (n+k) → Prop}
    (hp : Tracks P p) : Tracks (cut n k P) (fun x => ∃ u : Vec k, p (join u x)) := by
  induction k with
  | zero =>
    have hj (u : Vec 0) (v : Vec n) : join u v = v := by ext; simp [join]
    simpa [hj, cut]
  | succ k ih =>
    intro S hS hs x hx y hy hex
    obtain ⟨u,hu⟩ := hex
    rw [join_cons] at hu
    obtain ⟨v,t,ht⟩ := ih hp.drop S hS hs x hx y hy ⟨Fin.tail u, u 0,hu⟩
    exact ⟨Fin.cons t v, by rw [join_cons]; simpa⟩

theorem Tracks.allBlock (k : ℕ) {P : Family (n+k)} {p : Vec (n+k) → Prop}
    (hp : Tracks P p) : Tracks (cut n k P) (fun x => ∀ u : Vec k, p (join u x)) := by
  simpa only [not_exists, not_not] using (hp.neg.existsBlock k).neg

#print axioms Tracks.allBlock
end RA17.Cells
