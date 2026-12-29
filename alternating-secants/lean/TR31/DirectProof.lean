module
public import TR31.NodeTangent
public import TR31.BinaryBatch
public import TR31.OrbitFirst

/-! An ordinary critical pair can be certified with one binary inverse.
The first m groups use all tangent generators, the last group only as many
as needed to span the remaining exterior coordinates. -/

@[expose] public section
noncomputable section
namespace TR31.Direct
open Module Binary

variable {p n : ℕ}

theorem lower [NeZero n] (hp : 0 < p) (hn : p < n)
    {G : List (List ℕ)} (hg : ∀ x ∈ G, x ⊆ Node.tangent p n)
    (h : Independent p n G) : count G ≤ secRank p n G.length := by
  obtain ⟨u,_,he⟩ := Node.masks_tangent hp hn
  have hv (x) (hx : x ∈ G) : Binary.Valid p n x :=
    fun _ ha => Node.valid_tangent hp hn _ (hg x hx ha)
  obtain ⟨g,hg'⟩ := good_of_independent hv h
  rw [count_columns] at hg'
  apply hg'.trans
  apply le_trans _ (Orbit.tangent_to_secRank (Fintype.card_fin G.length) fun j => g j ∘ u)
  apply Submodule.finrank_mono
  apply iSup_le
  intro j
  apply le_iSup_of_le j
  rw [← Transfer.move_tangent,← he]
  apply Submodule.map_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,I,hI,rfl⟩
  exact mem_masks (hg _ (List.getElem_mem j.isLt) hx) hI

variable {u g : ℕ → ℕ}

def rows (u g : ℕ → ℕ) (p n : ℕ) (T : List ℕ) (i : ℕ) : Bool :=
  run u g p n (i*T.length) (T.map fun x => (i,x))

def series (u g : ℕ → ℕ) (p n : ℕ) (T : List ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | i, k+1 => rows u g p n T i && series u g p n T (i+1) k

lemma series_add {T : List ℕ} {i k l : ℕ}
    (h : series u g p n T i k = true) (h' : series u g p n T (i+k) l = true) :
    series u g p n T i (k+l) = true := by
  induction k generalizing i with
  | zero => simpa using h'
  | succ k ih =>
    rw [series,Bool.and_eq_true] at h
    rw [Nat.succ_add,series,Bool.and_eq_true]
    refine ⟨h.1,ih h.2 ?_⟩
    simpa [Nat.add_assoc,Nat.add_comm 1] using h'

lemma series_block {T : List ℕ} {i k : ℕ}
    (h : series u g p n T i k = true) :
    block u g p n (i*T.length) i (List.replicate k T) = true := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [series,Bool.and_eq_true] at h
    rw [List.replicate_succ,block,Bool.and_eq_true]
    refine ⟨h.1,?_⟩
    simpa only [Nat.succ_mul] using ih h.2

theorem endpoints [NeZero n] (hp : 0 < p) (hn : p < n)
    (m : ℕ) (T X : List ℕ) (u g : ℕ → ℕ)
    (ht : T = Node.tangent p n) (hx : X ⊆ T)
    (hc : m*T.length + X.length = n.choose p)
    (h : series u g p n T 0 m = true)
    (h' : run u g p n (m*T.length) (X.map fun x => (m,x)) = true) :
    ∀ s, secantDim p n s = expectedDim p n s := by
  let G := List.replicate m T
  have hw : block u g p n 0 0 G = true := by simpa [G] using series_block h
  have hg : ∀ x ∈ G, x ⊆ Node.tangent p n := by
    intro x h
    rw [(List.mem_replicate.mp h).2,ht]
  have hgc : count G = m*T.length := by simp [G,count,List.sum_replicate]
  have hgl : G.length = m := List.length_replicate
  have hlo := lower hp hn hg (sound_batch p n G u g hw)
  rw [hgc,hgl,ht,Node.length_tangent] at hlo
  have hb : block u g p n 0 0 (G++[X]) = true := by
    apply block_append hw
    simpa [hgc,hgl,block] using h'
  have hu : ∀ x ∈ G++[X], x ⊆ Node.tangent p n := by
    intro x hx'
    rcases List.mem_append.mp hx' with h₁|h₂
    · exact hg _ h₁
    · rwa [List.mem_singleton.mp h₂,← ht]
  have hhi := lower hp hn hu (sound_batch _ _ _ _ _ hb)
  rw [List.length_append,hgl,show count (G++[X]) = n.choose p by
    rw [← hc,← hgc]
    simp [count]] at hhi
  intro s
  rw [secantDim_eq_secRank,of_endpoints p n m (secRank_one p n hp hn.le).le hlo hhi]

#print axioms endpoints
end TR31.Direct
