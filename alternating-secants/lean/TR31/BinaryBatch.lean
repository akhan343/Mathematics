module
public import TR31.BinarySound

/-! Consecutive batches of a single binary inverse test. -/

@[expose] public section
namespace TR31.Binary
variable {u g : ℕ → ℕ} {p n : ℕ} {j i : ℕ}

theorem run_append {xs ys : List (ℕ × ℕ)}
    (h : run u g p n j xs = true) (h' : run u g p n (j+xs.length) ys = true) :
    run u g p n j (xs++ys) = true := by
  induction xs generalizing j with
  | nil => simpa using h'
  | cons a xs ih =>
    rcases a with ⟨a,b⟩
    rw [run,Bool.and_eq_true] at h
    rw [List.cons_append,run,Bool.and_eq_true]
    refine ⟨h.1,ih h.2 ?_⟩
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using h'

def count (G : List (List ℕ)) := (G.map List.length).sum
def block (u g : ℕ → ℕ) (p n : ℕ) : ℕ → ℕ → List (List ℕ) → Bool
  | _, _, [] => true
  | j, i, x::xs =>
    run u g p n j (x.map (fun a => (i,a))) && block u g p n (j+x.length) (i+1) xs

theorem block_append {xs ys : List (List ℕ)}
    (h : block u g p n j i xs = true)
    (h' : block u g p n (j+count xs) (i+xs.length) ys = true) :
    block u g p n j i (xs++ys) = true := by
  induction xs generalizing j i with
  | nil => simpa [count] using h'
  | cons a xs ih =>
    rw [block,Bool.and_eq_true] at h
    rw [List.cons_append,block,Bool.and_eq_true]
    refine ⟨h.1,ih h.2 ?_⟩
    simpa [count,Nat.add_assoc,Nat.add_comm 1] using h'

theorem block_run {G : List (List ℕ)} (h : block u g p n j i G = true) :
    run u g p n j ((G.zipIdx i).map fun (b,t) => b.map fun a => (t,a)).flatten = true := by
  induction G generalizing j i with
  | nil => rfl
  | cons x xs ih =>
    rw [block,Bool.and_eq_true] at h
    rw [List.zipIdx_cons,List.map_cons,List.flatten_cons]
    refine run_append h.1 ?_
    rw [List.length_map]
    exact ih h.2

theorem sound_batch (p n : ℕ) [NeZero n] (G : List (List ℕ)) (u g : ℕ → ℕ)
    (h : block u g p n 0 0 G = true) : Independent p n G :=
  sound p n G u g (block_run h)

theorem count_columns (G : List (List ℕ)) : (columns G).length = count G := by
  rw [columns,List.length_flatten,List.map_map,count]
  simp only [Function.comp_def,List.length_map]
  have he := congrArg (List.map List.length) (List.zipIdx_map_fst 0 G)
  simpa only [List.map_map,Function.comp_def] using congrArg List.sum he

end TR31.Binary
