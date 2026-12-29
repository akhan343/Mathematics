module
public import TR31.NodePromoteBasic
public import TR31.NodeWidth
public import TR31.OrbitPrefix

/-! Start a stationarity argument with a collection obtained by
restricting independent tangent spaces. -/

@[expose] public section
noncomputable section
namespace TR31.Node
open Binary Module
variable {u : Node} {k : ℕ}

lemma le_occupiedMax (hv : u.Valid) (i : Fin u.shapes.length) :
    finrank ℂ (masks u.a u.n (u.shapes.get i)) ≤ u.occupiedMax := by
  have h {d : ℕ} {l : List ℕ} (hd : d ∈ l) : d ≤ l.foldr max 0 := by
    induction l with
    | nil => simp at hd
    | cons a l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hd with rfl|hd
      · exact le_max_left _ _
      · exact (ih hd).trans (le_max_right _ _)
  apply h
  obtain ⟨j,hj,hne⟩ := sizes_mem u hv i
  exact List.mem_map.mpr ⟨_,hj,by simp [hne]⟩

theorem promote_of_rank
    (hs : secantDim u.a u.n (u.promoted k) = expectedDim u.a u.n (u.promoted k))
    (hv : u.Valid) (ht : promoteCheck u k = true) : u.Independent := by
  classical
  let ι := Fin u.shapes.length
  let S (i : ι) := masks u.a u.n (u.shapes.get i)
  let f (i : ι) := finrank ℂ (S i)
  let Q (i : ι) := k < f i
  let _ : DecidablePred Q := fun i => Nat.decLt _ _
  let r := ∑ i, if Q i then f i else 0
  have ht' := ht
  simp only [promoteCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Layered.fast_eq] at ht'
  have hc : Fintype.card {i // Q i} = u.promoted k := by
    rw [Fintype.card_subtype]
    have h := sizes_sum u hv (fun d => if k < d then 1 else 0)
    change (∑ i, if Q i then 1 else 0) = u.promoted k at h
    rw [← Finset.sum_filter] at h
    simpa using h
  have hr : Fintype.card {i // Q i} * (u.a*(u.n-u.a)+1) ≤
      secRank u.a u.n (Fintype.card {i // Q i}) := by
    rw [hc]
    rw [secantDim_eq_secRank] at hs
    have hh : secRank u.a u.n (u.promoted k) = expectedDim u.a u.n (u.promoted k) := by
      exact_mod_cast hs
    rw [hh,expectedDim,min_eq_right ht'.1.1]
  have hinit : Orbit.Good (fun i : {i // Q i} => S i) r := by
    have hq : r = ∑ i : {i // Q i}, f i := by
      unfold r
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun _ => by simp) _
    rw [hq]
    apply Orbit.tangent_promotion _ _ hv.1 hv.2.1.le hr
    intro i
    exact (fits_selected hv ht (List.get_mem u.shapes i.val) i.property).geometry hv.1 hv.2.1
  have hw : r + (∑ j, if ¬Q j then f j else 0) = u.weight := by
    have h := sizes_sum u hv (fun d => d)
    unfold r
    rw [← Finset.sum_add_distrib]
    apply Eq.trans _ h
    apply Finset.sum_congr rfl
    intro i _
    by_cases hq : Q i <;> simp [hq,f,S]
  unfold Independent lower
  rw [← hw]
  apply Orbit.prefix S Q hinit (le_occupiedMax hv)
  intro i hi
  have hi' : f i ≤ k := Nat.le_of_not_lt hi
  have he : r + (∑ j, if ¬ Q j ∧ f i ≤ f j then f j else 0) = u.layerSum (f i) := by
    unfold r
    rw [← Finset.sum_add_distrib]
    apply Eq.trans _ (sizes_sum u hv (fun d => if f i ≤ d then d else 0))
    apply Finset.sum_congr rfl
    intro j _
    change (if Q j then f j else 0) + (if ¬Q j ∧ f i ≤ f j then f j else 0) =
      if f i ≤ f j then f j else 0
    by_cases hj : Q j
    · simp [hj,hi'.trans (le_of_lt hj)]
    · simp [hj]
  obtain ⟨j,hj,hne⟩ := sizes_mem u hv i
  have hh := ((ht'.2 _ hj).resolve_left hne).resolve_left hi
  change (u.layerSum (f i) ≤ f i ∨
    u.layerSum (f i) - f i + (f i - 1) * u.occupiedMax < u.n.choose u.a) at hh
  rw [← he] at hh
  exact hh

theorem promote (hs : ∀ t, secantDim u.a u.n t = expectedDim u.a u.n t)
    (hv : u.Valid) (ht : promoteCheck u k = true) : u.Independent :=
  promote_of_rank (hs _) hv ht

#print axioms promote
end TR31.Node
