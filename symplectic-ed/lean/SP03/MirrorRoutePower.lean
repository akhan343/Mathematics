module
public import SP03.MirrorRouteData

/-! Every mirror-fixed direction has zero fourth powers over any
commutative ring of characteristic 1009. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut.Verify.Mirror

open Matrix
variable {K : Type} [CommRing K] {v : ℕ → K}

theorem linear_sum (r : Row) (x : K) (u : ∀ a∈r, x*v a.1=0) : x*val v r=0 := by
  induction r with
  | nil => simp [val]
  | cons a r ih =>
    rw [val,mul_add,mul_left_comm,u a (by simp), mul_zero,zero_add]
    exact ih (fun t e => u _ (List.mem_cons_of_mem _ e))

theorem power_zero (r : Row) (h : covers r=true)
    (e : ∀ s, meets s=true → eval4 v s=0) : val v r ^ 4 = 0 := by
  have aux (a) (ha : a∈r) (b) (hb : b∈r) (c) (hc : c∈r) (d) (hd : d∈r) :
      v a.1 * v b.1 * v c.1 * v d.1=0 := by
    rw [mul_assoc _ (v c.1),← ordered]
    unfold covers at h
    simp only [List.all_eq_true] at h
    exact e _ (h a ha b hb c hc d hd)
  rw [show val v r ^ 4=val v r * val v r * val v r * val v r by ring]
  apply linear_sum
  intro a ha
  rw [mul_comm,← mul_assoc,← mul_assoc]
  apply linear_sum
  intro b hb
  rw [show v a.1 * val v r * val v r * v b.1=v a.1*v b.1*val v r*val v r by ring]
  apply linear_sum
  intro c hc
  rw [mul_assoc _ (val v r),mul_comm (val v r),← mul_assoc]
  exact linear_sum _ _ (aux a ha b hb c hc)

theorem fourth [CharP K p] {Y : Mat 4 K} (h : Cone positions (liftZ witness K) Y) (y : Sector Y)
    (i j : I) : Y i j ^ 4=0 := by
  let v := fun i => read Y (free i)
  have a := reconstructed basis free ids multipliers basis_ok h y
  have b := rows_good catalog (Symmetric.equations (v:=v) h basis a) forms_ok slots_ok
  have e (s) (hs : meets s=true) : eval4 v s=0 := by
    obtain ⟨k,hk,hg⟩ := List.any_eq_true.mp hs
    have u := checked (l:=table) b [(goal k,1)] 213 (combo k) (List.all_eq_true.mp fourth_ok k hk)
    rw [← of_decide_eq_true hg]
    simpa only [val,Nat.cast_one,one_mul,add_zero,mon] using u
  have w : index i j < 64 := small false i j
  have f : val v (basis (index i j))=Y i j := (a _ w).trans (pixel Y false i j)
  rw [← f]
  exact power_zero _ (List.all_eq_true.mp cover_ok _ (List.mem_range.mpr w)) e

theorem no_direction {K : Type} [Field K] [CharP K p] {Y : Mat 4 K}
    (h : Cone positions (liftZ witness K) Y) (y : Sector Y) : Y=0 := by
  ext i j
  change Y i j=0
  by_contra n
  exact pow_ne_zero 4 n (fourth h y i j)

end SP03.Series.Gauge.Plane.Pole.Cut.Verify.Mirror
