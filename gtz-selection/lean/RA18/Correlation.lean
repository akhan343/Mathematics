module
public import RA18.Match
@[expose] public section

/-! A sharp correlation inequality for elementary vectors in two real spaces. -/
open Finset
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι] {E F : Space ι}

def sqv (x : ι → ℝ) := fun i => (x i)^2
def energy (x : ι → ℝ) := ∑ i, (x i)^2

def meets (a b : ι → ℝ) : Prop :=
  (∑ i, a i) * (∑ i, b i) ≤ (Fintype.card ι:ℝ) * (∑ i, a i * b i)

lemma meets_self (a : ι → ℝ) : meets a a := by
  simpa [meets,sq] using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) a

lemma meets.flip {a b : ι → ℝ} (h : meets a b) : meets b a := by
  simpa only [meets,mul_comm] using h

lemma Pool.pick (P : Pool E) {x : ι → ℝ} (hx : x ∈ E) (hn : x ≠ 0)
    (b : ι → ℝ) (h : meets (P.mass x) b) :
    ∃ u ∈ P.vecs, 0 < wt u x ∧ meets (sqv u) b := by
  classical
  obtain ⟨v,hv,hfit⟩ := P.cover x hx hn
  have hpos := (wt_pos (P.ne _ hv)).mpr hfit
  by_contra! hf
  let L := fun u : ι → ℝ => (∑ i, sqv u i) * (∑ i, b i)
  let R := fun u : ι → ℝ => (Fintype.card ι:ℝ) * ∑ i, sqv u i * b i
  have hlt (u) (hu : u ∈ P.vecs) (hp : 0 < wt u x) :
      wt u x * R u < wt u x * L u :=
    mul_lt_mul_of_pos_left (lt_of_not_ge (hf u hu hp)) hp
  have he : ∑ u ∈ P.vecs, wt u x * R u < ∑ u ∈ P.vecs, wt u x * L u := by
    refine sum_lt_sum (fun u hu => ?_) ⟨v,hv,hlt v hv hpos⟩
    rcases (wt_nn u x).eq_or_lt with h0|h0
    · simp [← h0]
    exact (hlt u hu h0).le
  have left : ∑ u ∈ P.vecs, wt u x * L u = (∑ i, P.mass x i) * ∑ i, b i := by
    unfold L mass sqv
    rw [sum_comm (s := univ) (t := P.vecs),sum_mul]
    apply sum_congr rfl
    intro u _
    rw [← mul_sum,mul_assoc]
  have right : ∑ u ∈ P.vecs, wt u x * R u =
      (Fintype.card ι:ℝ) * ∑ i, P.mass x i * b i := by
    unfold R mass sqv
    simp only [sum_mul,mul_sum]
    rw [sum_comm (s := univ) (t := P.vecs)]
    refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_
    ring
  rw [left,right] at he
  exact (not_lt_of_ge h) he

lemma Pool.sign_active (P : Pool E) {u x : ι → ℝ} (hu : u ∈ P.vecs)
    (hw : 0 < wt u x) (i : ι) (hi : u i ≠ 0) : 0 < u i * P.phi x i := by
  have hx := (wt_pos (P.ne _ hu)).mp hw i hi
  have hp := P.mass_pos hu hw hi
  rcases mul_pos_iff.mp hx with h|h
  · rw [P.pos_sign x h.2]
    exact mul_pos h.1 hp
  · rw [P.neg_sign x h.2.le]
    exact mul_pos_of_neg_of_neg h.1 (neg_neg_of_pos hp)

theorem pool_correlation (s : Split E F) (P : Pool E) (Q : Pool F) :
    ∃ u ∈ P.vecs, ∃ v ∈ Q.vecs, (∀ i, 0 ≤ u i * v i) ∧
      energy u * energy v ≤ (Fintype.card ι:ℝ) * (u ⬝ᵥ v)^2 := by
  obtain ⟨x,hx,y,hy,hnx,hny,he⟩ := match_pools s P Q
  have heq : P.mass x = Q.mass y := by
    ext i
    rw [← P.abs_phi,← Q.abs_phi,he]
  obtain ⟨u,hu,hwu,hm⟩ := P.pick hx hnx (P.mass x) (meets_self _)
  rw [heq] at hm
  obtain ⟨v,hv,hwv,hb⟩ := Q.pick hy hny (sqv u) hm.flip
  have hs (i) : 0 ≤ u i * v i := by
    by_cases h : u i = 0
    · simp [h]
    by_cases g : v i = 0
    · simp [g]
    have h1 := P.sign_active hu hwu i h
    rw [he] at h1
    have h2 := Q.sign_active hv hwv i g
    rcases mul_pos_iff.mp h1 with e|e <;> rcases mul_pos_iff.mp h2 with f|f
    · exact (mul_pos e.1 f.1).le
    · linarith
    · linarith
    · exact (mul_pos_of_neg_of_neg e.1 f.1).le
  refine ⟨u,hu,v,hv,hs,le_trans hb.flip ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [sqv,mul_pow,dotProduct] using
    sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun i => u i * v i) (fun i _ => hs i)

/-- Pointwise sign agreement is additional to the squared correlation bound. -/
theorem elementary_correlation (s : Split E F) :
    ∃ u v, Elementary E u ∧ Elementary F v ∧ (∀ i, 0 ≤ u i * v i) ∧
      energy u * energy v ≤ (Fintype.card ι:ℝ) * (u ⬝ᵥ v)^2 := by
  obtain ⟨P,hP⟩ := pool_exists E
  obtain ⟨Q,hQ⟩ := pool_exists F
  obtain ⟨u,hu,v,hv,hs,h⟩ := pool_correlation s P Q
  exact ⟨u,v,hP _ hu,hQ _ hv,hs,h⟩

/-- For a scalar interface the pairing factors through one real number.
The minima over elementary vectors are bounded without assuming general position. -/
theorem product_bound (s : Split E F) (a b : (ι → ℝ) → ℝ)
    (factor : ∀ u ∈ E, ∀ v ∈ F, u ⬝ᵥ v = a u * b v)
    (A B : ℝ) (hb : 0 ≤ B)
    (hA : ∀ u, Elementary E u → A * (a u)^2 ≤ energy u)
    (hB : ∀ v, Elementary F v → B * (b v)^2 ≤ energy v) :
    A * B ≤ Fintype.card ι := by
  obtain ⟨u,v,hu,hv,_,h⟩ := elementary_correlation s
  have pos (z : ι → ℝ) (hn : z ≠ 0) : 0 < energy z := by
    obtain ⟨i,hi⟩ := has_coord hn
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  have hp := mul_pos (pos u hu.2.1) (pos v hv.2.1)
  have hne : u ⬝ᵥ v ≠ 0 := by
    intro he
    rw [he] at h
    simp at h
    linarith
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hne)
  apply le_trans _ h
  rw [factor u hu.1 v hv.1,mul_pow,mul_mul_mul_comm]
  exact mul_le_mul (hA u hu) (hB v hv) (by positivity) (pos u hu.2.1).le

end RA18
