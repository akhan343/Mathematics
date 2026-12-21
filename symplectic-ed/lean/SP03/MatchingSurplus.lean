module
public import SP03.MatchingInsert

/-! For any two positive ranks, the product bound gains all the weighted
matchings which connect the two sides of the cut. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

variable {k t : ℕ}

def crossing (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => (n+1)*(8*lower n)
  | m+2 => 4*crossing n (m+1) + (m+1)*(8*crossing n m) +
      (n+1)*(8*lower (m+n+1))

theorem crossing_eq (m n : ℕ) :
    crossing n m + lower m*lower (n+1)=lower (m+(n+1)) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [crossing,lower]
  | one =>
    rw [show 1+(n+1)=n+2 by omega,crossing,lower,lower,add_comm]
  | more m u v =>
    rw [crossing,lower,show m+2+(n+1)=(m+(n+1))+2 by omega,lower,
      show m+(n+1)+1=m+1+(n+1) by omega,← v,← u,show m+n+1=m+(n+1) by omega,← u]
    ring

theorem away (k n : ℕ) (pos : 0<k) (w : m+2=k+(n+1)) :
    offered k (k+(n+1)) ((n+1)*(8*lower m)) (fun X => ∃ i : Fin (n+1), tag (k+i.val) X) := by
  rw [← w]
  apply options _ (fun _ _ h => Fin.ext (Nat.add_left_cancel h)) (fun _ => by omega)
  intro i
  exact opposite_pair pos ⟨k+i.val,by omega⟩ (by simp)

theorem same (h : bridges m (m+(n+1)) t) :
    offered (m+2) (m+2+(n+1)) ((m+1)*(8*t))
      (fun X => ∃ i : Fin (m+1), tag (i.val+1) X) := by
  apply options _ (fun _ _ h => Fin.ext (Nat.add_right_cancel h)) (fun _ => by omega)
  intro i
  exact add_pair h (by omega) ⟨i.val+1,by omega⟩ (by simp) (by simp; omega)

theorem bridge_count (m n : ℕ) :
    bridges m (m+(n+1)) (crossing n m) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [crossing]
    exact fun _ _ => ⟨fun _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | one =>
    rw [crossing]
    exact forget (away (m:=n) 1 n (by decide) (by omega))
  | more m u v =>
    rw [crossing]
    have b := add_single v (l:=m+2+(n+1)) (by omega)
    have c := same u
    have d := away (m:=m+n+1) (m+2) n (by omega) (by omega)
    refine forget (combine (combine b c ?_) d ?_)
    · rintro X h ⟨i,j⟩
      have := tag_unique (by omega) (by omega) h j
      omega
    · rintro X (h|⟨i,j⟩) ⟨r,f⟩
      · have := tag_unique (by omega) (by omega) h f
        omega
      · have := tag_unique (by omega) (by omega) j f
        omega

theorem crosses_of_across {X : ComplexMat (m+n)} (h : across m X) : Crosses m n X := by
  obtain ⟨i,j,u,v,l⟩ := h
  let a : Fin m := ⟨i.val,u⟩
  let b : Fin n := ⟨j.val-m,by omega⟩
  have t : i=slot m n a := Fin.ext rfl
  have w : j=b.natAdd m := Fin.ext (Nat.add_sub_of_le v).symm
  rw [t,w] at l
  rcases l with l|l
  · exact ⟨.inl a,.inl b,l⟩
  · exact ⟨.inl a,.inr b,l⟩

theorem plus_crossing (m n : ℕ) :
    edDegree m * edDegree (n+1) + crossing n m ≤ edDegree (m+(n+1)) := by
  obtain ⟨d,h,_,_⟩ := independent_on_open (P:=fun _ : Idx (m+(n+1)) → ℂ => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  obtain ⟨X,x,g⟩ := bridge_count m n d h
  have l (i) := (g i).1
  simp only [Good,diag_split (m:=m) (n:=n+1)] at l
  simpa only [Fintype.card_fin] using extra_blocks _ _ X x (fun i => (l i).1)
    (fun i => (l i).2) (fun i => crosses_of_across (g i).2.1)

theorem product_gain (m n : ℕ) (b : 0<n) :
    edDegree m * edDegree n + lower (m+n) ≤ edDegree (m+n) + lower m * lower n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  rw [← crossing_eq m n,← add_assoc]
  exact Nat.add_le_add_right (plus_crossing m n) _

theorem singleton_gain (n : ℕ) :
    4 * edDegree (n+1) + (n+1)*(8*lower n) ≤ edDegree (n+2) := by
  have h := plus_crossing 1 n
  rwa [rank_one_degree,crossing,show 1+(n+1)=n+2 by omega] at h

end SP03.Matching
