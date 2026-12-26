module
public import SP03.MarkBasis

/-! Substitution in the homogeneous quadratic equations over any ring of characteristic 1009. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut.Verify


open Matrix PrimeLift PrimeFiber Compress
abbrev Pairs := List (ℕ × ℕ × ℕ)
variable {K : Type} [CommRing K] {v : ℕ → K}

def terms (c : ℕ) (a b : Row) : Pairs :=
  a.flatMap fun u => b.map fun w => (u.1,w.1,(c*u.2*w.2)%p)

def value (v : ℕ → K) : Pairs → K
  | [] => 0
  | (i,j,a)::l => a*(v i*v j)+value v l

theorem append (v : ℕ → K) (a b : Pairs) :
    value v (a++b)=value v a+value v b := by
  induction a with
  | nil => simp [value]
  | cons e _ ih => simp [value,ih,add_assoc]

theorem product [CharP K p] (v : ℕ → K) (c : ℕ) (a b : Row) :
    value v (terms c a b)=c*val v a*val v b := by
  have t (u : ℕ × ℕ) :
      value v (b.map fun w => (u.1,w.1,(c*u.2*w.2)%p))=c*(u.2*v u.1)*val v b := by
    induction b with
    | nil => simp [value,val]
    | cons z _ ih =>
      simp only [List.map_cons,value,ih,reduce (K:=K),Nat.cast_mul,val]
      ring
  induction a with
  | nil => simp [terms,value,val]
  | cons u _ ih =>
    rw [terms,List.flatMap_cons,append,t,← terms,ih,val]
    ring

def factors (B : ℕ → Row) (t : Bool) (i j k : I) : Pairs :=
  let F (a b) := B (pos t a b)
  terms (coeff k 1) (F k i) (F k.swap j) ++
  terms (coeff j 1) (F k i) (F k j.swap) ++
  terms (coeff i 1) (F k j) (F k i.swap)

def eight : List I := [.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inr 1,.inr 2,.inr 3]
def qgen (B : ℕ → Row) (id : ℕ) : Pairs :=
  eight.flatMap (factors B (decide (64 ≤ id)) (entry (id/8%8)) (entry (id%8)))

theorem expand (v : ℕ → K) (u : I → Pairs) :
    value v (eight.flatMap u)=∑ k, value v (u k) := by
  simp [eight,append,Fin.sum_univ_four,add_assoc]

theorem small (t : Bool) (i j : I) : pos t i j<64 := by
  revert t i j
  decide +kernel

theorem Jleft (A : Mat 4 K) (i j : I) :
    (J₀ 4 K * A) i j = sgn i * A i.swap j := by
  cases i <;> simp [J₀,J,sgn,Matrix.mul_apply,Matrix.one_apply]

theorem equations [CharP K p] {Y : Mat 4 K} {S : Set (Entry 4)} (h : Cone S (liftZ witness K) Y)
    (B : ℕ → Row) (b : ∀ k, k<64 → val v (B k)=read Y k) (id : ℕ) :
    value v (qgen B id)=0 := by
  have e (t : Bool) (i j : I) : val v (B (pos t i j))=flipM Y t i j :=
    (b _ (small t i j)).trans (pixel _ t i j)
  have f (t : Bool) : quadratic (flipM Y t)=0 := by
    cases t
    · exact h.square
    · exact h.dual
  let i := entry (id/8%8)
  let j := entry (id%8)
  let t := decide (64 ≤ id)
  let A := flipM Y t
  have u := congrArg (fun M => M i j) (f t)
  change (Aᵀ * J₀ 4 K * A - (Aᵀ * A * J₀ 4 K + (Aᵀ * A * J₀ 4 K)ᵀ)) i j=0 at u
  rw [Matrix.mul_assoc,Matrix.sub_apply,Matrix.add_apply,Matrix.transpose_apply,Jright,Jright,
      Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply] at u
  rw [qgen,expand,← u]
  simp only [factors,append,product,e,val_coeff,Nat.cast_one,mul_one,Matrix.transpose_apply,
    Jleft,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold A t i j
  ring

end SP03.Series.Gauge.Plane.Pole.Cut.Verify
