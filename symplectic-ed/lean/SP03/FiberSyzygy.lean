module
public import SP03.FiberHomotopy

/-! A regular sequence of length equal to the number of generators gives all first syzygies by alternating relations. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
namespace Pole
namespace Koszul
variable {ι R : Type} [CommRing R] {T B : List ι → R}


variable [Fintype ι] {g : ι → R} {J : Ideal R} {n k : ℕ}

def Chain (g : ι → R) (J : Ideal R) : ℕ → Prop
  | 0 => True
  | n+1 => ∃ p ∈ Ideal.span (Set.range g),
      (∀ y,p*y∈J → y∈J) ∧ Chain g (J ⊔ Ideal.span {p}) n

theorem exact_array (c : R) (e : c+c=1) (t : Alt T) (a : Chain g J n)
    (l : Fintype.card ι < k+n) (z : ∀ s : List ι, s.length+1=k → down g T s∈J) :
    ∃ B, Alt B ∧ ∀ s : List ι, s.length=k → T s-down g B s∈J := by
  induction n generalizing J T k with
  | zero =>
    refine ⟨fun _ => 0,by intro _ _ _ _; simp,fun s h => ?_⟩
    have u : ¬s.Nodup := fun v => by have := v.length_le_card; omega
    simp [t.dup s u c e,down]
  | succ n ih =>
    obtain ⟨p,u,v,w⟩ := a
    obtain ⟨b,d⟩ := Ideal.mem_span_range_iff_exists_fun.mp u
    have f : ∑ i,g i*b i=p := by simpa [mul_comm] using d
    have aux (s : List ι) (m : s.length=k) :
        p*T s-down g (wedge b T) s∈J := by
      rw [contract_wedge,f,sub_sub_cancel]
      exact wedge_ideal b s (fun x h => z x (h.trans m))
    have y (s : List ι) (m : s.length+1=k+1) :
        down g (wedge b T) s∈J ⊔ Ideal.span {p} := by
      have p' : p*T s∈Ideal.span {p} := Ideal.mem_span_singleton.mpr (dvd_mul_right p _)
      refine Submodule.mem_sup.mpr ⟨_,J.neg_mem (aux s (by omega)),_,p',?_⟩
      abel
    obtain ⟨H,r,j⟩ := ih (t.wedge b) w (by omega : Fintype.card ι < k+1+n) y
    let L := fun s => wedge b T s - down g H s
    have o : Alt L := by
      intro u i j s
      dsimp [L]
      rw [(t.wedge b) u i j s,(r.contract g) u i j s]
      abel
    obtain ⟨B,x,q⟩ := odd_divide o c e p J
    have f' (s : List ι) (m : s.length=k+1) : L s-p*B s∈J := by
      obtain ⟨a,ha,z,hz,bz⟩ := Submodule.mem_sup.mp (j s m)
      obtain ⟨a',rfl⟩ := Ideal.mem_span_singleton.mp hz
      apply q
      exact ⟨a',by rw [show L s=a+p*a' from bz.symm,add_sub_cancel_right]; exact ha⟩
    refine ⟨B,x,fun s h => v _ ?_⟩
    have sum : ∑ i, g i*(L (i::s)-p*B (i::s))∈J :=
      J.sum_mem (fun i _ => J.mul_mem_left _ (f' _ (by simp [h])))
    have val : (∑ i, g i*(L (i::s)-p*B (i::s))) =
        down g (wedge b T) s-down g (down g H) s-p*down g B s := by
      simp only [L,down,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
      exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)
    rw [val,r.square g c e,sub_zero] at sum
    convert J.add_mem (aux s h) sum using 1
    ring


theorem syzygies (c : R) (e : c+c=1) (a : Chain g ⊥ (Fintype.card ι))
    (x : ι → R) (h : ∑ i,g i*x i=0) :
    ∃ B : ι → ι → R, (∀ i j,B i j= -B j i) ∧ ∀ i,x i=∑ j,g j*B i j := by
  let T : List ι → R := fun l => match l with | [i] => x i | _ => 0
  have l (u : List ι) (i j : ι) (v : List ι) : T (u++i::j::v)=0 := by
    cases u with
    | nil => rfl
    | cons k u => cases u <;> rfl
  have t : Alt T := by intro u i j v; rw [l,l,neg_zero]
  have z : ∀ s : List ι, s.length+1=1 → down g T s∈(⊥ : Ideal R) := by
    intro s b
    obtain rfl : s=[] := List.length_eq_zero_iff.mp (by omega)
    exact h
  obtain ⟨B,v,b⟩ := exact_array c e t a (by omega : Fintype.card ι < 1+Fintype.card ι) z
  exact ⟨fun i j => B [j,i],fun i j => v [] j i [],fun i =>
    sub_eq_zero.mp (show _=0 from b [i] rfl)⟩

end Koszul


end Pole

end SP03.Series.Gauge.Plane
end

