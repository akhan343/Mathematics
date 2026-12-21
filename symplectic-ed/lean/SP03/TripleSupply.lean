module
public import SP03.DenseAction
public import SP03.MatchingSurplus

/-! The 320 regular triples and the increase in the rank-three bound. -/
@[expose] public section
noncomputable section
namespace SP03.Triple
open Matrix PrimeLift PrimeFiber Matching

abbrev Label := Mask × Mask × Mask × Fin 4
def Broad (X : ComplexMat 3) := ∀ j : Fin 2, hit X 0 j.succ
def Double (X : ComplexMat 3) := X first (top 0)≠0 ∧ X first (bot 0)≠0
theorem single {X : ComplexMat 3} (h : Plain X) (b u v : Mask) : ¬ Double (image b u v X) := by
  intro w
  have z := row b u v X (bot 0)
  rw [(h 0).2.1,zero_mul] at z
  change image b u v X first (if b 0 then top 0 else bot 0) = 0 at z
  split at z
  · exact w.1 z
  · exact w.2 z

theorem supply256 {d : D} (a : AlgebraicIndependent ℚ d) :
    ∃ Z : Fin 256 → ComplexMat 3, Function.Injective Z ∧ ∀ i, Good d (Z i) ∧ Broad (Z i) ∧ ¬ Double (Z i) := by
  let T := {x : D // AlgebraicIndependent ℚ x}
  choose X inj h using fun x : T => four x.property
  let k (b u v) : T := ⟨request b u v d,requested a b u v⟩
  let A : Label → ComplexMat 3 :=
    fun (b,u,v,i) => image b u v (X (k b u v) i)
  have yes : Function.Injective A := by
    rintro ⟨b,u,v,i⟩ ⟨c,w,z,j⟩ e
    change image b u v (X (k b u v) i) = image c w z (X (k c w z) j) at e
    have s := (h (k b u v) i).2
    have t := (h (k c w z) j).2
    obtain rfl := same_turn s t e
    have r : k b u v=k b w z := Subtype.ext (same_request b d (same_ratio s t e))
    rw [← r] at e
    have a₁ := congrArg (fun Y => Y first first) e
    simp only [centre] at a₁
    obtain rfl := inj _ a₁
    obtain ⟨rfl,rfl⟩ := same_signs s e
    rfl
  have z (i : Label) : Good d (A i) ∧ Broad (A i) ∧ ¬ Double (A i) := by
    rcases i with ⟨b,u,v,j⟩
    obtain ⟨f,c⟩ := h (k b u v) j
    exact ⟨preserve (rot_rigid b u) (rot_rigid b v) (return_diag b u v d) f,hit_all c b u v,single c b u v⟩
  let e : Label ≃ Fin 256 := Fintype.equivFinOfCardEq (by simp [Label,Mask])
  exact ⟨A ∘ e.symm,yes.comp e.symm.injective,fun i => z _⟩

namespace Dense
abbrev Index := Bool × Mask × Mask × Bool
theorem supply64_marked {d : D} (a : AlgebraicIndependent ℚ d) :
    ∃ Z : Fin 64 → ComplexMat 3, Function.Injective Z ∧
      ∀ i, Good d (Z i) ∧ Broad (Z i) ∧ Double (Z i) ∧
        Z i first (top 0)^2 = Z i (top 0) first ^ 2 := by
  let T := {x : D // AlgebraicIndependent ℚ x}
  choose X h using fun (x : T) (t : Bool) => pair x.property t
  let k (u v) : T := ⟨request off u v d,requested a off u v⟩
  let A : Index → ComplexMat 3 :=
    fun (t,u,v,i) => move u v (X (k u v) t i)
  have yes : Function.Injective A := by
    rintro ⟨t,u,v,i⟩ ⟨s,w,z,j⟩ e
    change move u v (X (k u v) t i) = move w z (X (k w z) s j) at e
    obtain ⟨r,rfl⟩ := same ((h (k u v) t).2.2 i).2 ((h (k w z) s).2.2 j).2 e
    have q : k u v=k w z := Subtype.ext (same_request off d r)
    rw [← q] at e
    obtain ⟨rfl,rfl,rfl⟩ := unique (h (k u v) t) e
    rfl
  have z (i : Index) : Good d (A i) ∧ Broad (A i) ∧ Double (A i) ∧
      A i first (top 0)^2 = A i (top 0) first ^ 2 := by
    rcases i with ⟨t,u,v,j⟩
    obtain ⟨f,c⟩ := (h (k u v) t).2.2 j
    refine ⟨preserve (rot_rigid off u) (rot_rigid off v) (return_diag off u v d) f,
      fun l => .inl (topnz u v c l),⟨topnz u v c 0,botnz u v c⟩,?_⟩
    change move u v _ first (top 0) ^ 2 = move u v _ (top 0) first ^ 2
    rw [top_ratio u v c,mul_pow,relative,mul_pow,pow_two (signAt _ _),
      pow_two (signAt _ _),sign_sq,sign_sq,one_mul,one_mul]
  let e : Index ≃ Fin 64 := Fintype.equivFinOfCardEq (by simp [Index,Mask])
  exact ⟨A ∘ e.symm,yes.comp e.symm.injective,fun i => z _⟩
theorem supply64 {d : D} (a : AlgebraicIndependent ℚ d) :
    ∃ Z : Fin 64 → ComplexMat 3, Function.Injective Z ∧
      ∀ i, Good d (Z i) ∧ Broad (Z i) ∧ Double (Z i) := by
  obtain ⟨Z,z,h⟩ := supply64_marked a
  exact ⟨Z,z,fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1⟩⟩
end Dense

theorem supply {d : D} (a : AlgebraicIndependent ℚ d) :
    ∃ Z : Fin 320 → ComplexMat 3, Function.Injective Z ∧ ∀ i, Good d (Z i) ∧ Broad (Z i) := by
  obtain ⟨X,x,h⟩ := supply256 a
  obtain ⟨Y,y,g⟩ := Dense.supply64 a
  have e (i j) : X i ≠ Y j := by
    intro b
    apply (h i).2.2
    rw [b]
    exact (g j).2.2
  let v : Fin 256 ⊕ Fin 64 ≃ Fin 320 := finSumFinEquiv
  refine ⟨Sum.elim X Y ∘ v.symm,(disjoint_sum x y e).comp v.symm.injective,fun i => ?_⟩
  unfold Function.comp
  rcases v.symm i with i|i
  · exact ⟨(h i).1,(h i).2.1⟩
  · exact ⟨(g i).1,(g i).2.1⟩

theorem wide : offered 1 3 320 Broad := by
  intro d a
  obtain ⟨X,i,h⟩ := supply a
  exact ⟨X,i,fun j => ⟨(h j).1,⟨0,1,by decide,by decide,(h j).2 0⟩,(h j).2⟩⟩

theorem two_hits {m : ℕ} {X : ComplexMat m} {i j k : Fin m} {n : ℕ} (e : i.val=0)
    (p : j.val≠0) (q : k.val≠0) (l : j ≠ k) (a : hit X i j) (b : hit X i k) (t : tag n X) :
    False := l (Fin.ext (((t _ _ e p).mp a).trans ((t _ _ e q).mp b).symm))

theorem three_cross : bridges 1 3 384 := by
  refine forget (combine (away (m:=1) 1 1 (by decide) (by decide)) wide ?_)
  rintro X ⟨i,t⟩ g
  exact two_hits (i:=0) rfl (by decide) (by decide) (by decide) (g 0) (g 1) t

theorem count_bridges {n b : ℕ} (h : bridges 1 (1+(n+1)) b) :
    4 * edDegree (n+1) + b ≤ edDegree (1+(n+1)) := by
  obtain ⟨d,a,_,_⟩ := independent_on_open (P:=fun _ : Idx (1+(n+1)) → ℂ => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  obtain ⟨X,x,g⟩ := h d a
  have l (i) := (g i).1
  simp only [Good,diag_split (m:=1) (n:=n+1)] at l
  simpa only [Fintype.card_fin,rank_one_degree] using extra_blocks _ _ X x (fun i => (l i).1)
    (fun i => (l i).2) (fun i => crosses_of_across (g i).2.1)

theorem rank_three : 480 ≤ edDegree 3 := by
  have b := count_bridges (n:=1) three_cross
  rw [show 1+1=2 by decide,rank_two_degree] at b
  exact b

end SP03.Triple
