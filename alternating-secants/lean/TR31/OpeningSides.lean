module
public import TR31.OpeningJoin
public import TR31.NodeOrdinary

/-! # Putting trimmed groups back into their original spaces -/
@[expose] public section
noncomputable section
namespace TR31.Opening
open Orbit
open Transfer (V)
open Binary (masks)
open Node (Runs full)

variable {p n r A B C : ℕ}

private theorem translate {U X : Space p n} (h : Same U X) : ∃ g, U ≤ move g X := by
  obtain ⟨g,hg⟩ := h.symm
  exact ⟨_,hg.ge⟩

private theorem size (l : Runs) :
    (Node.expand l).length = (l.map Prod.snd).sum := by
  simp [Node.expand,List.length_flatMap]

private theorem expanded (l : Runs) (P : ℕ → Bool)
    (h : l.all (fun g => g.1.all P)) (i : Fin (Node.expand l).length) :
    ∀ x ∈ (Node.expand l).get i, P x := by
  obtain ⟨a,ha,hg⟩ := List.mem_flatMap.mp (show (Node.expand l).get i ∈ Node.expand l from
    List.get_mem _ i)
  rw [(List.mem_replicate.mp hg).2]
  exact List.all_eq_true.mp (List.all_eq_true.mp h _ ha)

private def dualize (n : ℕ) (l : Runs) : Runs :=
  l.map (fun (g,k) => ((Binary.complement n g).reverse,k))

private theorem size_dual (l : Runs) :
    (Node.expand (dualize n l)).length = (l.map Prod.snd).sum := by
  rw [size]
  simp [dualize,Function.comp_def]

private theorem expanded_dual (l : Runs) (P : ℕ → Bool)
    (h : l.all (fun g => g.1.all (fun x => P (full n ^^^ x))))
    (i : Fin (Node.expand (dualize n l)).length) :
    ∀ x ∈ (Node.expand (dualize n l)).get i, P x := by
  refine expanded _ _ ?_ _
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨⟨g,k⟩,hg,rfl⟩ := List.mem_map.mp ha
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
  exact List.all_eq_true.mp (List.all_eq_true.mp h _ hg) _ hy

private def listed (p n : ℕ) (L : List (List ℕ)) (r : ℕ) :=
  Good (fun i : Fin L.length => masks p n (L.get i)) r

theorem left_good {U : Node} {X : Space (p+1) n} {f : Fin (p+1) → Fin n}
    {v : Fin p → V n}
    (hf : Covers f (full (p+1))) (hu : LinearIndependent ℂ (axes n ∘ f))
    (hv : LinearIndependent ℂ v)
    (hX : ∀ g : List ℕ, (∀ x ∈ g, horizontal (p+1) x) → masks (p+1) n g ≤ X)
    (h : U.lower r) (ha : U.a=p+1) (hn : U.n=n) (hp : p+1<n)
    (hok : allow U A B C (horizontal (p+1)) (fun x => near x (full (p+1)))) :
    Good (three A B C (wedgeTangent ℂ (axes n ∘ f)) (Transfer.star v) X) r := by
  obtain ⟨a,m,t,s,b,z,l⟩ := U
  dsimp only at ha hn
  subst a m
  simp only [allow,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at hok
  obtain ⟨⟨ht,rfl,rfl,rfl⟩,he⟩ := hok
  change listed (p+1) n (Node.mk (p+1) n t s 0 0 l).shapes r at h
  simp only [Node.shapes,List.replicate_zero,List.append_nil] at h
  unfold listed at h
  apply included (translate (Node.as_tangent hu (by omega) hp)) (translate (Node.as_stars hv hp))
    ht _ (from_list h)
  rcases he with ⟨hw,hg⟩|⟨hw,hg⟩
  · exact Or.inl ⟨by rwa [size],fun i => hX _ (expanded l _ hg i)⟩
  · exact Or.inr ⟨by rwa [size],fun i => masks_near hf (by omega) (expanded l _ hg i)⟩

theorem right_good {U : Node} {Y : Space p n} {f : Fin p → Fin n}
    {v : Fin (p+1) → V n}
    (hf : Covers f (full n ^^^ full (n-p))) (hu : LinearIndependent ℂ (axes n ∘ f))
    (hv : LinearIndependent ℂ v)
    (hY : ∀ g : List ℕ, (∀ x ∈ g, vertical (p+1) x) → masks p n g ≤ Y)
    (h : U.complement.lower r) (ha : U.a=n-p) (hn : U.n=n) (hp : p<n) (hp' : 0 < p)
    (hok : allow U B A C (fun x => vertical (p+1) (full n ^^^ x))
      (fun x => near (full n ^^^ x) (full n ^^^ full (n-p)))) :
    Good (three B A C (wedgeTangent ℂ (axes n ∘ f)) (Transfer.faces v) Y) r := by
  obtain ⟨a,m,t,s,b,z,l⟩ := U
  dsimp only at ha hn
  subst a m
  simp only [allow,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at hok
  obtain ⟨⟨ht,rfl,rfl,rfl⟩,he⟩ := hok
  change listed (n-(n-p)) n (Node.mk (n-p) n t s 0 0 l).complement.shapes r at h
  simp only [Node.shapes,Node.complement,Nat.sub_sub_self hp.le,
    List.replicate_zero,List.append_nil] at h
  unfold listed at h
  apply included (translate (Node.as_tangent hu hp' hp)) (translate (Node.as_faces hv hp' hp))
    ht _ (from_list h)
  rcases he with ⟨hw,hg⟩|⟨hw,hg⟩
  · exact Or.inl ⟨(size_dual (n:=n) l).le.trans hw,
      fun i => hY _ (expanded_dual l (vertical (p+1)) hg i)⟩
  · exact Or.inr ⟨(Nat.add_le_add_left (size_dual (n:=n) l).le t).trans hw,
      fun i => masks_near hf hp' (expanded_dual l (fun x => near x (full n ^^^ full (n-p))) hg i)⟩

end TR31.Opening
