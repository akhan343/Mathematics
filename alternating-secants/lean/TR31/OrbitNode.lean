module
public import TR31.BinaryShape
public import TR31.OrbitCut
public import TR31.TransferStandard

/-! # Specification of a coordinate orbit list, with multiplicities -/
@[expose] public section
namespace TR31
open Module

structure Node where
  a : ℕ
  n : ℕ
  t : ℕ
  s : ℕ
  b : ℕ
  f : ℕ
  extra : List (List ℕ × ℕ)
  deriving DecidableEq, Repr

namespace Node

def full (a : ℕ) := 2^a - 1

def tangent (a n : ℕ) :=
  full a :: (List.range (n-a)).flatMap (fun j =>
    (List.range a).reverse.map (fun i => (full a ^^^ 2^i) ||| 2^(a+j)))

def stars (a n : ℕ) :=
  (List.range (n-a+1)).map (fun j => full (a-1) ||| 2^(a-1+j))

def faces (a n : ℕ) := (Binary.complement n (stars (n-a) n)).reverse

def pair (a n : ℕ) :=
  full a :: (List.range (n-a)).flatMap (fun j =>
    [full (a-1) ||| 2^(a+j),full (a-2) ||| 2^(a-1) ||| 2^(a+j)])

def copair (a n : ℕ) := (Binary.complement n (pair (n-a) n)).reverse

abbrev Runs := List (List ℕ × ℕ)

def expand (gs : Runs) := gs.flatMap (fun (g,k) => List.replicate k g)

def shapes (u : Node) :=
  List.replicate u.t (tangent u.a u.n) ++ List.replicate u.s (stars u.a u.n) ++
  List.replicate u.b (faces u.a u.n) ++ List.replicate u.f [full u.a] ++ expand u.extra

def sizes (u : Node) : List (ℕ × ℕ) :=
  [(u.a*(u.n-u.a)+1,u.t),(u.n-u.a+1,u.s),(u.a+1,u.b),(1,u.f)] ++
  u.extra.map (fun (g,k) => (g.length,k))

def weight (u : Node) : ℕ := ((u.sizes).map (fun (d,k) => d*k)).sum

def Valid (u : Node) : Prop :=
  0 < u.a ∧ u.a < u.n ∧ ∀ gk ∈ u.extra,
    Binary.Valid u.a u.n gk.1 ∧ gk.1.Nodup

def complement (u : Node) : Node :=
  ⟨u.n-u.a,u.n,u.t,u.b,u.s,u.f,
    u.extra.map (fun (g,k) => ((Binary.complement u.n g).reverse,k))⟩

noncomputable section
def spaces (u : Node) := u.shapes.map (Binary.masks u.a u.n)
def lower (u : Node) (r : ℕ) : Prop :=
  Orbit.Good (fun i : Fin u.shapes.length => Binary.masks u.a u.n (u.shapes.get i)) r
def Independent (u : Node) : Prop := u.lower u.weight

lemma lower.mono {u v : Node} {r : ℕ} (hu : u.lower r)
    (ha : u.a=v.a) (hn : u.n=v.n)
    (hsub : ∃ f : Fin u.shapes.length → Fin v.shapes.length, Function.Injective f ∧
      ∀ i, u.shapes.get i ⊆ v.shapes.get (f i)) :
    v.lower r := by
  classical
  obtain ⟨f,hf,hs⟩ := hsub
  unfold lower at hu ⊢
  rw [ha,hn] at hu
  obtain ⟨g,hg⟩ := hu
  let G : Fin v.shapes.length → Orbit.Auto v.n :=
    Function.extend f g (fun _ => LinearEquiv.refl ℂ (Transfer.V v.n))
  refine ⟨G,hg.trans (Submodule.finrank_mono (iSup_le ?_))⟩
  intro i
  apply le_iSup_of_le (f i)
  have h : G (f i) = g i := hf.extend_apply _ _ _
  rw [h]
  apply Submodule.map_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,I,hI,rfl⟩
  exact Binary.mem_masks (hs i hx) hI

end
end Node
end TR31
