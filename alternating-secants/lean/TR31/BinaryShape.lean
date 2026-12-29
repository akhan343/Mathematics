module
public import TR31.BinaryLeaf
public import TR31.Orbit

/-! # The meaning of a coordinate shape in an orbit tree -/
@[expose] public section
namespace TR31.Binary

def complement (n : ℕ) (g : List ℕ) := g.map (fun x => (2^n-1) ^^^ x)

def Valid (p n : ℕ) (g : List ℕ) : Prop :=
  ∀ x ∈ g, x < 2^n ∧ (support n x).card = p

noncomputable section
open Module exteriorPower

def wedgeBasis (p n : ℕ) := (Pi.basisFun ℂ (Fin n)).exteriorPower p

def masks (p n : ℕ) (g : List ℕ) : Orbit.Space p n :=
  Submodule.span ℂ {v | ∃ x ∈ g, ∃ I : Rows p n, I.val = support n x ∧ wedgeBasis p n I = v}

lemma mem_masks {p n x : ℕ} {g : List ℕ} (hx : x ∈ g) {I : Rows p n}
    (hI : I.val = support n x) : wedgeBasis p n I ∈ masks p n g :=
  Submodule.subset_span ⟨x,hx,I,hI,rfl⟩

end
end TR31.Binary
