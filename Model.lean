module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Tactic.FinCases

/- Subdivision definitions reproduced from HajosConjecture.lean.
Copyright 2026 The Formal Conjectures Authors. Apache-2.0.
Modified imports and namespace boundaries. -/

@[expose] public section

open SimpleGraph

namespace HajosConjecture

variable {V W : Type*}

/-- A **subdivision model** of `H` in `G`: an injective map `f` of the vertices of `H` to
*branch vertices* of `G`, together with, for each edge `w w'` of `H`, a path in `G` from
`f w` to `f w'` whose internal vertices avoid all branch vertices and are disjoint from the
internal vertices of the paths of all other edges. -/
structure IsSubdivisionModel (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V)
    (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')) : Prop where
  injective : Function.Injective f
  isPath : ∀ w w' h, (P w w' h).IsPath
  internal_avoid : ∀ w w' h x, x ∈ (P w w' h).support.tail.dropLast → x ∉ Set.range f
  internal_disjoint : ∀ w₁ w₁' h₁ w₂ w₂' h₂, s(w₁, w₁') ≠ s(w₂, w₂') →
    ∀ x, x ∈ (P w₁ w₁' h₁).support.tail.dropLast → x ∉ (P w₂ w₂' h₂).support.tail.dropLast

/-- `G` contains a **subdivision** of `H` (i.e. `H` is a topological minor of `G`). -/
def ContainsSubdivision (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (f : W → V) (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')), IsSubdivisionModel H G f P

end HajosConjecture

namespace HajosL4

open HajosConjecture

/-- The fibres of b are cliques. Base edges join every pair of their vertices. -/
def blowup {V B : Type} (F : SimpleGraph B) (b : V → B) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (b x = b y ∨ F.Adj (b x) (b y))
  symm := by
    constructor
    rintro x y ⟨h, e | e⟩
    · exact ⟨h.symm, Or.inl e.symm⟩
    · exact ⟨h.symm, Or.inr e.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Thick {V B : Type} (b : V → B) : Prop :=
  ∀ i, ∃ x y, b x = i ∧ b y = i ∧ x ≠ y

abbrev TK {V : Type} (G : SimpleGraph V) (k : ℕ) :=
  ContainsSubdivision (completeGraph (Fin k)) G

end HajosL4
