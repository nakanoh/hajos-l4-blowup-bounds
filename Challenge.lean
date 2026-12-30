module

/- SELF-CONTAINED / EXPLICIT. Theorem B, specification only. -/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Paths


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

namespace Catlin
open HajosL4

/-- Cyclic order of bags with sizes 3, 2, 3, 2, 3. -/
def bag (v : Fin 13) : Fin 5 :=
  if v.val < 3 then 0 else if v.val < 5 then 1 else if v.val < 8 then 2
  else if v.val < 10 then 3 else 4

def cycle : SimpleGraph (Fin 5) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val = 0 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

def graph := blowup cycle bag

end Catlin

namespace HajosL4

/-- Parameters of a counterexample, ordered coordinatewise. -/
def counterexamples : Set (ℕ × ℕ) :=
  {p | ∃ (B V : Type) (_ : Fintype B) (_ : Fintype V) (F : SimpleGraph B) (b : V → B),
    Thick b ∧ Fintype.card V = p.2 ∧ (p.1 : ℕ∞) ≤ (blowup F b).chromaticNumber ∧
      ¬ TK (blowup F b) p.1}

/- These two specification declarations only name the obligations of
the Challenge. Solution has no import of this module and proves both
obligations from the graph definitions. -/
namespace Specification
axiom lower {V B : Type} [Fintype V] [Fintype B]
    (F : SimpleGraph B) (b : V → B) (ht : Thick b) (k : ℕ)
    (hc : (k : ℕ∞) ≤ (blowup F b).chromaticNumber)
    (fail : ¬ TK (blowup F b) k) : 7 ≤ k ∧ 13 ≤ Fintype.card V

axiom attained : Thick Catlin.bag ∧ Catlin.graph.chromaticNumber = ((7 : ℕ) : ℕ∞) ∧
    ¬ TK Catlin.graph 7
end Specification

/-- The two thresholds for any clique blowup whose fibres have size at least two. -/
theorem five_six {V B : Type} [Fintype V] [Fintype B] (F : SimpleGraph B)
    (b : V → B) (ht : Thick b) (k : ℕ) (hk : k = 5 ∨ k = 6)
    (hc : (k : ℕ∞) ≤ (blowup F b).chromaticNumber) :
    HajosConjecture.ContainsSubdivision (completeGraph (Fin k)) (blowup F b) := by
  by_contra fail
  have := (Specification.lower F b ht k hc fail).1
  omega

/-- Simultaneous lower bounds, with no restriction on the threshold. -/
theorem lower_bounds {V B : Type} [Fintype V] [Fintype B]
    (F : SimpleGraph B) (b : V → B) (ht : Thick b) (k : ℕ)
    (hc : (k : ℕ∞) ≤ (blowup F b).chromaticNumber)
    (fail : ¬ TK (blowup F b) k) : 7 ≤ k ∧ 13 ≤ Fintype.card V :=
  Specification.lower F b ht k hc fail

/-- The weighted pentagon on Fin 13 attains both bounds. -/
theorem catlin_thirteen :
    Thick Catlin.bag ∧ Catlin.graph.chromaticNumber = ((7 : ℕ) : ℕ∞) ∧
    ¬ TK Catlin.graph 7 :=
  Specification.attained

/-- The least element under the product order on threshold and order. -/
theorem least_pair : IsLeast counterexamples (7, 13) := by
  constructor
  · obtain ⟨ht, chi, no⟩ := catlin_thirteen
    exact ⟨Fin 5, Fin 13, inferInstance, inferInstance, Catlin.cycle, Catlin.bag, ht,
      Fintype.card_fin 13, chi.ge, no⟩
  · rintro ⟨k,n⟩ ⟨B,V,iB,iV,F,b,ht,hn,hc,no⟩
    obtain ⟨hk,hv⟩ := lower_bounds F b ht k hc no
    exact ⟨hk,hv.trans hn.le⟩

end HajosL4
