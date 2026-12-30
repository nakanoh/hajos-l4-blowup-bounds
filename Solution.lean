module

public import Theorems

/-! SELF-CONTAINED / EXPLICIT. Theorem B for thick clique blowups. -/
@[expose] public section

open SimpleGraph

namespace HajosL4

/-- Parameters of a counterexample, ordered coordinatewise. -/
def counterexamples : Set (ℕ × ℕ) :=
  {p | ∃ (B V : Type) (_ : Fintype B) (_ : Fintype V) (F : SimpleGraph B) (b : V → B),
    Thick b ∧ Fintype.card V = p.2 ∧ (p.1 : ℕ∞) ≤ (blowup F b).chromaticNumber ∧
      ¬ TK (blowup F b) p.1}

/-- The two thresholds for any clique blowup whose fibres have size at least two. -/
theorem five_six {V B : Type} [Fintype V] [Fintype B] (F : SimpleGraph B)
    (b : V → B) (ht : Thick b) (k : ℕ) (hk : k = 5 ∨ k = 6)
    (hc : (k : ℕ∞) ≤ (blowup F b).chromaticNumber) :
    HajosConjecture.ContainsSubdivision (completeGraph (Fin k)) (blowup F b) := by
  exact throughSix F b ht k (by omega) hc

/-- Simultaneous lower bounds, with no restriction on the threshold. -/
theorem lower_bounds {V B : Type} [Fintype V] [Fintype B]
    (F : SimpleGraph B) (b : V → B) (ht : Thick b) (k : ℕ)
    (hc : (k : ℕ∞) ≤ (blowup F b).chromaticNumber)
    (fail : ¬ TK (blowup F b) k) : 7 ≤ k ∧ 13 ≤ Fintype.card V :=
  extremalBounds F b ht k hc fail

/-- The weighted pentagon on Fin 13 attains both bounds. -/
theorem catlin_thirteen :
    Thick Catlin.bag ∧ Catlin.graph.chromaticNumber = ((7 : ℕ) : ℕ∞) ∧
    ¬ TK Catlin.graph 7 :=
  ⟨Catlin.thick, Catlin.chi, Catlin.no_tk7⟩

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
