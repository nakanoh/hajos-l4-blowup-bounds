module

public import Core
public import Small
public import Catlin

/-! Theorem B. The two lower bounds have a common extremal witness. -/
@[expose] public section

open SimpleGraph

namespace HajosL4

theorem throughSix {V B : Type} [Fintype V] [Fintype B]
    (F : SimpleGraph B) (b : V → B) (ht : Thick b)
    (k : ℕ) (hk : k ≤ 6) (hc : (k : ℕ∞) ≤ (blowup F b).chromaticNumber) :
    TK (blowup F b) k := by
  by_cases h : k = 6
  · subst k; exact atSix F b ht hc
  exact throughFive F b ht k (by omega) hc

theorem extremalBounds {V B : Type} [Fintype V] [Fintype B]
    (F : SimpleGraph B) (b : V → B) (ht : Thick b)
    (k : ℕ) (hc : (k : ℕ∞) ≤ (blowup F b).chromaticNumber)
    (fail : ¬ TK (blowup F b) k) : 7 ≤ k ∧ 13 ≤ Fintype.card V := by
  have h : 7 ≤ k := by
    by_contra! hn
    exact fail (throughSix F b ht k (by omega) hc)
  refine ⟨h,?_⟩
  by_contra! hn
  exact fail (smallSeven F b ht (by omega) k h hc)

end HajosL4
