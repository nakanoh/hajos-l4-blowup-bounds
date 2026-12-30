module

public import Routing

/-!
## A finite vertex version of Menger's theorem

The induction parameter is the set of permitted directed arcs. If deleting
one arc lowers the minimum cut, join two smaller linkages along the cut
vertices and the deleted arc. The ambient graph for walks stays fixed.
-/
@[expose] public section

namespace HajosL4.Flow
open SimpleGraph Finset
open scoped Classical
variable {B : Type} {G : SimpleGraph B} {S A D T : Finset B}
    {E : Finset (B × B)} {k : ℕ}

def Through (G : SimpleGraph B) (R : Finset B) (x y : B) :=
  ∃ hx : x ∈ R, ∃ hy : y ∈ R,
    (G.induce (R : Set B)).Reachable ⟨x,hx⟩ ⟨y,hy⟩

theorem Through.mono {R R' : Finset B} {a d : B} (h : Through G R a d)
    (sub : R ⊆ R') : Through G R' a d := by
  obtain ⟨ha,hd,r⟩ := h
  let g : G.induce (R : Set B) →g G.induce (R' : Set B) :=
    ⟨fun z => ⟨z.val,sub z.property⟩, fun e => e⟩
  exact ⟨sub ha,sub hd,r.map g⟩

theorem Through.route {R : Finset B} {a d : B} (h : Through G R a d) :
    Route G a d (· ∈ R) := by
  obtain ⟨_,_,r⟩ := h
  obtain ⟨p,hp⟩ := r.exists_isPath
  let g : G.induce (R : Set B) →g G := ⟨Subtype.val, fun e => e⟩
  refine ⟨p.map g, hp.map Subtype.val_injective, ?_⟩
  intro z hz
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨w,_,rfl⟩ := hz
  exact .inr (.inr w.property)

def Linked (G : SimpleGraph B) (S A D : Finset B) (k : ℕ) :=
  ∃ R : Fin k → Finset B, (∀ i, R i ⊆ S) ∧
    (∀ i j z, z ∈ R i → z ∈ R j → i = j) ∧
    ∀ i, ∃ a ∈ A, ∃ d ∈ D, Through G (R i) a d

def Safe (E : Finset (B × B)) (S A D : Finset B) (k : ℕ) :=
  ∀ T : Finset B, T ⊆ S → ∀ P : B → Prop,
    (∀ a ∈ A, a ∉ T → P a) →
    (∀ d ∈ D, d ∉ T → ¬ P d) →
    (∀ a ∈ S, ∀ d ∈ S, (a,d) ∈ E → a ∉ T → d ∉ T → P a → ¬ P d → False) →
    k ≤ T.card
end HajosL4.Flow
