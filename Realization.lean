module

public import Marked
public import Routing

/-!
## Realizing the completed bonds

Each edge of a recursively obtained piece is routed in the original graph.
The two pieces from a split are realized separately. When the two separator
vertices are nonadjacent, only the discarded side and the old edge interiors
unused by the retained side may be spent on the new route.
-/

@[expose] public section
open SimpleGraph
open scoped Classical

namespace HajosL4.Marked
variable {B : Type} {F J : SimpleGraph B} {S A D : Finset B}

/-- The region reserved for one unoriented edge cannot meet the region
of a different edge or any current vertex. -/
structure Realization (F J : SimpleGraph B) (S : Finset B) where
  region : B → B → B → Prop
  route : ∀ x ∈ S, ∀ y ∈ S, J.Adj x y → Route F x y (region x y)
  avoid : ∀ x y z, region x y z → z ∉ S
  apart : ∀ x y u v z, region x y z → region u v z → s(x,y) = s(u,v)

private theorem pair_eq {T : Finset B} (ht : T.card ≤ 2) {x y : B}
    (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) : T = {x,y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  · simpa [hne] using ht

theorem Minimum.swap (h : Minimum J S A D) : Minimum J S D A := by
  rw [Minimum, Finset.inter_comm D A]
  refine ⟨⟨h.1.right, h.1.left, ?_, ?_, ?_⟩, h.2⟩
  · rw [Finset.union_comm, h.1.union]
  · rw [Finset.inter_comm]; exact h.1.small
  exact fun x hx y hy e => (h.1.edge x hx y hy e).symm

/-- A split of the discarded side separating its two boundary vertices
would induce a separation of order at most one in the unsplit graph. -/
private theorem smaller (h : Minimum J S A D) {x y z : B} (hne : x ≠ y)
    (eq : A ∩ D = {x,y}) (iz : z ∈ D) (oz : z ∉ A)
    (P : B → Prop) (_px : P x) (py : ¬ P y) (pz : P z)
    (step : ∀ a ∈ D, ∀ d ∈ D, J.Adj a d → P a → P d) : False := by
  let L := D.filter P
  let R := A ∪ D.filter (fun v => ¬ P v)
  have iy : y ∈ D := (Finset.mem_inter.mp
    (show y ∈ A ∩ D by rw [eq]; simp)).2
  have ls : L ⊂ S := by
    refine ⟨(Finset.filter_subset _ D).trans h.1.right.1, fun hs => ?_⟩
    exact py (Finset.mem_filter.mp (hs (h.1.right.1 iy))).2
  have rs : R ⊂ S := by
    refine ⟨Finset.union_subset h.1.left.1 ((Finset.filter_subset _ D).trans h.1.right.1),
      fun hs => ?_⟩
    exact (Finset.mem_filter.mp ((Finset.mem_union.mp (hs (h.1.right.1 iz))).resolve_left oz)).2 pz
  have un : L ∪ R = S := by
    rw [← h.1.union]
    ext i
    simp only [L,R,Finset.mem_union,Finset.mem_filter]
    grind
  have one : (L ∩ R).card ≤ 1 := by
    suffices sub : L ∩ R ⊆ ({x} : Finset B) by
      simpa using Finset.card_le_card sub
    intro i hi
    obtain ⟨il,ir⟩ := Finset.mem_inter.mp hi
    obtain ⟨id',pi⟩ := Finset.mem_filter.mp il
    have ia : i ∈ A := (Finset.mem_union.mp ir).resolve_right
      (fun hp => (Finset.mem_filter.mp hp).2 pi)
    have im := Finset.mem_inter.mpr ⟨ia,id'⟩
    rw [eq, Finset.mem_insert, Finset.mem_singleton] at im
    exact Finset.mem_singleton.mpr (im.resolve_right fun e => py (e ▸ pi))
  have cut : Cut J S L R := by
    refine ⟨ls,rs,un,by omega,?_⟩
    intro a ha d hd e
    rcases h.1.edge a ha d hd e with ⟨ia,id'⟩ | ⟨ia,id'⟩
    · exact .inr ⟨Finset.mem_union_left _ ia, Finset.mem_union_left _ id'⟩
    by_cases p : P a
    · exact .inl ⟨Finset.mem_filter.mpr ⟨ia,p⟩, Finset.mem_filter.mpr ⟨id',step a ia d id' e p⟩⟩
    exact .inr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ia,p⟩),
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨id',mt (step d id' a ia e.symm) p⟩)⟩
  have impossible := (h.2 L R cut).trans one
  simp [eq,hne] at impossible

private theorem force (h : Minimum J S A D) {x y : B} (hne : x ≠ y)
    (eq : A ∩ D = {x,y}) (P : B → Prop) (px : P x)
    (step : ∀ a ∈ D, ∀ d ∈ D, J.Adj a d → P a → P d) : P y := by
  by_contra py
  have ex : ∃ z ∈ D, z ∉ A := by
    by_contra! he
    apply h.1.left.2
    rw [← h.1.union]
    exact Finset.union_subset (Finset.Subset.refl _) (fun {v} => he v)
  obtain ⟨z,iz,oz⟩ := ex
  by_cases pz : P z
  · exact smaller h hne eq iz oz P px py pz step
  have er : A ∩ D = {y,x} := eq.trans (Finset.pair_comm _ _)
  exact smaller h hne.symm er iz oz (fun v => ¬ P v) py (fun n => n px) pz
    (fun a ia d id' e => mt (step d id' a ia e.symm))

namespace Realization

/-- Vertices discarded at this step or left free by the retained routes. -/
def Free (r : Realization F J S) (A : Finset B) (z : B) : Prop :=
  z ∉ A ∧ ∀ a ∈ A, ∀ d ∈ A, ¬ r.region a d z

/-- The new bond may be routed without touching retained vertices or
retained edge interiors. The component of x in the allowed region must
contain y, by minimality of the original cut. -/
theorem fresh (r : Realization F J S) (h : Minimum J S A D) {x y : B}
    (xy : x ≠ y) (ix : x ∈ A ∩ D) (iy : y ∈ A ∩ D) (no : ¬ J.Adj x y) :
    Route F x y (r.Free A) := by
  have eq := pair_eq h.1.small ix iy xy
  let T : Set B := {z | z = x ∨ z = y ∨ r.Free A z}
  have included (z : B) (iz : z ∈ D) : z ∈ T := by
    by_cases za : z ∈ A
    · have m := Finset.mem_inter.mpr ⟨za,iz⟩
      rw [eq, Finset.mem_insert, Finset.mem_singleton] at m
      exact m.imp id Or.inl
    exact Or.inr (Or.inr ⟨za, fun a _ d _ hz => r.avoid a d z hz (h.1.right.1 iz)⟩)
  have interior (a : B) (ia : a ∈ D) (d : B) (id' : d ∈ D) (e : J.Adj a d)
      (z : B) (hz : r.region a d z) : z ∈ T := by
    refine Or.inr (Or.inr ⟨fun ha => r.avoid a d z hz (h.1.left.1 ha), ?_⟩)
    intro u iu v iv hh
    have pair := r.apart a d u v z hz hh
    have ma : a ∈ A ∩ D := Finset.mem_inter.mpr ⟨by
      rcases Sym2.eq_iff.mp pair with p | p <;> grind, ia⟩
    have md : d ∈ A ∩ D := Finset.mem_inter.mpr ⟨by
      rcases Sym2.eq_iff.mp pair with p | p <;> grind, id'⟩
    rw [eq, Finset.mem_insert, Finset.mem_singleton] at ma md
    have ne := e.ne
    have re := e.symm
    grind
  let sx : T := ⟨x, Or.inl rfl⟩
  let sy : T := ⟨y, Or.inr (Or.inl rfl)⟩
  let P (a : B) := ∃ ha : a ∈ T, (F.induce T).Reachable sx ⟨a,ha⟩
  have step : ∀ a ∈ D, ∀ d ∈ D, J.Adj a d → P a → P d := by
    rintro a ia d id' e ⟨ha,ra⟩
    obtain ⟨p,_,hs⟩ := r.route a (h.1.right.1 ia) d (h.1.right.1 id') e
    have sub (z) (hz : z ∈ p.support) : z ∈ T := by
      rcases hs z hz with rfl | rfl | m
      · exact ha
      · exact included _ id'
      exact interior a ia d id' e z m
    exact ⟨included d id',ra.trans (p.induce T sub).reachable⟩
  have rr : (F.induce T).Reachable sx sy :=
    (force h xy eq P ⟨sx.property,.rfl⟩ step).choose_spec
  obtain ⟨p,hp⟩ := rr.exists_isPath
  let g : F.induce T →g F := (Embedding.induce T).toHom
  refine ⟨p.map g, hp.map Subtype.val_injective, ?_⟩
  intro z hz
  change z ∈ (p.map g).support at hz
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨w,_,rfl⟩ := hz
  exact w.property

/-- A step of the marked decomposition preserves the subdivision invariant. -/
theorem restrict (r : Realization F J S) (h : Minimum J S A D) :
    Nonempty (Realization F (bond J (A ∩ D)) A) := by
  let R (x y z : B) :=
    (x ∈ A ∧ y ∈ A ∧ r.region x y z) ∨
    (x ∈ A ∩ D ∧ y ∈ A ∩ D ∧ x ≠ y ∧ r.Free A z)
  refine ⟨⟨R, ?_, ?_, ?_⟩⟩
  · intro x ax y ay e
    by_cases old : J.Adj x y
    · obtain ⟨p,hp,hs⟩ := r.route x (h.1.left.1 ax) y (h.1.left.1 ay) old
      exact ⟨p,hp,fun z hz => (hs z hz).imp id (Or.imp id (fun q => .inl ⟨ax,ay,q⟩))⟩
    obtain ⟨xy,ix,iy⟩ := (show J.Adj x y ∨ _ from e).resolve_left old
    obtain ⟨p,hp,hs⟩ := r.fresh h xy ix iy old
    exact ⟨p,hp,fun z hz => (hs z hz).imp id (Or.imp id (fun q => .inr ⟨ix,iy,xy,q⟩))⟩
  · rintro x y z (⟨_,_,q⟩ | ⟨_,_,_,q⟩) m
    · exact r.avoid x y z q (h.1.left.1 m)
    exact q.1 m
  · rintro x y u v z (⟨ax,ay,q⟩ | ⟨ix,iy,xy,q⟩) (⟨au,av,t⟩ | ⟨iu,iv,uv,t⟩)
    · exact r.apart x y u v z q t
    · exact (t.2 x ax y ay q).elim
    · exact (q.2 u au v av t).elim
    · have eq := pair_eq h.1.small ix iy xy
      rw [eq, Finset.mem_insert, Finset.mem_singleton] at iu iv
      rw [Sym2.eq_iff]
      grind

end Realization

/-- Unconditional realization in the original base graph of each individual
piece obtained through minimum separations. -/
theorem Piece.realize [Fintype B] (piece : Piece F J S) : Nonempty (Realization F J S) := by
  induction piece with
  | root =>
    exact ⟨⟨fun _ _ _ => False, fun _ _ _ _ e => Route.direct e, by simp, by simp⟩⟩
  | left _ h ih => exact ih.some.restrict h
  | right _ h ih =>
    rw [Finset.inter_comm]
    exact ih.some.restrict h.swap

end HajosL4.Marked
