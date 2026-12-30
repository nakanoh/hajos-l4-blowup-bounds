module

public import Model
import Mathlib.Logic.Equiv.Fintype

/-!
## Gluing colorings along bags

All induced pieces are represented by finite sets of base vertices. A color
function is defined everywhere, but its properness is required only on the
piece. Thus no transport between different induced vertex types is needed.
-/

open SimpleGraph
open scoped Classical

namespace HajosL4

variable {V B : Type} [Fintype V]

private def Paint (F : SimpleGraph B) (b : V → B) (n : ℕ) (S : Finset B) : Prop :=
  ∃ c : V → Fin n, ∀ x y, b x ∈ S → b y ∈ S → (blowup F b).Adj x y → c x ≠ c y

/-- Permute the second palette to agree on the overlap, a subset of one bag. -/
private theorem paintJoin {F : SimpleGraph B} {b : V → B} {n : ℕ}
    {S A D : Finset B} (u : B)
    (left : Paint F b n A) (right : Paint F b n D)
    (overlap : ∀ i, i ∈ A → i ∈ D → i = u)
    (cover : ∀ i j, i ∈ S → j ∈ S → i = j ∨ F.Adj i j →
      (i ∈ A ∧ j ∈ A) ∨ (i ∈ D ∧ j ∈ D)) : Paint F b n S := by
  obtain ⟨a, ha⟩ := left
  obtain ⟨d, hd⟩ := right
  let X := {x : V // b x ∈ A ∧ b x ∈ D}
  have inj : ∀ {T : Finset B} (c : V → Fin n),
      (∀ x y, b x ∈ T → b y ∈ T → (blowup F b).Adj x y → c x ≠ c y) →
      (∀ x : X, b x.val ∈ T) → Function.Injective (fun x : X => c x.val) := by
    intro T c hc sub x y h
    apply Subtype.ext
    by_contra ne
    have eq := (overlap _ x.property.1 x.property.2).trans
      (overlap _ y.property.1 y.property.2).symm
    exact hc _ _ (sub x) (sub y) ⟨ne, .inl eq⟩ h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _
    (inj d hd (fun x => x.property.2)) (inj a ha (fun x => x.property.1))
  let c (x : V) := if b x ∈ A then a x else σ (d x)
  have l (x : V) (hx : b x ∈ A) : c x = a x := ite_eq_left hx
  have r (x : V) (hx : b x ∈ D) : c x = σ (d x) := by
    by_cases h : b x ∈ A
    · exact (l x h).trans (hσ ⟨x, h, hx⟩).symm
    · exact ite_eq_right h
  refine ⟨c, ?_⟩
  intro x y hx hy e
  rcases cover _ _ hx hy e.2 with ⟨ix, iy⟩ | ⟨ix, iy⟩
  · rw [l x ix, l y iy]
    exact ha _ _ ix iy e
  · rw [r x ix, r y iy]
    exact σ.injective.ne (hd _ _ ix iy e)

/-- An isolated bag or two adjacent bags form a clique. -/
private theorem paintClique (F : SimpleGraph B) (b : V → B) (k : ℕ) (hk : 2 ≤ k)
    (i j : B) (bound : Fintype.card {v // b v = i ∨ b v = j} < k)
    {S : Finset B} (sub : ∀ z ∈ S, z = i ∨ z = j) : Paint F b (k-1) S := by
  have h : Fintype.card {v // b v = i ∨ b v = j} ≤ Fintype.card (Fin (k-1)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  let c (x : V) := if hx : b x = i ∨ b x = j then f ⟨x, hx⟩ else ⟨0, by omega⟩
  refine ⟨c, ?_⟩
  intro x y hx hy e eq
  simp only [c, dite_eq_left (sub _ hx), dite_eq_left (sub _ hy)] at eq
  exact e.1 (congrArg Subtype.val (f.injective eq))

/-- A separation at `u` induced by two neighbours in different components
of the graph with `u` deleted. Reachability in the entire deletion suffices. -/
private theorem paintSplit {F : SimpleGraph B} {b : V → B} {n : ℕ}
    {S : Finset B} (ih : ∀ T ⊂ S, Paint F b n T)
    (u x y : B) (ix : x ∈ S) (iy : y ∈ S) (hx : x ≠ u) (hy : y ≠ u)
    (sep : ¬ (F.induce {v | v ≠ u}).Reachable ⟨x,hx⟩ ⟨y,hy⟩) :
    Paint F b n S := by
  let G := F.induce {v | v ≠ u}
  let P (v : B) := ∃ hv : v ≠ u, G.Reachable ⟨x,hx⟩ ⟨v,hv⟩
  have px : P x := ⟨hx, .rfl⟩
  have py : ¬ P y := fun ⟨_, h⟩ => sep h
  have step (i j : B) (p : P i) (hj : j ≠ u) (e : i = j ∨ F.Adj i j) : P j := by
    rcases e with rfl | e
    · exact p
    obtain ⟨hi, r⟩ := p
    have a : G.Adj ⟨i,hi⟩ ⟨j,hj⟩ := e
    exact ⟨hj, r.trans a.reachable⟩
  let A := S.filter fun i => i = u ∨ P i
  let D := S.filter fun i => ¬ P i
  have la : A ⊂ S := by
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    exact ((Finset.mem_filter.mp (h iy)).2).elim hy py
  have ld : D ⊂ S := by
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    exact (Finset.mem_filter.mp (h ix)).2 px
  refine paintJoin u (ih _ la) (ih _ ld) ?_ ?_
  · intro i hi hj
    exact (Finset.mem_filter.mp hi).2.resolve_right (Finset.mem_filter.mp hj).2
  intro i j hi hj e
  simp only [A, D, Finset.mem_filter, hi, hj, true_and]
  by_cases pi : P i
  · exact .inl ⟨.inr pi, or_iff_not_imp_left.mpr (fun h => step i j pi h e)⟩
  by_cases pj : P j
  · have er := e.imp Eq.symm Adj.symm
    exact .inl ⟨or_iff_not_imp_left.mpr (fun h => step j i pj h er), .inr pj⟩
  exact .inr ⟨pi,pj⟩

/-- A base vertex with at most one neighbour in the current piece can
be added back by gluing a clique along that neighbour's bag. -/
private theorem paintLeaf {F : SimpleGraph B} {b : V → B} {k : ℕ} (hk : 2 ≤ k)
    (localBound : ∀ i j, i = j ∨ F.Adj i j → Fintype.card {v // b v = i ∨ b v = j} < k)
    {S : Finset B} (ih : ∀ T ⊂ S, Paint F b (k-1) T) (u : B) (iu : u ∈ S)
    (v : B) (ev : u = v ∨ F.Adj u v)
    (only : ∀ z ∈ S, F.Adj u z → z = v) : Paint F b (k-1) S := by
  let A : Finset B := {u,v}
  have mem (z : B) : z ∈ A ↔ z = u ∨ z = v := by simp [A]
  have left : Paint F b (k-1) A :=
    paintClique F b k hk u v (localBound u v ev) (fun z hz => (mem z).mp hz)
  refine paintJoin v left (ih _ (Finset.erase_ssubset iu)) ?_ ?_
  · intro z hA hD
    exact ((mem z).mp hA).resolve_left (Finset.mem_erase.mp hD).1
  intro i j hi hj e
  by_cases eq : i = u
  · subst i
    exact .inl ⟨(mem u).mpr (.inl rfl), (mem j).mpr (e.imp Eq.symm (only j hj))⟩
  by_cases eq' : j = u
  · subst j
    exact .inl ⟨(mem i).mpr (e.imp id (fun h => only i hi h.symm)), (mem u).mpr (.inl rfl)⟩
  exact .inr ⟨Finset.mem_erase.mpr ⟨eq,hi⟩, Finset.mem_erase.mpr ⟨eq',hj⟩⟩

/-- Reduce the coloring problem for nonuniform blowups to the sole case
of two vertices per bag and a five-color palette. The cycle obstruction
precludes every other bag size in a piece without a leaf or a cut. -/
public theorem glue [Fintype B] (F : SimpleGraph B) (b : V → B) (k : ℕ) (hk : 2 ≤ k)
    (_hk' : k ≤ 6) (_ht : Thick b)
    (localBound : ∀ i j, i = j ∨ F.Adj i j → Fintype.card {v // b v = i ∨ b v = j} < k)
    (cyc : ∀ (u x y : B) (hx : F.Adj u x) (hy : F.Adj u y), x ≠ y →
      (F.induce {v | v ≠ u}).Reachable ⟨x,hx.ne.symm⟩ ⟨y,hy.ne.symm⟩ →
      k = 6 ∧ Fintype.card {v // b v = u} = 2)
    (two : k = 6 → ∀ S : Set B, (∀ i ∈ S, Fintype.card {v // b v = i} = 2) →
      ∃ c : V → Fin (k-1), ∀ x y, b x ∈ S → b y ∈ S → (blowup F b).Adj x y → c x ≠ c y) :
    (blowup F b).Colorable (k-1) := by
  have all (S : Finset B) : Paint F b (k-1) S := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases bad : ∃ u ∈ S, ¬ (k = 6 ∧ Fintype.card {v // b v = u} = 2)
      · obtain ⟨u, iu, hu⟩ := bad
        by_cases has : ∃ x ∈ S, F.Adj u x
        · obtain ⟨x, ix, hx⟩ := has
          by_cases more : ∃ y ∈ S, F.Adj u y ∧ x ≠ y
          · obtain ⟨y, iy, hy, ne⟩ := more
            exact paintSplit ih u x y ix iy hx.ne.symm hy.ne.symm
              (fun r => hu (cyc u x y hx hy ne r))
          exact paintLeaf hk localBound ih u iu x (.inr hx)
            (fun z iz ez => by
              by_contra h
              exact more ⟨z, iz, ez, Ne.symm h⟩)
        exact paintLeaf hk localBound ih u iu u (.inl rfl)
          (fun z iz ez => (has ⟨z,iz,ez⟩).elim)
      have good (u : B) (iu : u ∈ S) : k = 6 ∧ Fintype.card {v // b v = u} = 2 :=
        Classical.byContradiction fun h => bad ⟨u,iu,h⟩
      by_cases ne : S.Nonempty
      · obtain ⟨u, iu⟩ := ne
        exact two (good u iu).1 S (fun i hi => (good i hi).2)
      exact ⟨fun _ => ⟨0, by omega⟩, fun _ _ hx => (ne ⟨_,hx⟩).elim⟩
  obtain ⟨c,hc⟩ := all Finset.univ
  exact ⟨Coloring.mk c (fun {x y} => hc x y (Finset.mem_univ _) (Finset.mem_univ _))⟩

end HajosL4
