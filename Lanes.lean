module

public import Routing
import Mathlib.Data.Fintype.Sum

/-!
A path restricted to the base outside a clique lifts to two internally disjoint paths.
This gives a subdivision on the clique, two vertices at the first end,
and one vertex at the other end.
-/
@[expose] public section

open SimpleGraph
open scoped Classical

namespace HajosL4
variable {B V I : Type} {F : SimpleGraph B} {b : V → B}

theorem sections (ht : Thick b) :
    ∃ t : B → Fin 2 → V, (∀ i j, b (t i j) = i) ∧ (∀ i, Function.Injective (t i)) := by
  choose x y hx hy hxy using ht
  refine ⟨fun i j => if j = 0 then x i else y i, ?_, ?_⟩
  · intro i j
    dsimp only
    split <;> [exact hx i; exact hy i]
  · intro i j k e
    fin_cases j <;> fin_cases k <;> simp_all [Ne.symm (hxy i)]

theorem crossAdj {x y : V} (h : F.Adj (b x) (b y)) : (blowup F b).Adj x y :=
  ⟨fun e => h.ne (congrArg b e), Or.inr h⟩

private theorem liftLane {S : Set B} {x y : S} (xy : x ≠ y)
    (r : (F.induce S).Reachable x y) (t : B → Fin 2 → V)
    (bt : ∀ i j, b (t i j) = i) (j : Fin 2) (P : V → Prop)
    (hP : ∀ w : S, w ≠ x → w ≠ y → P (t w j)) :
    Route (blowup F b) (t x j) (t y 0) P := by
  let s (i : S) := if i = y then t i 0 else t i j
  have bs (i : S) : b (s i) = i := by simp only [s]; split <;> apply bt
  let g : F.induce S →g blowup F b :=
    ⟨s, fun {i l} h => crossAdj (by rw [bs, bs]; exact h)⟩
  have inj : Function.Injective g := fun i l h =>
    Subtype.ext ((bs i).symm.trans ((congrArg b h).trans (bs l)))
  have gx : g x = t x j := by change s x = _; simp [s, xy]
  have gy : g y = t y 0 := by change s y = _; simp [s]
  rw [← gx, ← gy]
  obtain ⟨p, hp⟩ := r.exists_isPath
  refine ⟨p.map g, hp.map inj, ?_⟩
  intro z hz
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨w, _, rfl⟩ := hz
  by_cases wx : w = x
  · exact Or.inl (congrArg g wx)
  by_cases wy : w = y
  · exact Or.inr (Or.inl (congrArg g wy))
  refine Or.inr (Or.inr ?_)
  change P (s w)
  simpa only [s, ite_eq_right wy] using hP w wx wy

/-- Join a clique to the three endpoints of a doubled path. -/
theorem lanes [Fintype I] (ht : Thick b) {S : Set B} (x y : S) (xy : x ≠ y)
    (r : (F.induce S).Reachable x y) (c : I → V)
    (cl : ∀ i j, i ≠ j → (blowup F b).Adj (c i) (c j))
    (out : ∀ i, b (c i) ∉ S)
    (ax : ∀ i, F.Adj (b (c i)) x) (ay : ∀ i, F.Adj (b (c i)) y)
    {k : ℕ} (hk : k ≤ Fintype.card I + 3) : TK (blowup F b) k := by
  obtain ⟨t, bt, it⟩ := sections ht
  let J := I ⊕ (Fin 2 ⊕ Unit)
  let X : Fin 2 → J := fun i => .inr (.inl i)
  let Y : J := .inr (.inr ())
  let f : J → V := Sum.elim c (Sum.elim (t x) (fun _ => t y 0))
  let P (a d : J) (z : V) := ∃ i : Fin 2, s(a,d) = s(X i,Y) ∧
    b z ∈ S ∧ b z ≠ x.val ∧ b z ≠ y.val ∧ z = t (b z) i
  have lane (i : Fin 2) : Route (blowup F b) (f (X i)) (f Y) (P (X i) Y) := by
    apply liftLane xy r t bt i
    intro w wx wy
    exact ⟨i, rfl, by rw [bt]; exact w.property, by rw [bt]; exact fun e => wx (Subtype.ext e),
      by rw [bt]; exact fun e => wy (Subtype.ext e), by rw [bt]⟩
  have hx (i j) : (blowup F b).Adj (c i) (t x j) := crossAdj (by rw [bt]; apply ax)
  have hy (i) : (blowup F b).Adj (c i) (t y 0) := crossAdj (by rw [bt]; apply ay)
  have hxy (j) : t x j ≠ t y 0 := fun e => xy (Subtype.ext (by
    have hh := congrArg b e
    rwa [bt, bt] at hh))
  have inj : Function.Injective f := by
    rintro (i | (i | ⟨⟩)) (j | (j | ⟨⟩)) e
    · by_cases h : i = j
      · rw [h]
      · exact ((cl i j h).ne e).elim
    · exact ((hx i j).ne e).elim
    · exact ((hy i).ne e).elim
    · exact ((hx j i).ne e.symm).elim
    · rw [it x e]
    · exact (hxy i e).elim
    · exact ((hy j).ne e.symm).elim
    · exact (hxy j e.symm).elim
    · rfl
  apply assemble k (by simpa [J, Fintype.card_sum, Nat.add_assoc] using hk) f inj P
  · rintro (i | (i | ⟨⟩)) (j | (j | ⟨⟩)) h
    · exact Route.direct (cl i j (fun e => h (by rw [e])))
    · exact Route.direct (hx i j)
    · exact Route.direct (hy i)
    · exact Route.direct (hx j i).symm
    · exact Route.direct ⟨inj.ne h, Or.inl ((bt x i).trans (bt x j).symm)⟩
    · exact lane i
    · exact Route.direct (hy j).symm
    · exact (lane j).flip (fun z ⟨l, he, hs⟩ => ⟨l, Sym2.eq_swap.trans he, hs⟩)
    · exact (h rfl).elim
  · rintro a d (i | (i | ⟨⟩)) ⟨j, _, hs, nx, ny, _⟩
    · exact out i hs
    · exact nx (bt x i)
    · exact ny (bt y 0)
  · rintro a d g l z ⟨i, ei, _, _, _, ti⟩ ⟨j, ej, _, _, _, tj⟩
    have eq := it (b z) (ti.symm.trans tj)
    subst j
    exact ei.trans ej.symm


theorem cycleTK [Fintype V] (ht : Thick b) (u x y : B) (hx : F.Adj u x)
    (hy : F.Adj u y) (xy : x ≠ y)
    (r : (F.induce {v | v ≠ u}).Reachable ⟨x,hx.ne.symm⟩ ⟨y,hy.ne.symm⟩)
    {k : ℕ} (hk : k ≤ Fintype.card {v // b v = u} + 3) : TK (blowup F b) k := by
  apply lanes ht _ _ (fun e => xy (congrArg Subtype.val e)) r
    (fun i : {v // b v = u} => i.val) _ _ _ _ hk
  · exact fun i j h => ⟨fun e => h (Subtype.ext e), Or.inl (i.property.trans j.property.symm)⟩
  · exact fun i h => h i.property
  · intro i
    rw [i.property]
    exact hx
  · intro i
    rw [i.property]
    exact hy

/-- Four vertices over the hub and one rim vertex, two over one
neighbour and one over the other. -/
theorem wheelTK {B V : Type} (F : SimpleGraph B) (b : V → B) (ht : Thick b)
    (a b₁ c d e z : B) (had : F.Adj a b₁) (hbc : F.Adj b₁ c) (hcd : F.Adj c d)
    (hde : F.Adj d e) (hea : F.Adj e a) (ha : F.Adj z a) (hb : F.Adj z b₁)
    (hc : F.Adj z c) (hd : F.Adj z d) (he : F.Adj z e)
    (habcde : [a,b₁,c,d,e].Nodup) : TK (blowup F b) 7 := by
  obtain ⟨t, bt, it⟩ := sections ht
  let S := {v | v ≠ z ∧ v ≠ a}
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at habcde
  let x : S := ⟨b₁,hb.ne.symm,had.ne.symm⟩
  let y : S := ⟨e,he.ne.symm,hea.ne⟩
  let p : S := ⟨c,hc.ne.symm,Ne.symm habcde.1.2.1⟩
  let q : S := ⟨d,hd.ne.symm,Ne.symm habcde.1.2.2.1⟩
  have r : (F.induce S).Reachable x y :=
    (show (F.induce S).Adj x p from hbc).reachable.trans
      ((show (F.induce S).Adj p q from hcd).reachable.trans
      (show (F.induce S).Adj q y from hde).reachable)
  let f : Fin 2 ⊕ Fin 2 → V := Sum.elim (t z) (t a)
  have cross (i j) : (blowup F b).Adj (t z i) (t a j) := crossAdj (by rw [bt,bt]; exact ha)
  apply lanes ht x y (fun h => habcde.2.1.2.2 (congrArg Subtype.val h)) r f
  · rintro (i|i) (j|j) h
    · exact ⟨(it z).ne (fun e => h (by rw [e])), Or.inl ((bt z i).trans (bt z j).symm)⟩
    · exact cross i j
    · exact (cross j i).symm
    · exact ⟨(it a).ne (fun e => h (by rw [e])), Or.inl ((bt a i).trans (bt a j).symm)⟩
  · rintro (i|i) h
    · exact h.1 (bt z i)
    · exact h.2 (bt a i)
  · rintro (i|i) <;> simp only [f, Sum.elim_inl, Sum.elim_inr, bt] <;> [exact hb; exact had]
  · rintro (i|i) <;> simp only [f, Sum.elim_inl, Sum.elim_inr, bt] <;> [exact he; exact hea.symm]
  · simp

end HajosL4
