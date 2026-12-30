module

public import Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
The 13-vertex weighted pentagon. We count branch vertices in a separator
and the distinct internal vertices required by all crossing branch pairs.
-/

@[expose] public section

open SimpleGraph HajosConjecture HajosL4 Finset

namespace Catlin

section Separation

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

/-- Every walk between opposite sides must visit the separator internally. -/
theorem crosses {L R : V → Prop}
    (disj : ∀ x, L x → ¬R x)
    (sep : ∀ x y, L x → R y → ¬G.Adj x y)
    {x y : V} (p : G.Walk x y) (hx : L x) (hy : R y) :
    ∃ w ∈ p.support.tail.dropLast, ¬L w ∧ ¬R w := by
  induction p with
  | nil => exact (disj _ hx hy).elim
  | @cons x y z h p ih =>
    change ∃ w ∈ p.support.dropLast, ¬L w ∧ ¬R w
    cases p with
    | nil => exact (sep _ _ hx hy h).elim
    | cons h' q =>
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil q.support_ne_nil]
      by_cases hL : L y
      · obtain ⟨w, hw, hsep⟩ := ih hL hy
        exact ⟨w, List.mem_cons_of_mem _ hw, hsep⟩
      · exact ⟨y, List.mem_cons_self, hL, fun hR => sep _ _ hx hR h⟩

def indices (f : Fin k → V) (L : V → Prop) [DecidablePred L] : Finset (Fin k) :=
  univ.filter fun i => L (f i)

theorem mem_indices {f : Fin k → V} {L : V → Prop} [DecidablePred L] {i : Fin k} :
    i ∈ indices f L ↔ L (f i) := by simp [indices]

/-- Given two anticomplete disjoint sides with a and b branch vertices,
the separator contains at least (k - a - b) + a*b vertices. -/
theorem cut_bound [Fintype V] {f : Fin k → V}
    {P : ∀ i j, (completeGraph (Fin k)).Adj i j → G.Walk (f i) (f j)}
    (m : IsSubdivisionModel (completeGraph (Fin k)) G f P)
    (L R : V → Prop) [DecidablePred L] [DecidablePred R]
    (disj : ∀ x, L x → ¬R x)
    (sep : ∀ x y, L x → R y → ¬G.Adj x y) :
    (indices f L).card * (indices f R).card + k ≤
      (univ.filter fun v => ¬L v ∧ ¬R v).card + (indices f L).card + (indices f R).card := by
  let A := indices f L
  let B := indices f R
  let C := univ \ (A ∪ B)
  let S := univ.filter (fun v => ¬L v ∧ ¬R v)
  have ha (i : A) : L (f i) := mem_indices.mp i.property
  have hb (j : B) : R (f j) := mem_indices.mp j.property
  have apart (i : A) (j : B) : i.val ≠ j.val :=
    fun e => disj _ (ha i) (by rw [e]; exact hb j)
  have hit (e : A × B) : ∃ w : S,
      w.val ∈ (P e.1 e.2 (apart e.1 e.2)).support.tail.dropLast := by
    obtain ⟨w, hw, hs⟩ := crosses disj sep (P e.1 e.2 (apart e.1 e.2)) (ha e.1) (hb e.2)
    exact ⟨⟨w, mem_filter.mpr ⟨mem_univ _, hs⟩⟩, hw⟩
  let route (e : A × B) : S := Classical.choose (hit e)
  have hr (e : A × B) : (route e).val ∈
      (P e.1 e.2 (apart e.1 e.2)).support.tail.dropLast := Classical.choose_spec (hit e)
  let branch (i : C) : S := ⟨f i, by
    have h := (mem_sdiff.mp i.property).2
    exact mem_filter.mpr ⟨mem_univ _,
      fun hi => h (mem_union.mpr (.inl (mem_indices.mpr hi))),
      fun hi => h (mem_union.mpr (.inr (mem_indices.mpr hi)))⟩⟩
  have avoid (e : A × B) (i : C) : route e ≠ branch i := by
    intro he
    exact m.internal_avoid _ _ _ _ (hr e) ⟨i, congrArg Subtype.val he.symm⟩
  have inj : Function.Injective (Sum.elim route branch) := by
    rintro (x | x) (y | y) h
    · change route x = route y at h
      have he : s(x.1.val, x.2.val) = s(y.1.val, y.2.val) := by
        by_contra hn
        exact m.internal_disjoint _ _ _ _ _ _ hn _ (hr x) (by rw [h]; exact hr y)
      rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
      · exact congrArg Sum.inl (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))
      · exact (apart _ _ h₁).elim
    · exact (avoid x y h).elim
    · exact (avoid y x h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (m.injective (congrArg Subtype.val h)))
  have bound := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe] at bound
  have hd : Disjoint A B :=
    disjoint_left.mpr fun i hi hj => disj (f i) (mem_indices.mp hi) (mem_indices.mp hj)
  have count := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  rw [card_union_of_disjoint hd, card_univ, Fintype.card_fin] at count
  change C.card + (A.card + B.card) = k at count
  change A.card * B.card + k ≤ S.card + A.card + B.card
  omega

end Separation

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

instance : DecidableRel graph.Adj := fun x y => by
  change Decidable (x ≠ y ∧ (bag x = bag y ∨ cycle.Adj (bag x) (bag y)))
  unfold cycle
  infer_instance

theorem thick : Thick bag := by
  unfold Thick
  decide +kernel

/-- Explicit proper coloring of the weighted pentagon. -/
def color : Fin 13 → Fin 7
  | 0 | 8 => 0
  | 1 | 9 => 1
  | 2 | 5 => 2
  | 3 | 10 => 3
  | 4 | 11 => 4
  | 6 | 12 => 5
  | _ => 6

theorem colorable : graph.Colorable 7 := by
  have h : ∀ i j, graph.Adj i j → color i ≠ color j := by decide +kernel
  exact ⟨Coloring.mk color fun {i j} => h i j⟩

theorem chi_lower : ((7 : ℕ) : ℕ∞) ≤ graph.chromaticNumber := by
  apply le_chromaticNumber_iff_coloring.mpr
  intro m c
  have tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      graph.Adj i j ∨ graph.Adj i k ∨ graph.Adj j k := by decide +kernel
  have hc : (univ : Finset (Fin 13)).card ≤ 2 * (univ : Finset (Fin m)).card := by
    apply card_le_mul_card_image_of_maps_to (f := fun i => c i) (fun _ _ => mem_univ _)
    intro t _
    by_contra! ht
    obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp ht
    have ci : c i = t := (mem_filter.mp hi).2
    have cj : c j = t := (mem_filter.mp hj).2
    have ck : c k = t := (mem_filter.mp hk).2
    rcases tri i j k hij hik hjk with h|h|h
    · exact c.valid h (ci.trans cj.symm)
    · exact c.valid h (ci.trans ck.symm)
    · exact c.valid h (cj.trans ck.symm)
  simp only [card_univ, Fintype.card_fin] at hc
  omega

theorem chi : graph.chromaticNumber = ((7 : ℕ) : ℕ∞) :=
  le_antisymm colorable.chromaticNumber_le chi_lower

section Bound

variable {f : Fin 7 → Fin 13}
  {P : ∀ i j, (completeGraph (Fin 7)).Adj i j → graph.Walk (f i) (f j)}

/-- A separator of size five cannot leave a branch on each side. -/
theorem one_side (m : IsSubdivisionModel (completeGraph (Fin 7)) graph f P)
    (L R : Fin 13 → Prop) [DecidablePred L] [DecidablePred R]
    (disj : ∀ x, L x → ¬R x)
    (sep : ∀ x y, L x → R y → ¬graph.Adj x y)
    (size : (univ.filter fun v => ¬L v ∧ ¬R v).card = 5) :
    (∀ i, ¬L (f i)) ∨ (∀ i, ¬R (f i)) := by
  have b := cut_bound m L R disj sep
  rw [size] at b
  by_contra! h
  obtain ⟨⟨i,hi⟩, ⟨j,hj⟩⟩ := h
  have ha : 1 ≤ (indices f L).card := card_pos.mpr ⟨i, mem_indices.mpr hi⟩
  have hb : 1 ≤ (indices f R).card := card_pos.mpr ⟨j, mem_indices.mpr hj⟩
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hb
  rw [hu,hv,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at b
  omega

theorem count_lower (hf : Function.Injective f)
    (L U : Fin 13 → Prop) [DecidablePred L] [DecidablePred U]
    (cover : ∀ i, ¬L (f i) → U (f i)) :
    7 ≤ (indices f L).card + (univ.filter U).card := by
  have hp : (univ.filter fun i => ¬L (f i)).card ≤ (univ.filter U).card :=
    card_le_card_of_injOn f
      (fun i hi => mem_filter.mpr ⟨mem_univ _, cover i (mem_filter.mp hi).2⟩) hf.injOn
  have h := card_filter_add_card_filter_not (s := univ) (fun i => L (f i))
  rw [card_univ, Fintype.card_fin] at h
  exact h.symm.le.trans (Nat.add_le_add_left hp _)

theorem no_room (hf : Function.Injective f)
    (U : Fin 13 → Prop) [DecidablePred U] (cover : ∀ i, U (f i))
    (size : (univ.filter U).card ≤ 6) : False := by
  have h := count_lower hf (fun _ => False) U (fun i _ => cover i)
  simp [indices] at h
  omega

/-- Eliminate bags 0 and 4 with the two cuts around them. -/
theorem central (m : IsSubdivisionModel (completeGraph (Fin 7)) graph f P) :
    ∀ i, 3 ≤ (f i).val ∧ (f i).val < 10 := by
  have first := one_side m (fun v => v.val < 3) (fun v => 5 ≤ v.val ∧ v.val < 10)
    (by intros; omega) (by decide +kernel) (by decide +kernel)
  have last := one_side m (fun v => 10 ≤ v.val) (fun v => 3 ≤ v.val ∧ v.val < 8)
    (by intros; omega) (by decide +kernel) (by decide +kernel)
  rcases first with h | h <;> rcases last with g | g
  · intro i
    exact ⟨Nat.le_of_not_lt (h i), Nat.lt_of_not_ge (g i)⟩
  · exact (no_room m.injective (fun v => 8 ≤ v.val)
      (fun i => by have := h i; have := g i; omega) (by decide +kernel)).elim
  · exact (no_room m.injective (fun v => v.val < 5)
      (fun i => by have := h i; have := g i; omega) (by decide +kernel)).elim
  · exact (no_room m.injective (fun v => v.val < 3 ∨ 10 ≤ v.val)
      (fun i => by have := h i; have := g i; omega) (by decide +kernel)).elim

/-- The final cut requires four internal vertices and three branch vertices,
but has only six places. -/
theorem no_tk7 : ¬TK graph 7 := by
  rintro ⟨g, Q, m⟩
  have mid := central m
  have b := cut_bound m (fun v => 3 ≤ v.val ∧ v.val < 5) (fun v => 8 ≤ v.val)
    (by intros; omega) (by decide +kernel)
  have ha := count_lower m.injective (fun v => 3 ≤ v.val ∧ v.val < 5)
    (fun v => 5 ≤ v.val ∧ v.val < 10) (fun i hi => by have := mid i; omega)
  have hb := count_lower m.injective (fun v => 8 ≤ v.val)
    (fun v => 3 ≤ v.val ∧ v.val < 8) (fun i hi => by have := mid i; omega)
  rw [show (univ.filter (fun v : Fin 13 => ¬(3 ≤ v.val ∧ v.val < 5) ∧ ¬8 ≤ v.val)).card = 6
    from by decide +kernel] at b
  rw [show (univ.filter (fun v : Fin 13 => 5 ≤ v.val ∧ v.val < 10)).card = 5
    from by decide +kernel] at ha
  rw [show (univ.filter (fun v : Fin 13 => 3 ≤ v.val ∧ v.val < 8)).card = 5
    from by decide +kernel] at hb
  have impossible (a d : ℕ) (ea : 7 ≤ a + 5) (ed : 7 ≤ d + 5)
      (bound : a * d + 7 ≤ 6 + a + d) : False := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by omega)
    rw [Nat.add_mul, Nat.mul_add u] at bound
    omega
  exact impossible _ _ ha hb b

end Bound

end Catlin
