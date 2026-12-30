module

public import Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

/-!
## Reduction at order at most twelve

A minimal obstruction to coloring need not include every vertex in a bag.
We use it only to get a degree bound in the original graph. Taking all bags
that it meets then restores the lower bound on bag size.
-/

@[expose] public section

open SimpleGraph Finset
open scoped Classical

namespace HajosL4

variable {V B : Type} [Fintype V] [Fintype B]

theorem sixBase (b : V → B) (ht : Thick b) (nv : Fintype.card V ≤ 12) :
    Fintype.card B ≤ 6 := by
  have h : 2 * (univ : Finset B).card ≤ (univ : Finset V).card := by
    apply mul_card_image_le_card_of_maps_to (f := b) (fun _ _ => mem_univ _)
    intro i _
    obtain ⟨x,y,hx,hy,ne⟩ := ht i
    exact one_lt_card_iff.mpr ⟨x,y,by simp [hx],by simp [hy],ne⟩
  rw [card_univ, card_univ] at h
  omega

theorem sixFibres (b : V → B) (ht : Thick b) (nv : Fintype.card V ≤ 12)
    (six : Fintype.card B = 6) (i : B) [Fintype {x // b x = i}] :
    Fintype.card {x // b x = i} = 2 := by
  let n (j : B) := (univ.filter (fun x => b x = j)).card
  have low (j : B) : 2 ≤ n j := by
    obtain ⟨x,y,hx,hy,ne⟩ := ht j
    exact one_lt_card_iff.mpr ⟨x,y,by simp [hx],by simp [hy],ne⟩
  rw [Fintype.card_subtype]
  change n i = 2
  apply le_antisymm _ (low i)
  by_contra! high
  have big : ∑ _j : B, 2 < ∑ j : B, n j :=
    sum_lt_sum (fun j _ => low j) ⟨i, mem_univ _, high⟩
  have total : (univ : Finset V).card = ∑ j : B, n j :=
    card_eq_sum_card_fiberwise (f := b) (fun _ _ => mem_univ _)
  rw [← total, card_univ] at big
  simp [six] at big
  omega

private def PaintVertices (G : SimpleGraph V) (n : ℕ) (U : Finset V) : Prop :=
  ∃ c : V → Fin n, ∀ x y, x ∈ U → y ∈ U → G.Adj x y → c x ≠ c y

private theorem criticalDegree {G : SimpleGraph V} {n : ℕ} {U : Finset V}
    (bad : ¬PaintVertices G n U) (x : V)
    (smaller : PaintVertices G n (U.erase x)) :
    n ≤ (univ.filter (G.Adj x)).card := by
  obtain ⟨c,hc⟩ := smaller
  by_contra! h
  have lt : ((univ.filter (G.Adj x)).image c).card < (univ : Finset (Fin n)).card :=
    card_image_le.trans_lt (by simpa using h)
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card lt
  have miss (y : V) (adj : G.Adj x y) : c y ≠ a :=
    fun eq => ha (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _,adj⟩, eq⟩)
  apply bad
  refine ⟨fun y => if y = x then a else c y, ?_⟩
  intro y z hy hz adj
  by_cases h₁ : y = x
  · subst y
    simpa [adj.ne.symm] using (miss _ adj).symm
  by_cases h₂ : z = x
  · subst z
    simpa [h₁] using miss _ adj.symm
  simpa [h₁,h₂] using hc y z (mem_erase.mpr ⟨h₁,hy⟩) (mem_erase.mpr ⟨h₂,hz⟩) adj

omit [Fintype B] in
private theorem atMostTwo (F : SimpleGraph B) (b : V → B) (ht : Thick b)
    (nv : Fintype.card V ≤ 12) (v : V)
    (hd : 6 ≤ (univ.filter ((blowup F b).Adj v)).card)
    (x y z : B) (hx : Fᶜ.Adj (b v) x) (hy : Fᶜ.Adj (b v) y) (hz : Fᶜ.Adj (b v) z) :
    x = y ∨ x = z ∨ y = z := by
  by_contra! h
  let D : Finset B := {x,y,z}
  let W := univ.filter (fun u => b u ∈ D)
  have hd3 : D.card = 3 := by simp [D,h.1,h.2.1,h.2.2]
  have big : 2 * D.card ≤ W.card := by
    apply mul_card_image_le_card_of_maps_to (f := b) (fun _ hu => (mem_filter.mp hu).2)
    intro i hi
    obtain ⟨u,w,hu,hw,ne⟩ := ht i
    exact one_lt_card_iff.mpr ⟨u,w,by simp [hu,hi],by simp [hw,hi],ne⟩
  have far (u : V) (hu : u ∈ W) : Fᶜ.Adj (b v) (b u) := by
    have hmem := (mem_filter.mp hu).2
    simp only [D,mem_insert,mem_singleton] at hmem
    rcases hmem with hmem|hmem|hmem
    · rwa [hmem]
    · rwa [hmem]
    · rwa [hmem]
  have no : v ∉ W := fun hv => (far _ hv).ne rfl
  let G := blowup F b
  have sub : insert v W ⊆ univ.filter (fun u => ¬G.Adj v u) := by
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hu with rfl|hu
    · exact G.loopless.irrefl _
    have f := (F.compl_adj _ _).mp (far _ hu)
    exact fun e => e.2.elim f.1 f.2
  have low := card_le_card sub
  rw [card_insert_of_notMem no] at low
  have total := card_filter_add_card_filter_not (s := univ) (G.Adj v)
  rw [card_univ] at total
  change 6 ≤ (univ.filter (G.Adj v)).card at hd
  omega

/-- Reduce any counterexample of order at most twelve at k ≥ 7 to a base
with at most six vertices whose complement has maximum degree at most two. -/
theorem smallCritical (F : SimpleGraph B) (b : V → B)
    (ht : Thick b) (nv : Fintype.card V ≤ 12) (k : ℕ) (hk : 7 ≤ k)
    (hc : (k : ℕ∞) ≤ (blowup F b).chromaticNumber) :
    ∃ S : Finset B, S.card ≤ 6 ∧
      (¬ ∃ c : V → Fin (k-1), ∀ x y, b x ∈ S → b y ∈ S → (blowup F b).Adj x y → c x ≠ c y) ∧
      ∀ a ∈ S, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Fᶜ.Adj a x → Fᶜ.Adj a y → Fᶜ.Adj a z →
        x = y ∨ x = z ∨ y = z := by
  let G := blowup F b
  let bad := (univ : Finset (Finset V)).filter fun U => ¬PaintVertices G (k-1) U
  have ne : bad.Nonempty := by
    refine ⟨univ, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rintro ⟨c,hc'⟩
    have col : G.Coloring (Fin (k-1)) :=
      Coloring.mk c fun {x y} adj => hc' x y (mem_univ _) (mem_univ _) adj
    have := le_chromaticNumber_iff_coloring.mp hc _ col
    omega
  obtain ⟨U,hU,minimal⟩ := exists_min_image bad Finset.card ne
  have impossible := (mem_filter.mp hU).2
  refine ⟨U.image b, card_le_univ _ |>.trans (sixBase b ht nv), ?_, ?_⟩
  · rintro ⟨c,hc'⟩
    exact impossible ⟨c,fun x y hx hy => hc' x y (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)⟩
  intro a ha x _ y _ z _ ax ay az
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  have smaller : PaintVertices G (k-1) (U.erase v) := by
    by_contra fail
    exact (card_erase_lt_of_mem hv).not_ge (minimal _ (mem_filter.mpr ⟨mem_univ _, fail⟩))
  have deg := criticalDegree impossible v smaller
  exact atMostTwo F b ht nv v (le_trans (by omega : 6 ≤ k-1) deg) x y z ax ay az

/-- A perfect matching of the six-vertex complement gives a six-coloring,
using two colors for each matched pair of bags. -/
theorem threePairs (F : SimpleGraph B) (b : V → B)
    (ht : Thick b) (nv : Fintype.card V ≤ 12) (a c d e f g : B)
    (h : [a,c,d,e,f,g].Nodup)
    (p : Fᶜ.Adj a c) (q : Fᶜ.Adj d e) (r : Fᶜ.Adj f g) :
    (blowup F b).Colorable 6 := by
  let S := [a,c,d,e,f,g].toFinset
  have sz : S.card = 6 := List.toFinset_card_of_nodup h
  have six : Fintype.card B = 6 :=
    le_antisymm (sixBase b ht nv) (sz ▸ card_le_univ S)
  have cover (i : B) : (i = a ∨ i = c) ∨ (i = d ∨ i = e) ∨ (i = f ∨ i = g) := by
    have hi : i ∈ S := (eq_univ_of_card _ (sz.trans six.symm)).symm ▸ mem_univ i
    simpa [S,or_assoc] using hi
  let pair (i : B) : Fin 3 := if i = a ∨ i = c then 0 else if i = d ∨ i = e then 1 else 2
  have proper {x y : B} (adj : F.Adj x y) : pair x ≠ pair y := by
    have apart {u v : B} (neg : Fᶜ.Adj u v) (hx : x = u ∨ x = v) (hy : y = u ∨ y = v) :
        False := by
      rcases hx with rfl|rfl <;> rcases hy with eq|eq <;> subst_vars
      · exact adj.ne rfl
      · exact ((F.compl_adj _ _).mp neg).2 adj
      · exact ((F.compl_adj _ _).mp neg).2 adj.symm
      · exact adj.ne rfl
    unfold pair
    split_ifs <;> try decide
    · exact (apart p (by assumption) (by assumption)).elim
    · exact (apart q (by assumption) (by assumption)).elim
    · exact (apart r (((cover x).resolve_left (by assumption)).resolve_left (by assumption))
        (((cover y).resolve_left (by assumption)).resolve_left (by assumption))).elim
  let rank (i : B) := Fintype.equivFinOfCardEq (sixFibres b ht nv six i)
  let num (x : V) : Fin 2 := rank (b x) ⟨x,rfl⟩
  have unique (x y : V) (be : b x = b y) (eq : num x = num y) : x = y := by
    have rule (i j : B) (hi : b x = i) (hj : b y = j) (ij : i = j)
        (hnum : rank i ⟨x,hi⟩ = rank j ⟨y,hj⟩) : x = y := by
      cases ij
      exact congrArg Subtype.val ((rank _).injective hnum)
    exact rule _ _ rfl rfl be eq
  let pack := Fintype.equivFinOfCardEq (show Fintype.card (Fin 3 × Fin 2) = 6 by simp)
  refine ⟨Coloring.mk (fun x => pack (pair (b x), num x)) ?_⟩
  intro x y adj eq
  have hh := pack.injective eq
  rcases adj.2 with he | he
  · exact adj.1 (unique x y he (congrArg Prod.snd hh))
  · exact proper he (congrArg Prod.fst hh)

end HajosL4
