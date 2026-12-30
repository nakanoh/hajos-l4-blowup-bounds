module

public import Model

/-!
## Two-color labels on real and virtual edges

The graph `F` records real edges throughout the recursion. The current graph
`J` also includes bonds added on separating pairs. Only vertices of the
current finite set matter. A real edge requires disjoint labels, and a
virtual edge requires exactly one shared color.
-/

@[expose] public section
open SimpleGraph
open scoped Classical

namespace HajosL4.Marked
variable {B : Type} {F J : SimpleGraph B} {S A D : Finset B}

abbrev Palette := Finset (Fin 5)

noncomputable def demand (F : SimpleGraph B) (x y : B) : ℕ := if F.Adj x y then 0 else 1

def Labeling (F J : SimpleGraph B) (S : Finset B) : Prop :=
  ∃ c : B → Palette, (∀ x ∈ S, (c x).card = 2) ∧
    ∀ x ∈ S, ∀ y ∈ S, J.Adj x y → (c x ∩ c y).card = demand F x y

def TriangleFree (F : SimpleGraph B) : Prop :=
  ∀ x y z, F.Adj x y → F.Adj x z → F.Adj y z → False

/-- Both sides are proper, with no edge crossing their exclusive parts. -/
structure Cut (J : SimpleGraph B) (S A D : Finset B) : Prop where
  left : A ⊂ S
  right : D ⊂ S
  union : A ∪ D = S
  small : (A ∩ D).card ≤ 2
  edge : ∀ x ∈ S, ∀ y ∈ S, J.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ D ∧ y ∈ D)

/-- Complete the separator, preserving the original edge marks. -/
def bond (J : SimpleGraph B) (T : Finset B) : SimpleGraph B where
  Adj x y := J.Adj x y ∨ (x ≠ y ∧ x ∈ T ∧ y ∈ T)
  symm := by
    constructor
    rintro x y (e | ⟨h, hx, hy⟩)
    · exact .inl e.symm
    · exact .inr ⟨h.symm, hy, hx⟩
  loopless := ⟨fun _ e => e.elim (fun a => a.ne rfl) (fun h => h.1 rfl)⟩

def Minimum (J : SimpleGraph B) (S A D : Finset B) : Prop :=
  Cut J S A D ∧ ∀ A' D', Cut J S A' D' → (A ∩ D).card ≤ (A' ∩ D').card

/-- Recursive clique-sum description of partial two-trees.
The separator is completed on both sides at every split. -/
inductive Built : (J : SimpleGraph B) → Finset B → Prop where
  | small {J : SimpleGraph B} {S : Finset B} : S.card ≤ 3 → Built J S
  | join {J : SimpleGraph B} {S A D : Finset B} : Cut J S A D → Built (bond J (A ∩ D)) A →
      Built (bond J (A ∩ D)) D → Built J S

def SeriesParallel [Fintype B] (F : SimpleGraph B) : Prop := Built F Finset.univ

/-- Pieces obtained by cuts of minimum order. The minimum condition matters
when interpreting a virtual bond as a path through the discarded side. -/
inductive Piece [Fintype B] (F : SimpleGraph B) : SimpleGraph B → Finset B → Prop where
  | root : Piece F F Finset.univ
  | left {J : SimpleGraph B} {S A D : Finset B} : Piece F J S → Minimum J S A D → Piece F (bond J (A ∩ D)) A
  | right {J : SimpleGraph B} {S A D : Finset B} : Piece F J S → Minimum J S A D → Piece F (bond J (A ∩ D)) D

def ThreeConnected (J : SimpleGraph B) (S : Finset B) : Prop :=
  4 ≤ S.card ∧ ∀ A D, ¬ Cut J S A D

def CoreCase [Fintype B] (F : SimpleGraph B) : Prop :=
  ∀ J S, Piece F J S → ThreeConnected J S → Labeling F J S

private def profile (a b : Palette) (i : Fin 5) : Bool × Bool :=
  (decide (i ∈ a), decide (i ∈ b))

private theorem profileCount (a b : Palette) :
    ∀ p : Bool × Bool, Fintype.card {i // profile a b i = p} =
      match p with
      | (true, true) => (a ∩ b).card
      | (true, false) => a.card - (a ∩ b).card
      | (false, true) => b.card - (a ∩ b).card
      | (false, false) => 5 - (a.card + b.card - (a ∩ b).card) := by
  rintro ⟨x,y⟩
  rw [Fintype.card_subtype]
  cases x <;> cases y
  · have eq : (Finset.univ.filter fun i => profile a b i = (false,false)) =
        Finset.univ \ (a ∪ b) := by
      ext i
      simp [profile]
    rw [eq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    have h := Finset.card_union_add_card_inter a b
    dsimp
    omega
  · have eq : (Finset.univ.filter fun i => profile a b i = (false,true)) = b \ a := by
      ext i
      simp [profile, and_comm]
    rw [eq, Finset.card_sdiff]
  · have eq : (Finset.univ.filter fun i => profile a b i = (true,false)) = a \ b := by
      ext i
      simp [profile]
    rw [eq, Finset.card_sdiff, Finset.inter_comm b a]
  · have eq : (Finset.univ.filter fun i => profile a b i = (true,true)) = a ∩ b := by
      ext i
      simp [profile]
    rw [eq]

/-- Match the four membership classes of two ordered labels. -/
theorem alignPair (a b c d : Palette) (ha : a.card = c.card) (hb : b.card = d.card)
    (hi : (a ∩ b).card = (c ∩ d).card) :
    ∃ σ : Equiv.Perm (Fin 5), a.map σ.toEmbedding = c ∧ b.map σ.toEmbedding = d := by
  have count (p : Bool × Bool) :
      Fintype.card {i // profile a b i = p} = Fintype.card {i // profile c d i = p} := by
    rw [profileCount, profileCount, ha, hb, hi]
  let e := fun p => Fintype.equivOfCardEq (count p)
  let σ := Equiv.ofFiberEquiv e
  have same (i : Fin 5) : profile c d (σ i) = profile a b i := Equiv.ofFiberEquiv_map e i
  have map (p q : Palette) (h : ∀ i, σ i ∈ q ↔ i ∈ p) : p.map σ.toEmbedding = q := by
    ext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    simp [h]
  exact ⟨σ, map a c (fun i => by simpa [profile] using congrArg Prod.fst (same i)),
    map b d (fun i => by simpa [profile] using congrArg Prod.snd (same i))⟩

private theorem align (a d : B → Palette) (T : Finset B) (ht : T.card ≤ 2)
    (size : ∀ x ∈ T, (a x).card = (d x).card)
    (pair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (a x ∩ a y).card = (d x ∩ d y).card) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ x ∈ T, (a x).map σ.toEmbedding = d x := by
  rcases show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega with h | h | h
  · exact ⟨Equiv.refl _, fun x hx => by simp [Finset.card_eq_zero.mp h] at hx⟩
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    have sx := size x (by simp)
    obtain ⟨σ, hs, _⟩ := alignPair _ _ _ _ sx sx (by simpa using sx)
    exact ⟨σ, by simpa using hs⟩
  obtain ⟨x, y, ne, rfl⟩ := Finset.card_eq_two.mp h
  obtain ⟨σ, ha, hb⟩ := alignPair _ _ _ _ (size x (by simp)) (size y (by simp))
    (pair x (by simp) y (by simp) ne)
  exact ⟨σ, by simp [ha,hb]⟩

/-- Glue the two colorings after matching their labels on the completed
separator. All real and virtual demands inside either piece are preserved. -/
theorem join (cut : Cut J S A D)
    (left : Labeling F (bond J (A ∩ D)) A)
    (right : Labeling F (bond J (A ∩ D)) D) : Labeling F J S := by
  obtain ⟨a, ha, ea⟩ := left
  obtain ⟨d, hd, ed⟩ := right
  have size (x) (h : x ∈ A ∩ D) : (d x).card = (a x).card := by
    obtain ⟨hx, dx⟩ := Finset.mem_inter.mp h
    rw [ha x hx, hd x dx]
  have pair (x) (hx : x ∈ A ∩ D) (y) (hy : y ∈ A ∩ D) (e : x ≠ y) :
      (d x ∩ d y).card = (a x ∩ a y).card := by
    have edge : (bond J (A ∩ D)).Adj x y := .inr ⟨e,hx,hy⟩
    obtain ⟨ax, dx⟩ := Finset.mem_inter.mp hx
    obtain ⟨ay, dy⟩ := Finset.mem_inter.mp hy
    rw [ed x dx y dy edge, ea x ax y ay edge]
  obtain ⟨σ, hs⟩ := align d a (A ∩ D) cut.small size pair
  let c (x : B) := if x ∈ A then a x else (d x).map σ.toEmbedding
  have l (x : B) (h : x ∈ A) : c x = a x := ite_eq_left h
  have r (x : B) (h : x ∈ D) : c x = (d x).map σ.toEmbedding := by
    by_cases hx : x ∈ A
    · exact (l x hx).trans (hs x (Finset.mem_inter.mpr ⟨hx,h⟩)).symm
    exact ite_eq_right hx
  refine ⟨c, ?_, ?_⟩
  · intro x hx
    rw [← cut.union, Finset.mem_union] at hx
    rcases hx with ax | dx
    · rw [l x ax, ha x ax]
    · rw [r x dx, Finset.card_map, hd x dx]
  intro x hx y hy e
  rcases cut.edge x hx y hy e with ⟨ax,ay⟩ | ⟨dx,dy⟩
  · rw [l x ax, l y ay, ea x ax y ay (.inl e)]
  rw [r x dx, r y dy, ← Finset.map_inter, Finset.card_map, ed x dx y dy (.inl e)]

theorem demand_symm (F : SimpleGraph B) (x y : B) : demand F x y = demand F y x := by
  unfold demand
  rw [adj_comm]

private theorem triple (ht : TriangleFree F) (x y z : B) :
    ∃ p q r : Palette, p.card = 2 ∧ q.card = 2 ∧ r.card = 2 ∧
      (p ∩ q).card = demand F x y ∧ (p ∩ r).card = demand F x z ∧
      (q ∩ r).card = demand F y z := by
  unfold demand
  by_cases h : F.Adj x y <;> by_cases i : F.Adj x z <;> by_cases j : F.Adj y z <;>
    simp only [h,i,j, ↓reduceIte]
  · exact (ht x y z h i j).elim
  · exact ⟨{0,1}, {2,3}, {2,4}, by decide⟩
  · exact ⟨{0,1}, {2,3}, {0,4}, by decide⟩
  · exact ⟨{0,1}, {2,3}, {0,2}, by decide⟩
  · exact ⟨{0,1}, {0,2}, {3,4}, by decide⟩
  · exact ⟨{0,1}, {0,2}, {2,3}, by decide⟩
  · exact ⟨{0,1}, {0,2}, {1,3}, by decide⟩
  · exact ⟨{0,1}, {0,2}, {0,3}, by decide⟩

/-- In a triangle with at least one virtual edge the three labels can always
be assigned, including the case of three virtual edges. -/
theorem small (ht : TriangleFree F) (hs : S.card ≤ 3) : Labeling F J S := by
  rcases show S.card ≤ 1 ∨ S.card = 2 ∨ S.card = 3 by omega with h | h | h
  · exact ⟨fun _ => {0,1}, fun _ _ => by exact (show ({0,1} : Palette).card = 2 by decide),
      fun x hx y hy e => (e.ne (Finset.card_le_one.mp h x hx y hy)).elim⟩
  · obtain ⟨x,y,xy,rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨p,q,_,hp,hq,_,pq,_⟩ := triple ht x y x
    let c (i : B) := if i = x then p else q
    have cx : c x = p := by simp [c]
    have cy : c y = q := by simp [c, xy.symm]
    refine ⟨c, by simp [cx,cy,hp,hq], ?_⟩
    have qp : (q ∩ p).card = demand F y x := by rw [Finset.inter_comm, demand_symm, pq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro i (rfl|rfl) j (rfl|rfl) e <;> first | exact (e.ne rfl).elim | simp_all only
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Finset.card_eq_three.mp h
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := triple ht x y z
  let c (i : B) := if i = x then p else if i = y then q else r
  have cx : c x = p := by simp [c]
  have cy : c y = q := by simp [c, xy.symm]
  have cz : c z = r := by simp [c, xz.symm, yz.symm]
  refine ⟨c, by simp [cx,cy,cz,hp,hq,hr], ?_⟩
  have qp : (q ∩ p).card = demand F y x := by rw [Finset.inter_comm, demand_symm, pq]
  have rp : (r ∩ p).card = demand F z x := by rw [Finset.inter_comm, demand_symm, pr]
  have rq : (r ∩ q).card = demand F z y := by rw [Finset.inter_comm, demand_symm, qr]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro i (rfl|rfl|rfl) j (rfl|rfl|rfl) e <;>
    first | exact (e.ne rfl).elim | simp_all only

theorem ofBuilt (ht : TriangleFree F) (h : Built J S) : Labeling F J S := by
  induction h with
  | small hs => exact small ht hs
  | join cut _ _ il ir => exact join cut il ir

/-- At every nonterminal step choose a separation of minimum order. -/
theorem ofCore [Fintype B] (ht : TriangleFree F) (core : CoreCase F) (piece : Piece F J S) :
    Labeling F J S := by
  induction S using Finset.strongInductionOn generalizing J with
  | _ S ih =>
    by_cases low : S.card ≤ 3
    · exact small ht low
    by_cases sep : ∃ a d, Cut J S a d
    · have ex : ∃ n, ∃ a d, Cut J S a d ∧ (a ∩ d).card = n := by
        obtain ⟨a,d,h⟩ := sep
        exact ⟨_,a,d,h,rfl⟩
      obtain ⟨a,d,h,hn⟩ := Nat.find_spec ex
      have hm : Minimum J S a d := by
        refine ⟨h, ?_⟩
        intro c e hc
        rw [hn]
        exact Nat.find_min' ex ⟨c,e,hc,rfl⟩
      exact join h (ih a h.left (Piece.left piece hm)) (ih d h.right (Piece.right piece hm))
    exact core J S piece ⟨by omega, fun a d h => sep ⟨a,d,h⟩⟩

/-- Assign one common color and one color of a proper four-coloring
when all edges of the piece are virtual. -/
theorem ofFourColor (h : ∀ x ∈ S, ∀ y ∈ S, ¬ F.Adj x y)
    (c : B → Fin 4) (col : ∀ x ∈ S, ∀ y ∈ S, J.Adj x y → c x ≠ c y) : Labeling F J S := by
  refine ⟨fun x => {0,(c x).succ}, ?_, ?_⟩
  · intro x _
    exact Finset.card_eq_two.mpr ⟨_, _, (Fin.succ_ne_zero (c x)).symm, rfl⟩
  intro x hx y hy e
  have t : ({0,(c x).succ} ∩ {0,(c y).succ} : Palette) = {0} := by
    ext i
    simp
    have ne := Fin.succ_inj.not.mpr (col x hx y hy e)
    grind
  simp [t,demand,h x hx y hy]

/-- Use the two colors of a label bijectively on any two-vertex bag.
Values on other bags are unconstrained. -/
theorem colors [Fintype B] {V : Type} [Fintype V] (b : V → B)
    (lab : Labeling F F Finset.univ) (T : Set B)
    (two : ∀ i ∈ T, Fintype.card {v // b v = i} = 2) :
    ∃ c : V → Fin 5, ∀ x y, b x ∈ T → b y ∈ T → (blowup F b).Adj x y → c x ≠ c y := by
  obtain ⟨a,ha,ea⟩ := lab
  have count (i : B) (hi : i ∈ T) : Fintype.card {v // b v = i} = Fintype.card ↥(a i) := by
    rw [Fintype.card_coe, ha i (Finset.mem_univ _), two i hi]
  let t (i : B) (hi : i ∈ T) := Fintype.equivOfCardEq (count i hi)
  let c (x : V) := if h : b x ∈ T then (t (b x) h ⟨x,rfl⟩).val else 0
  have eq (i : B) (hi : i ∈ T) (x : V) (hx : b x = i) :
      c x = (t i hi ⟨x,hx⟩).val := by
    subst i
    exact dite_eq_left hi
  refine ⟨c, ?_⟩
  intro x y hx hy e he
  rcases e.2 with same | ad
  · rw [eq _ hy x same, eq _ hy y rfl] at he
    exact e.1 (congrArg Subtype.val ((t _ hy).injective (Subtype.ext he)))
  have dis := ea _ (Finset.mem_univ _) _ (Finset.mem_univ _) ad
  rw [demand, ite_eq_left ad, Finset.card_eq_zero] at dis
  have ax : c x ∈ a (b x) := by rw [eq _ hx x rfl]; exact Subtype.property _
  have ay : c x ∈ a (b y) := by rw [he, eq _ hy y rfl]; exact Subtype.property _
  have m := Finset.mem_inter.mpr ⟨ax, ay⟩
  rw [dis] at m
  exact Finset.notMem_empty _ m

end HajosL4.Marked
