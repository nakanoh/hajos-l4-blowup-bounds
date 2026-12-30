module

public import Model

/-!
## The order-four local connectivity lemma in separator form

For each edge, delete that edge and ask whether at most two other vertices
can separate its ends. If this always works, every induced subgraph has a
vertex of degree at most three. The proof uses a clique in which low degrees
are allowed. On removing one clique vertex we repair lost incidences by
joining each affected outside vertex to its first missing clique neighbor.
-/

open SimpleGraph Finset
open scoped Classical

namespace HajosL4.Marked

variable {B : Type} {S K L : Finset B} {J : SimpleGraph B} {x y w : B}

/-- The only edge between the exclusive sides is allowed to be x y. -/
@[expose] public def EdgeSplit (J : SimpleGraph B) (S : Finset B) (x y : B) : Prop :=
  ∃ A D : Finset B, A ∪ D = S ∧ (A ∩ D).card ≤ 2 ∧
    x ∈ A ∧ x ∉ D ∧ y ∈ D ∧ y ∉ A ∧
    ∀ a ∈ S, ∀ d ∈ S, J.Adj a d → a ∈ A → a ∉ D → d ∈ D → d ∉ A →
      a = x ∧ d = y

private def Wall (J : SimpleGraph B) (S : Finset B) (x y : B) : Prop :=
  ∃ (T : Finset B) (P : B → Prop), T.card ≤ 2 ∧
    x ∉ T ∧ y ∉ T ∧ P x ∧ ¬P y ∧
    ∀ a ∈ S, ∀ d ∈ S, a ∉ T → d ∉ T → J.Adj a d → P a → ¬P d →
      a = x ∧ d = y

private theorem toWall {U : Finset B} (sub : U ⊆ S) (h : EdgeSplit J S x y) :
    Wall J U x y := by
  obtain ⟨A,D,cover,n,ax,dx,dy,ay,cross⟩ := h
  refine ⟨A ∩ D,fun z => z ∈ A,n,fun e => dx (mem_inter.mp e).2,
    fun e => ay (mem_inter.mp e).1,ax,ay,?_⟩
  intro a ha d hd za _ adj pa pd
  refine cross a (sub ha) d (sub hd) adj pa (fun e => za (mem_inter.mpr ⟨pa,e⟩)) ?_ pd
  exact (mem_union.mp (show d ∈ A ∪ D from cover.symm ▸ sub hd)).resolve_left pd

private def Complete (J : SimpleGraph B) (L : Finset B) :=
  ∀ a ∈ L, ∀ d ∈ L, a ≠ d → J.Adj a d

private def High (J : SimpleGraph B) (S K : Finset B) :=
  ∀ a ∈ S, a ∉ K → 4 ≤ (S.filter (J.Adj a)).card

private def Thin (J : SimpleGraph B) (S K : Finset B) :=
  ∀ x ∈ S, ∀ y ∈ S, x ∉ K → y ∉ K → J.Adj x y → Wall J S x y

private theorem extendClique (ks : K ⊆ S) (cl : Complete J K) :
    ∃ L, K ⊆ L ∧ L ⊆ S ∧ Complete J L ∧
      ∀ a ∈ S, a ∉ L → ∃ z ∈ L, ¬J.Adj a z := by
  let C := S.powerset.filter (fun U => K ⊆ U ∧ Complete J U)
  have ne : C.Nonempty := ⟨K,mem_filter.mpr ⟨mem_powerset.mpr ks,Subset.refl _,cl⟩⟩
  obtain ⟨L,hl,large⟩ := exists_max_image C Finset.card ne
  obtain ⟨ls,kl,c⟩ := mem_filter.mp hl
  refine ⟨L,kl,mem_powerset.mp ls,c,?_⟩
  intro a ha na
  by_contra! all
  have more : insert a L ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha (mem_powerset.mp ls)),
      kl.trans (subset_insert _ _),?_⟩
    intro b hb d hd ne
    rcases mem_insert.mp hb with rfl|ib <;> rcases mem_insert.mp hd with rfl|id
    · exact (ne rfl).elim
    · exact all _ id
    · exact (all _ ib).symm
    · exact c _ ib _ id ne
  have := large _ more
  rw [card_insert_of_notMem na] at this
  omega

/-- At most two common neighbors may lie outside the ends of a split edge. -/
private theorem fewCommon (cut : Wall J S x y) (hx : x ∈ S) (hy : y ∈ S)
    (U : Finset B) (sub : U ⊆ S)
    (co : ∀ a ∈ U, a ≠ x → a ≠ y → J.Adj x a ∧ J.Adj y a) : U.card ≤ 4 := by
  obtain ⟨T,P,n,tx,ty,px,py,sep⟩ := cut
  have h : U ⊆ insert x (insert y T) := by
    intro a ha
    by_contra z
    simp only [mem_insert,not_or] at z
    obtain ⟨xa,ya⟩ := co a ha z.1 z.2.1
    by_cases pa : P a
    · exact z.1 (sep _ (sub ha) _ hy z.2.2 ty ya.symm pa py).1
    · exact z.2.1 (sep _ hx _ (sub ha) tx z.2.2 xa px pa).2
  have := card_le_card h
  have := card_insert_le x (insert y T)
  have := card_insert_le y T
  omega

/-- If the exterior of a maximal clique is independent, every edge
outside the original clique already has three common neighbors. -/
private theorem independentEnd (ls : L ⊆ S) (kl : K ⊆ L) (cl : Complete J L)
    (miss : ∀ a ∈ S, a ∉ L → ∃ z ∈ L, ¬J.Adj a z) (hi : High J S K)
    (ind : ∀ a ∈ S, ∀ d ∈ S, a ∉ L → d ∉ L → ¬J.Adj a d)
    (hx : x ∈ S) (hy : y ∈ S) (nx : x ∉ K)
    (adj : J.Adj x y) (cut : Wall J S x y) : False := by
  have nbr (u : B) (hu : u ∈ S) (nu : u ∉ L) (v : B) (hv : v ∈ S)
      (e : J.Adj u v) : v ∈ L := by
    by_contra no
    exact ind u hu v hv nu no e
  have many (u : B) (hu : u ∈ S) (nu : u ∉ K) :
      5 ≤ (insert u (S.filter (J.Adj u))).card := by
    rw [card_insert_of_notMem (by simp)]
    exact Nat.succ_le_succ (hi u hu nu)
  by_cases lx : x ∈ L
  · by_cases ly : y ∈ L
    · have low := fewCommon cut hx hy L ls
        (fun a ha ax ay => ⟨cl _ lx _ ha ax.symm,cl _ ly _ ha ay.symm⟩)
      by_cases sub : S ⊆ L
      · have h := card_le_card ((insert_subset hx (filter_subset (J.Adj x) S)).trans sub)
        exact (show ¬5 ≤ 4 by decide) ((many x hx nx).trans (h.trans low))
      obtain ⟨u,hu,nu⟩ := not_subset.mp sub
      obtain ⟨z,hz,uz⟩ := miss u hu nu
      have small : insert z (S.filter (J.Adj u)) ⊆ L := insert_subset hz (by
        intro v hv
        exact nbr u hu nu v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
      have h := (card_le_card small).trans low
      rw [card_insert_of_notMem (fun e => uz (mem_filter.mp e).2)] at h
      have := hi u hu (fun e => nu (kl e))
      omega
    · have ny : y ∉ K := fun e => ly (kl e)
      have low := fewCommon cut hx hy _ (insert_subset hy (filter_subset (J.Adj y) S)) (by
        intro a ha ax ay
        have ha' := mem_filter.mp ((mem_insert.mp ha).resolve_left ay)
        exact ⟨cl _ lx _ (nbr y hy ly a ha'.1 ha'.2) ax.symm,ha'.2⟩)
      exact (show ¬5 ≤ 4 by decide) ((many y hy ny).trans low)
  · have ly := nbr x hx lx y hy adj
    have low := fewCommon cut hx hy _ (insert_subset hx (filter_subset (J.Adj x) S)) (by
      intro a ha ax ay
      have ha' := mem_filter.mp ((mem_insert.mp ha).resolve_left ax)
      exact ⟨ha'.2,cl _ ly _ (nbr x hx lx a ha'.1 ha'.2) ay.symm⟩)
    exact (show ¬5 ≤ 4 by decide) ((many x hx nx).trans low)

/-- The fixed ranking is shared by every vertex that needs repair. -/
private def Added (J : SimpleGraph B) (S L : Finset B) (w : B) (r : B → ℕ) (a d : B) : Prop :=
  a ∈ S ∧ a ∉ L ∧ J.Adj a w ∧ d ∈ L ∧ ¬J.Adj a d ∧
    ∀ z ∈ L, ¬J.Adj a z → r d ≤ r z

private def repair (J : SimpleGraph B) (S L : Finset B) (w : B) (r : B → ℕ) :
    SimpleGraph B where
  Adj a d := J.Adj a d ∨ Added J S L w r a d ∨ Added J S L w r d a
  symm := by
    constructor
    rintro a d (e|e|e)
    · exact .inl e.symm
    · exact .inr (.inr e)
    · exact .inr (.inl e)
  loopless := ⟨by
    rintro a (e|e|e)
    · exact e.ne rfl
    · exact e.2.1 e.2.2.2.1
    · exact e.2.1 e.2.2.2.1⟩

private theorem repairHigh (r : B → ℕ) (ls : L ⊆ S) (kl : K ⊆ L) (ws : w ∈ S)
    (miss : ∀ a ∈ S, a ∉ L → ∃ z ∈ L, ¬J.Adj a z) (hi : High J S K) :
    High (repair J S L w r) (S.erase w) (L.erase w) := by
  intro a ha na
  obtain ⟨aw,sa⟩ := mem_erase.mp ha
  have out : a ∉ L := fun e => na (mem_erase.mpr ⟨aw,e⟩)
  have big := hi a sa (fun e => out (kl e))
  let N := S.filter (J.Adj a)
  let D := (S.erase w).filter ((repair J S L w r).Adj a)
  have incl : N.erase w ⊆ D := by
    intro i p
    obtain ⟨iw,ip⟩ := mem_erase.mp p
    obtain ⟨si,ai⟩ := mem_filter.mp ip
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨iw,si⟩,.inl ai⟩
  by_cases e : J.Adj a w
  · let A := L.filter (fun v => ¬J.Adj a v)
    obtain ⟨d,ld,neg⟩ := miss _ sa out
    have ne : A.Nonempty := ⟨d,mem_filter.mpr ⟨ld,neg⟩⟩
    obtain ⟨z,p,min⟩ := exists_min_image A r ne
    obtain ⟨lz,nz⟩ := mem_filter.mp p
    have zw : z ≠ w := fun h => nz (h.symm ▸ e)
    have add : Added J S L w r a z :=
      ⟨sa,out,e,lz,nz,fun i li no => min i (mem_filter.mpr ⟨li,no⟩)⟩
    have zd : z ∈ D := mem_filter.mpr ⟨mem_erase.mpr ⟨zw,ls lz⟩,.inr (.inl add)⟩
    have h := card_le_card (insert_subset zd incl)
    have zz : z ∉ N.erase w := fun p => nz (mem_filter.mp (mem_erase.mp p).2).2
    have wn : w ∈ N := mem_filter.mpr ⟨ws,e⟩
    rw [card_insert_of_notMem zz, card_erase_of_mem wn] at h
    change 4 ≤ N.card at big
    change 4 ≤ D.card
    omega
  · rw [erase_eq_of_notMem (show w ∉ N from fun p => e (mem_filter.mp p).2)] at incl
    exact big.trans (card_le_card incl)

/-- If the deleted vertex was in the separator, replace it by the
first surviving clique vertex. Any added edge whose target survives
this replacement has a source adjacent to a surviving clique vertex. -/
private theorem replaceCut {T : Finset B} {r : B → ℕ} (inj : Function.Injective r)
    (n : T.card ≤ 2) (tx : x ∉ T) (ty : y ∉ T) (nx : x ∉ L) (ny : y ∉ L)
    (J : SimpleGraph B) (S : Finset B) (w : B) (wl : w ∈ L) :
    ∃ U : Finset B, U.card ≤ 2 ∧ x ∉ U ∧ y ∉ U ∧
      (∀ v ∈ S.erase w, v ∉ U → v ∉ T) ∧
      ∀ a d, Added J S L w r a d → d ∈ S.erase w → d ∉ U →
        ∃ t ∈ L, t ∉ T ∧ J.Adj a t := by
  by_cases wt : w ∈ T
  · by_cases ne : (L \ T).Nonempty
    · obtain ⟨z,hz,small⟩ := exists_min_image _ r ne
      obtain ⟨lz,tz⟩ := mem_sdiff.mp hz
      refine ⟨insert z (T.erase w),?_,?_,?_,?_,?_⟩
      · have h := card_insert_le z (T.erase w)
        rw [card_erase_of_mem wt] at h
        omega
      · exact fun h => (mem_insert.mp h).elim (fun e => nx (e.symm ▸ lz))
          (fun p => tx (mem_erase.mp p).2)
      · exact fun h => (mem_insert.mp h).elim (fun e => ny (e.symm ▸ lz))
          (fun p => ty (mem_erase.mp p).2)
      · exact fun v hv no t => no (mem_insert.mpr (.inr (mem_erase.mpr ⟨(mem_erase.mp hv).1,t⟩)))
      intro a d ad hd no
      obtain ⟨_,_,_,ld,_,least⟩ := ad
      have td : d ∉ T := fun t =>
        no (mem_insert.mpr (.inr (mem_erase.mpr ⟨(mem_erase.mp hd).1,t⟩)))
      refine ⟨z,lz,tz,?_⟩
      by_contra az
      have h := inj (le_antisymm (least z lz az) (small d (mem_sdiff.mpr ⟨ld,td⟩)))
      exact no (mem_insert.mpr (.inl h))
    · exact ⟨T,n,tx,ty,fun _ _ h => h,fun _ d ad _ td =>
        (ne ⟨d,mem_sdiff.mpr ⟨ad.2.2.2.1,td⟩⟩).elim⟩
  · refine ⟨T,n,tx,ty,fun _ _ h => h,?_⟩
    intro a d ad _ _
    exact ⟨w,wl,wt,ad.2.2.1⟩

private theorem repairThin {r : B → ℕ} (inj : Function.Injective r)
    (ls : L ⊆ S) (kl : K ⊆ L) (cl : Complete J L) (wl : w ∈ L)
    (thin : Thin J S K) : Thin (repair J S L w r) (S.erase w) (L.erase w) := by
  intro x hx y hy nx ny adj
  obtain ⟨xw,sx⟩ := mem_erase.mp hx
  obtain ⟨yw,sy⟩ := mem_erase.mp hy
  have lx : x ∉ L := fun h => nx (mem_erase.mpr ⟨xw,h⟩)
  have ly : y ∉ L := fun h => ny (mem_erase.mpr ⟨yw,h⟩)
  have old : J.Adj x y := by
    rcases adj with e | e | e
    · exact e
    · exact (ly e.2.2.2.1).elim
    · exact (lx e.2.2.2.1).elim
  obtain ⟨T,P,n,tx,ty,px,py,sep⟩ := thin x sx y sy (fun h => lx (kl h)) (fun h => ly (kl h)) old
  obtain ⟨U,m,ux,uy,remain,bridge⟩ := replaceCut inj n tx ty lx ly J S w wl
  have agrees (a t : B) (sa : a ∈ S) (lt : t ∈ L)
      (ta : a ∉ T) (tt : t ∉ T) (e : J.Adj a t) : P a ↔ P t := by
    constructor
    · intro ha
      by_contra ht
      have eq := (sep a sa t (ls lt) ta tt e ha ht).2
      exact ly (eq ▸ lt)
    · intro ht
      by_contra ha
      have eq := (sep t (ls lt) a sa tt ta e.symm ht ha).1
      exact lx (eq ▸ lt)
  have same (a d : B) (ha : a ∈ S.erase w) (hd : d ∈ S.erase w)
      (ua : a ∉ U) (ud : d ∉ U) (e : Added J S L w r a d) : P a ↔ P d := by
    obtain ⟨t,lt,tt,at'⟩ := bridge a d e hd ud
    refine (agrees a t e.1 lt (remain a ha ua) tt at').trans ?_
    by_cases eq : t = d
    · rw [eq]
    · exact agrees t d (ls lt) e.2.2.2.1 tt (remain _ hd ud) (cl _ lt _ e.2.2.2.1 eq)
  refine ⟨U,P,m,ux,uy,px,py,?_⟩
  intro a ha d hd ua ud edge pa pd
  rcases edge with e | e | e
  · exact sep _ (mem_erase.mp ha).2 _ (mem_erase.mp hd).2 (remain _ ha ua)
      (remain _ hd ud) e pa pd
  · exact (pd ((same _ _ ha hd ua ud e).mp pa)).elim
  · exact (pd ((same _ _ hd ha ud ua e).mpr pa)).elim

/-- Stronger induction with low degrees permitted on a specified clique. -/
private theorem noExterior [Fintype B] (S : Finset B) (J : SimpleGraph B) (K : Finset B)
    (ks : K ⊆ S) (cl : Complete J K) (hi : High J S K) (thin : Thin J S K) :
    ∀ x ∈ S, ∀ y ∈ S, x ∉ K → y ∉ K → ¬J.Adj x y := by
  induction S using Finset.strongInductionOn generalizing J K with
  | _ S ih =>
    intro x hx y hy nx ny xy
    obtain ⟨L,kl,ls,cl',miss⟩ := extendClique ks cl
    by_cases ind : ∀ a ∈ S, ∀ d ∈ S, a ∉ L → d ∉ L → ¬J.Adj a d
    · exact independentEnd ls kl cl' miss hi ind hx hy nx xy (thin x hx y hy nx ny xy)
    push Not at ind
    obtain ⟨a,sa,d,sd,la,ld,ad⟩ := ind
    obtain ⟨w,lw,_⟩ := miss a sa la
    let r := fun i : B => (Fintype.equivFin B i).val
    have inj : Function.Injective r := fun i j e =>
      (Fintype.equivFin B).injective (Fin.ext e)
    have emb : L.erase w ⊆ S.erase w := erase_subset_erase _ ls
    have c : Complete (repair J S L w r) (L.erase w) := fun i li j lj ne =>
      .inl (cl' _ (mem_erase.mp li).2 _ (mem_erase.mp lj).2 ne)
    have ha : a ∈ S.erase w := mem_erase.mpr ⟨fun eq => la (eq.symm ▸ lw),sa⟩
    have hd : d ∈ S.erase w := mem_erase.mpr ⟨fun eq => ld (eq.symm ▸ lw),sd⟩
    exact ih _ (erase_ssubset (ls lw)) _ _ emb c (repairHigh r ls kl (ls lw) miss hi)
      (repairThin inj ls kl cl' lw thin) a ha d hd (fun e => la (mem_erase.mp e).2)
      (fun e => ld (mem_erase.mp e).2) (.inl ad)

/-- Every nonempty induced piece has a vertex of degree at most three. -/
public theorem lowDegree [Fintype B] (J : SimpleGraph B) (S : Finset B)
    (h : ∀ x ∈ S, ∀ y ∈ S, J.Adj x y → EdgeSplit J S x y)
    (U : Finset B) (sub : U ⊆ S) (ne : U.Nonempty) :
    ∃ x ∈ U, (U.filter (J.Adj x)).card ≤ 3 := by
  by_contra! high
  have hi : High J U ∅ := fun x hx _ => high x hx
  have thin : Thin J U ∅ :=
    fun x hx y hy _ _ adj => toWall sub (h x (sub hx) y (sub hy) adj)
  obtain ⟨a,ha⟩ := ne
  have many : 0 < (U.filter (J.Adj a)).card := lt_trans (by decide) (high a ha)
  obtain ⟨d,hd⟩ := card_pos.mp many
  obtain ⟨ud,ad⟩ := mem_filter.mp hd
  exact noExterior U J ∅ (empty_subset _) (by simp [Complete]) hi thin a ha d ud
    (notMem_empty _) (notMem_empty _) ad

/-- Greedy four-coloring in reverse order of deletion. -/
public theorem fourColor [Fintype B] (J : SimpleGraph B) (S : Finset B)
    (h : ∀ x ∈ S, ∀ y ∈ S, J.Adj x y → EdgeSplit J S x y) :
    ∃ c : B → Fin 4, ∀ x ∈ S, ∀ y ∈ S, J.Adj x y → c x ≠ c y := by
  suffices all : ∀ U ⊆ S, ∃ c : B → Fin 4, ∀ x ∈ U, ∀ y ∈ U, J.Adj x y → c x ≠ c y from
    all S (Subset.refl _)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro sub
    by_cases ne : U.Nonempty
    · obtain ⟨x,hx,deg⟩ := lowDegree J S h U sub ne
      obtain ⟨c,col⟩ := ih _ (erase_ssubset hx) ((erase_subset _ _).trans sub)
      have lt : ((U.filter (J.Adj x)).image c).card < (univ : Finset (Fin 4)).card :=
        card_image_le.trans_lt (by rw [card_univ,Fintype.card_fin]; omega)
      obtain ⟨a,_,fresh⟩ := exists_mem_notMem_of_card_lt_card lt
      have avoid (y : B) (hy : y ∈ U) (e : J.Adj x y) : c y ≠ a :=
        fun eq => fresh (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,e⟩,eq⟩)
      refine ⟨fun z => if z = x then a else c z, ?_⟩
      intro y hy z hz yz
      by_cases ey : y = x
      · subst y
        simpa [yz.ne.symm] using (avoid z hz yz).symm
      by_cases ez : z = x
      · subst z
        simpa [ey] using avoid y hy yz.symm
      simpa [ey,ez] using col _ (mem_erase.mpr ⟨ey,hy⟩) _ (mem_erase.mpr ⟨ez,hz⟩) yz
    · exact ⟨fun _ => 0, fun x hx => (ne ⟨x,hx⟩).elim⟩

end HajosL4.Marked
