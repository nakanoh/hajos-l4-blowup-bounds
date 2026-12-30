module

public import Gadget
public import Realization
public import Lanes

/-!
## Expanding a marked connector to a six-clique subdivision

First expand each of the seven arms back into the original base. The sixth
arm must avoid the edge reserved for the seventh. Then use the two lanes in
each interior bag. The four pairs across the first two bags travel in two
matchings, except when all four have direct edges.
-/

open SimpleGraph
open scoped Classical
namespace HajosL4.Marked

variable {B V : Type} {F J K : SimpleGraph B} {S : Finset B} {b : V → B}

/-- Replacing every edge of a walk by a route in the same allowed vertex
set yields a route there, after extracting a simple path. -/
private theorem replaceRoute {x y : B} {P Q : B → Prop} (h : Route K x y P)
    (sub : ∀ z, P z → Q z)
    (edge : ∀ a d, K.Adj a d → (a = x ∨ a = y ∨ P a) → (d = x ∨ d = y ∨ P d) →
      Route F a d Q) : Route F x y Q := by
  let T : Set B := {z | z = x ∨ z = y ∨ Q z}
  let U (z : B) := z = x ∨ z = y ∨ P z
  have inc (z : B) (h : U z) : z ∈ T := h.imp id (Or.imp id (sub z))
  have lemma1 {a d : B} (p : K.Walk a d) (hs : ∀ z ∈ p.support, U z) :
      (F.induce T).Reachable ⟨a,inc _ (hs _ p.start_mem_support)⟩
        ⟨d,inc _ (hs _ p.end_mem_support)⟩ := by
    induction p with
    | nil => exact .rfl
    | @cons a v d e q ih =>
      have hq : ∀ z ∈ q.support, U z := fun z hz => hs z (by simp [hz])
      have ha := hs a (by simp)
      have hv := hq v q.start_mem_support
      obtain ⟨w,_,hw⟩ := edge a v e ha hv
      have subw (z) (hz : z ∈ w.support) : z ∈ T := by
        rcases hw z hz with rfl | rfl | r
        · exact inc _ ha
        · exact inc _ hv
        exact Or.inr (Or.inr r)
      exact (w.induce T subw).reachable.trans (ih hq)
  obtain ⟨p,_,hp⟩ := h
  obtain ⟨q,hq⟩ := (lemma1 p hp).exists_isPath
  let g : F.induce T →g F := (Embedding.induce T).toHom
  refine ⟨q.map g, hq.map Subtype.val_injective, ?_⟩
  intro z hz
  change z ∈ (q.map g).support at hz
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨w,_,rfl⟩ := hz
  exact w.property

private def src (i : Fin 7) : Fin 4 :=
  if i = 1 ∨ i = 3 then 1 else if i = 4 then 2 else 0
private def dst (i : Fin 7) : Fin 4 :=
  if i < 2 then 2 else if i < 5 then 3 else 1

private theorem uniquePair :
    ∀ i j : Fin 7, i ≠ 5 → j ≠ 5 →
      ((src i = src j ∧ dst i = dst j) ∨ (src i = dst j ∧ dst i = src j)) → i = j := by
  decide

private structure Arms (F : SimpleGraph B) (p : Fin 4 → B) where
  room : Fin 7 → B → Prop
  disjoint : ∀ i j z, room i z → room j z → i = j
  avoid : ∀ i z, room i z → ∀ a, z ≠ p a
  path : ∀ i, i = 5 → ¬ F.Adj (p 0) (p 1) → Route F (p (src i)) (p (dst i)) (room i)
  other : ∀ i, i ≠ 5 → Route F (p (src i)) (p (dst i)) (room i)

private theorem makeArms (r : Realization F J S) (p : Fin 4 → B)
    (hp : Function.Injective p) (ip : ∀ a, p a ∈ S)
    (adj : J.Adj (p 0) (p 1))
    (g : Gadget J S (p 0) (p 1) (p 2) (p 3) (F.Adj (p 0) (p 1))) :
    Nonempty (Arms F p) := by
  let I (i : Fin 7) (z : B) := ∃ h : i.val < 6, g.region ⟨i.val,h⟩ z
  have inS (i z) : I i z → z ∈ S := fun ⟨_,h⟩ => g.inside _ _ h
  have diff (i z) (h : I i z) (k : Fin 4) : z ≠ p k := by
    obtain ⟨_,h⟩ := h
    obtain ⟨ha,hb,hc,hd⟩ := g.avoid _ _ h
    fin_cases k <;> assumption
  let onArm (i : Fin 7) (z : B) := z = p (src i) ∨ z = p (dst i) ∨ I i z
  have within (i z) (h : onArm i z) : z ∈ S := by
    rcases h with rfl | rfl | h
    · exact ip _
    · exact ip _
    exact inS i z h
  have uniq (i j z) (h : I i z) (m : onArm j z) : i = j := by
    rcases m with e | e | ⟨_,m⟩
    · exact (diff i z h _ e).elim
    · exact (diff i z h _ e).elim
    obtain ⟨_,h⟩ := h
    exact Fin.ext (congrArg (Fin.val (n := 6)) (g.apart _ _ z h m))
  let valid (i : Fin 7) (a d : B) := onArm i a ∧ onArm i d ∧
    (i = 5 → s(a,d) ≠ s(p 0,p 1))
  have unique (a d : B) (ad : a ≠ d) (i j : Fin 7) (m : valid i a d) (n : valid j a d) :
      i = j := by
    by_cases h : I i a
    · exact uniq i j a h n.1
    by_cases k : I i d
    · exact uniq i j d k n.2.1
    by_cases l : I j a
    · exact (uniq j i a l m.1).symm
    by_cases o : I j d
    · exact (uniq j i d o m.2.1).symm
    have pairs (t : Fin 7) (v : valid t a d) (ha : ¬I t a) (hd : ¬I t d) :
        s(a,d) = s(p (src t),p (dst t)) := by
      have ma := v.1
      have md := v.2.1
      unfold onArm at ma md
      rw [Sym2.eq_iff]
      grind
    have mi := pairs i m h k
    have nj := pairs j n l o
    apply uniquePair i j (by intro e; subst i; exact m.2.2 rfl mi)
      (by intro e; subst j; exact n.2.2 rfl nj)
    simpa only [Sym2.eq_iff,hp.eq_iff] using mi.symm.trans nj
  let Q (i : Fin 7) (z : B) := I i z ∨
    ∃ a d, a ≠ d ∧ valid i a d ∧ r.region a d z
  have avoid (i z) (h : Q i z) (a) : z ≠ p a := by
    rcases h with h | ⟨c,d,_,_,m⟩
    · exact diff i z h a
    exact fun e => r.avoid c d z m (e.symm ▸ ip a)
  have apart (i j z) (h : Q i z) (k : Q j z) : i = j := by
    rcases h with h | ⟨a,d,ad,m,ra⟩ <;> rcases k with k | ⟨u,v,_,n,rb⟩
    · exact uniq i j z h (.inr (.inr k))
    · exact (r.avoid u v z rb (inS i z h)).elim
    · exact (r.avoid a d z ra (inS j z k)).elim
    rcases Sym2.eq_iff.mp (r.apart a d u v z ra rb) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact unique a d ad i j m n
    exact unique _ _ ad i j m ⟨n.2.1,n.1,fun hj e => n.2.2 hj (Sym2.eq_swap.trans e)⟩
  have liftEdge (i a d) (e : J.Adj a d) (h : valid i a d) : Route F a d (Q i) := by
    obtain ⟨w,hw,hs⟩ := r.route a (within i a h.1) d (within i d h.2.1) e
    exact ⟨w,hw,fun z hz => (hs z hz).imp id
      (Or.imp id (fun m => .inr ⟨a,d,e.ne,h,m⟩))⟩
  have normal (i : Fin 7) (ne : i ≠ 5) (q : Route J (p (src i)) (p (dst i)) (I i)) :
      Route F (p (src i)) (p (dst i)) (Q i) :=
    replaceRoute q (fun _ => .inl) (fun a d e ha hd =>
      liftEdge i a d e ⟨ha,hd,fun h => (ne h).elim⟩)
  have arm (i : Fin 7) (h : i.val < 6)
      (q : Route J (p (src i)) (p (dst i)) (g.region ⟨i.val,h⟩)) :
      Route J (p (src i)) (p (dst i)) (I i) := by
    obtain ⟨w,hw,hs⟩ := q
    exact ⟨w,hw,fun z hz => (hs z hz).imp id (Or.imp id (fun m => ⟨h,m⟩))⟩
  refine ⟨⟨Q,apart,avoid,?_,?_⟩⟩
  · rintro _ rfl no
    apply replaceRoute (g.uv no) (fun _ h => .inl ⟨by decide,h⟩)
    intro a d e ha hd
    have ea := deleteEdges_adj.mp e
    apply liftEdge 5 a d ea.1
    exact ⟨ha.imp id (Or.imp id (fun m => ⟨by decide,m⟩)),
      hd.imp id (Or.imp id (fun m => ⟨by decide,m⟩)),
      fun _ eq => ea.2 (Set.mem_singleton_iff.mpr eq)⟩
  intro i ne
  apply normal i ne
  fin_cases i
  · exact arm 0 (by decide) g.ux
  · exact arm 1 (by decide) g.vx
  · exact arm 2 (by decide) g.uy
  · exact arm 3 (by decide) g.vy
  · exact arm 4 (by decide) g.xy
  · exact (ne rfl).elim
  · exact Route.direct adj

/-- A copy of one arm using a fixed lane except at the two endpoints. -/
private theorem channel (t : B → Fin 2 → V) (bt : ∀ a j, b (t a j) = a)
    {x y : B} (xy : x ≠ y) (c d j : Fin 2)
    {P : B → Prop} (h : Route F x y P) {Q : V → Prop}
    (sub : ∀ z, P (b z) → z = t (b z) j → Q z) :
    Route (blowup F b) (t x c) (t y d) Q := by
  let s (a : B) := if a = x then t a c else if a = y then t a d else t a j
  have bs (a : B) : b (s a) = a := by unfold s; split_ifs <;> exact bt _ _
  let g : F →g blowup F b :=
    ⟨s,fun {u v} e => crossAdj (by rw [bs,bs]; exact e)⟩
  have inj : Function.Injective g := fun u v e => (bs u).symm.trans ((congrArg b e).trans (bs v))
  have gx : g x = t x c := by change s x = _; simp [s]
  have gy : g y = t y d := by change s y = _; simp [s,xy.symm]
  rw [← gx, ← gy]
  obtain ⟨w,hw,hs⟩ := h
  refine ⟨w.map g,hw.map inj,?_⟩
  intro z hz
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨a,ha,rfl⟩ := hz
  by_cases ax : a = x
  · exact .inl (congrArg g ax)
  by_cases ay : a = y
  · exact .inr (.inl (congrArg g ay))
  refine .inr (.inr (sub (s a) ?_ ?_))
  · rw [bs]; exact ((hs a ha).resolve_left ax).resolve_left ay
  · rw [bs]; simp [s,ax,ay]

private def bag (i : Fin 6) : Fin 4 :=
  if i < 2 then 0 else if i < 4 then 1 else if i = 4 then 2 else 3

private def rank (i : Fin 6) : Fin 2 :=
  if i = 1 ∨ i = 3 then 1 else 0

private def tag (i : Fin 7) (j : Fin 2) : Sym2 (Fin 6) :=
  let a : Fin 6 := if j = 0 then 0 else 1
  let d : Fin 6 := if j = 0 then 2 else 3
  let e : Fin 6 := if j = 0 then 3 else 2
  if i = 0 then s(a,4) else if i = 1 then s(d,4) else
  if i = 2 then s(a,5) else if i = 3 then s(d,5) else
  if i = 4 then s(4,5) else if i = 5 then s(a,d) else s(a,e)

private theorem rank_inj : ∀ i j : Fin 6, bag i = bag j → rank i = rank j → i = j := by
  decide

private theorem distinct : ∀ i : Fin 7, src i ≠ dst i := by decide

private theorem realizeArms (ht : Thick b) (p : Fin 4 → B)
    (hp : Function.Injective p) (arms : Arms F p) : TK (blowup F b) 6 := by
  obtain ⟨t,bt,it⟩ := sections ht
  let f (a : Fin 6) := t (p (bag a)) (rank a)
  have bf (a) : b (f a) = p (bag a) := bt _ _
  have inj : Function.Injective f := by
    intro a d eq
    have h := hp ((bf a).symm.trans ((congrArg b eq).trans (bf d)))
    unfold f at eq
    rw [h] at eq
    exact rank_inj a d h (it _ eq)
  let P (a d : Fin 6) (z : V) := ∃ i j, s(a,d) = tag i j ∧
    arms.room i (b z) ∧ z = t (b z) j
  have route (i : Fin 7) (j : Fin 2) (a d : Fin 6)
      (ha : bag a = src i) (hd : bag d = dst i) (match' : s(a,d) = tag i j) :
      Route (blowup F b) (f a) (f d) (P a d) := by
    by_cases real : F.Adj (p (src i)) (p (dst i))
    · exact Route.direct (crossAdj (by rw [bf,bf,ha,hd]; exact real))
    have q : Route F (p (src i)) (p (dst i)) (arms.room i) := by
      by_cases h : i = 5
      · subst i; exact arms.path 5 rfl real
      exact arms.other i h
    unfold f
    rw [ha,hd]
    exact channel t bt (hp.ne (distinct i)) _ _ j q
      (fun z hz e => ⟨i,j,match',hz,e⟩)
  have same (a d : Fin 6) (ne : a ≠ d) (eq : bag a = bag d) :
      Route (blowup F b) (f a) (f d) (P a d) :=
    Route.direct ⟨inj.ne ne,.inl (by rw [bf,bf,eq])⟩
  have forward (a d : Fin 6) (lt : a < d) : Route (blowup F b) (f a) (f d) (P a d) := by
    fin_cases a <;> fin_cases d <;> try contradiction
    · exact same 0 1 (by decide) rfl
    · exact route 5 0 0 2 rfl rfl rfl
    · exact route 6 0 0 3 rfl rfl rfl
    · exact route 0 0 0 4 rfl rfl rfl
    · exact route 2 0 0 5 rfl rfl rfl
    · exact route 6 1 1 2 rfl rfl rfl
    · exact route 5 1 1 3 rfl rfl rfl
    · exact route 0 1 1 4 rfl rfl rfl
    · exact route 2 1 1 5 rfl rfl rfl
    · exact same 2 3 (by decide) rfl
    · exact route 1 0 2 4 rfl rfl rfl
    · exact route 3 0 2 5 rfl rfl rfl
    · exact route 1 1 3 4 rfl rfl rfl
    · exact route 3 1 3 5 rfl rfl rfl
    · exact route 4 0 4 5 rfl rfl rfl
  apply assemble 6 (by simp) f inj P
  · intro a d ne
    rcases lt_or_gt_of_ne ne with h | h
    · exact forward a d h
    exact (forward d a h).flip (fun z ⟨i,j,m,l⟩ => ⟨i,j,Sym2.eq_swap.trans m,l⟩)
  · rintro a d c ⟨i,_,_,h,_⟩
    exact arms.avoid i _ h _ (bf c)
  · rintro a d c e z ⟨i,j,mi,hi,ej⟩ ⟨k,l,mk,hk,el⟩
    have eq := arms.disjoint i k _ hi hk
    have eq' := it _ (ej.symm.trans el)
    subst k l
    exact mi.trans mk.symm

/-- Expand a connector and use the two guaranteed vertices in each bag. -/
public theorem expand (r : Realization F J S) (ht : Thick b) {u v x y : B}
    (hu : u ∈ S) (hv : v ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (nd : [u,v,x,y].Nodup) (adj : J.Adj u v)
    (g : Gadget J S u v x y (F.Adj u v)) : TK (blowup F b) 6 := by
  let p (i : Fin 4) := if i = 0 then u else if i = 1 then v else if i = 2 then x else y
  have ip (i : Fin 4) : p i ∈ S := by unfold p; split_ifs <;> assumption
  have hp : Function.Injective p := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
    intro a d e
    fin_cases a <;> fin_cases d <;> simp [p] at e ⊢ <;> grind
  obtain ⟨arms⟩ := makeArms r p hp ip adj g
  exact realizeArms ht p hp arms

end HajosL4.Marked
