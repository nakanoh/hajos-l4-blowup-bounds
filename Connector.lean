module

public import Gadget
public import ArmJoin
public import Marked

/-!
## A connector between alternate paths in a three-connected piece

We first shrink each reserved region to the support of its chosen path.
Start a search from all vertices of the first support, through unused
vertices only. If it never encounters a different support, the two ends
of the alternate paths would form a cut. Split each of the two paths
met by the connector at its corresponding contact.
-/

open SimpleGraph Finset
open scoped Classical
namespace HajosL4.Marked

variable {B : Type} {J : SimpleGraph B} {S : Finset B} {u v : B} {real : Prop}

private theorem routeOfWalk {G : SimpleGraph B} {x y : B} {Q : B → Prop}
    (p : G.Walk x y) (h : ∀ z ∈ p.support, z = x ∨ z = y ∨ Q z) : Route G x y Q :=
  ⟨p.bypass,p.bypass_isPath,fun z hz => h z (p.support_bypass_subset_support hz)⟩

private theorem bridge (conn : ThreeConnected J S) (adj : J.Adj u v)
    (r : Fin 3 → Finset B) (inside : ∀ i z, z ∈ r i → z ∈ S ∧ z ≠ u ∧ z ≠ v)
    (apart : ∀ i j z, z ∈ r i → z ∈ r j → i = j)
    (r0 : (r 0).Nonempty) (r1 : (r 1).Nonempty) :
    ∃ j ≠ (0 : Fin 3), ∃ x ∈ r 0, ∃ y ∈ r j,
      Route J x y (fun z => z ∈ S ∧ z ≠ u ∧ z ≠ v ∧ ∀ i, z ∉ r i) := by
  let free (z : B) := z ∈ S ∧ z ≠ u ∧ z ≠ v ∧ ∀ i, z ∉ r i
  let P (w : B) := ∃ x ∈ r 0, ∃ p : J.Walk x w, ∀ z ∈ p.support, z = x ∨ free z
  have init (x : B) (hx : x ∈ r 0) : P x :=
    ⟨x,hx,.nil, by simp⟩
  by_contra no
  have step (w z : B) (pw : P w) (e : J.Adj w z) (iz : z ∈ S)
      (zu : z ≠ u) (zv : z ≠ v) : P z := by
    obtain ⟨x,hx,p,hp⟩ := pw
    by_cases hit : ∃ j, z ∈ r j
    · obtain ⟨j,hj⟩ := hit
      by_cases nj : j = 0
      · subst j; exact init z hj
      exfalso
      apply no
      refine ⟨j,nj,x,hx,z,hj,routeOfWalk (p.concat e) ?_⟩
      intro t ht
      rw [Walk.support_concat,List.mem_append,List.mem_singleton] at ht
      exact ht.elim (fun m => (hp _ m).imp id Or.inr) (fun eq => .inr (.inl eq))
    refine ⟨x,hx,p.concat e,?_⟩
    intro t ht
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at ht
    rcases ht with tm|rfl
    · exact hp _ tm
    · exact .inr ⟨iz,zu,zv,fun i hi => hit ⟨i,hi⟩⟩
  obtain ⟨x,hx⟩ := r0
  obtain ⟨y,hy⟩ := r1
  obtain ⟨xs,xu,xv⟩ := inside _ _ hx
  obtain ⟨ys,yu,yv⟩ := inside _ _ hy
  have ny : ¬P y := by
    rintro ⟨z,hz,p,h⟩
    rcases h _ p.end_mem_support with rfl|q
    · exact (show (0 : Fin 3) ≠ 1 by decide) (apart _ _ _ hz hy)
    · exact q.2.2.2 _ hy
  let A := S.filter (fun z => z = u ∨ z = v ∨ P z)
  let D := S.filter (fun z => z = u ∨ z = v ∨ ¬ P z)
  apply conn.2 A D
  refine ⟨⟨filter_subset _ _,fun sub => ?_⟩,⟨filter_subset _ _,fun sub => ?_⟩,?_,?_,?_⟩
  · simpa [A,yu,yv,ny] using sub ys
  · simpa [D,xu,xv,init x hx] using sub xs
  · ext z
    simp only [A,D,mem_union,mem_filter]
    by_cases q : P z <;> simp [q] <;> exact fun h _ => h
  · suffices h : A ∩ D ⊆ ({u,v} : Finset B) by
      simpa [adj.ne] using card_le_card h
    intro z hz
    simp only [A,D,mem_inter,mem_filter] at hz
    simp only [mem_insert,mem_singleton]
    by_cases q : P z
    · exact hz.2.2.imp_right (fun e => e.resolve_right (not_not.mpr q))
    · exact hz.1.2.imp_right (fun e => e.resolve_right q)
  intro i hi j hj ij
  simp only [A,D,mem_filter]
  have next (a d : B) (ha : P a) (ad : J.Adj a d) (hd : d ∈ S) :
      d = u ∨ d = v ∨ P d :=
    or_iff_not_imp_left.mpr (fun du => or_iff_not_imp_left.mpr (step a d ha ad hd du))
  by_cases pi : P i
  · exact .inl ⟨⟨hi,.inr (.inr pi)⟩,⟨hj,next _ _ pi ij hj⟩⟩
  by_cases pj : P j
  · exact .inl ⟨⟨hi,next _ _ pj ij.symm hi⟩,⟨hj,.inr (.inr pj)⟩⟩
  exact .inr ⟨⟨hi,.inr (.inr pi)⟩,⟨hj,.inr (.inr pj)⟩⟩

private def OnPath (J : SimpleGraph B) (u v : B) (R : Finset B) :=
  ∃ a b, J.Adj u a ∧ J.Adj v b ∧
    ∃ p : J.Walk a b, p.IsPath ∧ ∀ z, z ∈ R ↔ z ∈ p.support

private theorem halve {R : Finset B} {x : B} (pR : OnPath J u v R) (ix : x ∈ R) :
    ∃ A C : B → Prop, (∀ z, A z → z ∈ R ∧ z ≠ x) ∧ (∀ z, C z → z ∈ R ∧ z ≠ x) ∧
      (∀ z, A z → C z → False) ∧ Route J u x A ∧ Route J v x C := by
  obtain ⟨a,b,ua,vb,p,hp,hR⟩ := pR
  have hx := (hR _).mp ix
  let l := p.takeUntil x hx
  let r := p.dropUntil x hx
  let A (z : B) := z ∈ l.support ∧ z ≠ x
  let C (z : B) := z ∈ r.support ∧ z ≠ x
  refine ⟨A,C,fun z h => ⟨(hR z).mpr (p.support_takeUntil_subset_support hx h.1),h.2⟩,
    fun z h => ⟨(hR z).mpr (p.support_dropUntil_subset_support hx h.1),h.2⟩,?_,?_,?_⟩
  · intro z az cz
    have nd : (l.append r).support.Nodup := by
      rw [show l.append r = p from p.take_spec hx]
      exact hp.support_nodup
    rw [Walk.support_append,List.nodup_append] at nd
    exact nd.2.2 _ az.1 _ ((r.mem_support_iff.mp cz.1).resolve_left cz.2) rfl
  · apply routeOfWalk (Walk.cons ua l)
    intro z hz
    rw [Walk.support_cons,List.mem_cons] at hz
    exact hz.imp_right fun h => or_iff_not_imp_left.mpr fun n => ⟨h,n⟩
  · apply routeOfWalk (Walk.cons vb r.reverse)
    intro z hz
    rw [Walk.support_cons,Walk.support_reverse,List.mem_cons,List.mem_reverse] at hz
    exact hz.imp_right fun h => or_iff_not_imp_left.mpr fun n => ⟨h,n⟩



private theorem redirect {R : Finset B} (pR : OnPath J u v R)
    (avoid : ∀ z ∈ R, z ≠ u ∧ z ≠ v) :
    Route (J.deleteEdges {s(u,v)}) u v (· ∈ R) := by
  obtain ⟨a,b,ua,vb,p,_,hr⟩ := pR
  have au := avoid a ((hr a).mpr p.start_mem_support)
  have bv := avoid b ((hr b).mpr p.end_mem_support)
  let H := J.deleteEdges {s(u,v)}
  have ha : H.Adj u a := by
    refine deleteEdges_adj.mpr ⟨ua,?_⟩
    simp [au.1,au.2]
  have hb : H.Adj b v := by
    refine deleteEdges_adj.mpr ⟨vb.symm,?_⟩
    simp [bv.1,bv.2]
  have hs : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
    intro e he
    rw [show H = J.deleteEdges {s(u,v)} from rfl,edgeSet_deleteEdges]
    refine ⟨p.edges_subset_edgeSet he,?_⟩
    intro eq
    change e = s(u,v) at eq
    subst e
    exact (avoid u ((hr u).mpr (p.fst_mem_support_of_mem_edges he))).1 rfl
  apply routeOfWalk ((Walk.cons ha (p.transfer H hs)).concat hb)
  intro z hz
  rw [Walk.support_concat,Walk.support_cons,Walk.support_transfer,
    List.mem_append,List.mem_cons,List.mem_singleton] at hz
  exact hz.elim (fun h => h.imp_right (fun m => Or.inr ((hr z).mpr m))) (fun e => .inr (.inl e))


/-- With a real edge two alternate paths suffice. When the edge is
virtual, a third path supplies the two additional lanes. -/
public theorem connector (conn : ThreeConnected J S) (_hu : u ∈ S) (_hv : v ∈ S)
    (adj : J.Adj u v) (r : Fin 3 → Finset B)
    (inside : ∀ i z, z ∈ r i → z ∈ S ∧ z ≠ u ∧ z ≠ v)
    (apart : ∀ i j z, z ∈ r i → z ∈ r j → i = j)
    (paths : ∀ i, (i ≠ 2 ∨ ¬ real) → ∃ a ∈ r i, ∃ b ∈ r i,
      J.Adj u a ∧ J.Adj v b ∧ Route J a b (· ∈ r i)) :
    ∃ x ∈ S, ∃ y ∈ S, [u,v,x,y].Nodup ∧ Nonempty (Gadget J S u v x y real) := by
  have shrink (i : Fin 3) : ∃ T ⊆ r i,
      ((i ≠ 2 ∨ ¬real) → T.Nonempty) ∧ (T.Nonempty → OnPath J u v T) := by
    by_cases need : i ≠ 2 ∨ ¬real
    · obtain ⟨a,ia,b,ib,ua,vb,p,hp,h⟩ := paths i need
      refine ⟨p.support.toFinset,?_,fun _ => ⟨a,List.mem_toFinset.mpr p.start_mem_support⟩,
        fun _ => ⟨a,b,ua,vb,p,hp,fun _ => List.mem_toFinset⟩⟩
      intro z hz
      rcases h z (List.mem_toFinset.mp hz) with rfl|rfl|l
      · exact ia
      · exact ib
      · exact l
    exact ⟨∅,empty_subset _,fun h => (need h).elim, fun h => (not_nonempty_empty h).elim⟩
  choose t sub nonempty valid using shrink
  have loc (i z) (h : z ∈ t i) := inside i z (sub i h)
  have sep (i j z) (a : z ∈ t i) (b : z ∈ t j) := apart i j z (sub i a) (sub j b)
  obtain ⟨j,nj,x,ix,y,iy,xy⟩ := bridge conn adj t loc sep
    (nonempty 0 (.inl (by decide))) (nonempty 1 (.inl (by decide)))
  obtain ⟨xs,xu,xv⟩ := loc _ _ ix
  obtain ⟨ys,yu,yv⟩ := loc _ _ iy
  have nxy : x ≠ y := by rintro rfl; exact nj (sep _ _ _ iy ix)
  refine ⟨x,xs,y,ys,by simp [adj.ne,xu.symm,xv.symm,yu.symm,yv.symm,nxy],?_⟩
  obtain ⟨A,C,a,c,ac,ux,vx⟩ := halve (valid _ ⟨x,ix⟩) ix
  obtain ⟨D,E,d,e,de,uy,vy⟩ := halve (valid _ ⟨y,iy⟩) iy
  have ex : ∃ k : Fin 3, k ≠ 0 ∧ j ≠ k := by
    by_cases h : j = 1
    · subst j; exact ⟨2, by decide⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨k,nk,jk⟩ := ex
  exact armJoin t loc sep j k nj nk jk ix iy A C D E a c d e ac de ux vx uy vy xy
    (fun h => redirect (valid k (nonempty k (.inr h))) (fun z hz => (loc k z hz).2))

end HajosL4.Marked
