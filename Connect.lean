module

public import FlowProof
public import Mader
public import Marked

/-!
## Linkages for a distinguished edge of a three-connected piece

Delete the two endpoints and use their two open neighborhoods in the
remainder as terminal sets. Two disjoint links always exist. A third
exists when the distinguished edge has no split of order at most two.
-/

open SimpleGraph Finset
open scoped Classical

namespace HajosL4.Marked
open HajosL4.Flow

variable {B : Type} {J : SimpleGraph B} {S T : Finset B} {u v : B}

private theorem noBarrier (conn : ThreeConnected J S) (size : T.card ≤ 2) (P : B → Prop)
    (hu : u ∈ S) (hv : v ∈ S) (tu : u ∉ T) (tv : v ∉ T) (pu : P u) (pv : ¬P v)
    (closed : ∀ a ∈ S, ∀ d ∈ S, a ∉ T → d ∉ T → J.Adj a d → P a → ¬P d → False) :
    False := by
  let A := S.filter (fun z => z ∈ T ∨ P z)
  let D := S.filter (fun z => z ∈ T ∨ ¬P z)
  have cross (a : B) (ha : a ∈ S) (d : B) (hd : d ∈ S) (ad : J.Adj a d)
      (pa : P a) (pd : ¬P d) : a ∈ T ∨ d ∈ T := by
    by_contra! e
    exact closed a ha d hd e.1 e.2 ad pa pd
  apply conn.2 A D
  refine ⟨⟨filter_subset _ _, fun h => ?_⟩,⟨filter_subset _ _,fun h => ?_⟩,?_,?_,?_⟩
  · exact (mem_filter.mp (h hv)).2.elim tv pv
  · exact (mem_filter.mp (h hu)).2.elim tu (fun e => e pu)
  · ext z
    simp only [A,D,mem_union,mem_filter]
    grind
  · refine (card_le_card ?_).trans size
    intro z hz
    simp only [A,D,mem_inter,mem_filter] at hz
    grind
  · intro a ha d hd ad
    simp only [A,D,mem_filter,ha,hd,true_and]
    have := cross a ha d hd ad
    have := cross d hd a ha ad.symm
    grind

private theorem largeBarrier (conn : ThreeConnected J S) (hu : u ∈ S) (hv : v ∈ S)
    (tu : u ∉ T) (tv : v ∉ T) (P : B → Prop) (pu : P u) (pv : ¬P v)
    (cross : ∀ a ∈ S, ∀ d ∈ S, a ∉ T → d ∉ T → J.Adj a d → P a → ¬P d →
      a = u ∧ d = v) : 2 ≤ T.card := by
  by_contra! small
  have bound := card_insert_le u (insert v T)
  have vt := card_insert_le v T
  have ut := card_insert_le u T
  have big := conn.1
  obtain ⟨w,hw,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert u (insert v T)).card < S.card by omega)
  simp only [mem_insert,not_or] at out
  by_cases pw : P w
  · apply noBarrier conn (show (insert u T).card ≤ 2 by omega) P hw hv
      (by simp [out.1,out.2.2]) (by simp [tv,show v ≠ u from fun e => pv (e.symm ▸ pu)]) pw pv
    intro a ha d hd ta td ad pa pd
    simp only [mem_insert,not_or] at ta td
    exact ta.1 (cross _ ha _ hd ta.2 td.2 ad pa pd).1
  · apply noBarrier conn (show (insert v T).card ≤ 2 by omega) P hu hw
      (by simp [tu,show u ≠ v from fun e => pv (e ▸ pu)]) (by simp [out.2.1,out.2.2]) pu pw
    intro a ha d hd ta td ad pa pd
    simp only [mem_insert,not_or] at ta td
    exact td.1 (cross _ ha _ hd ta.2 td.2 ad pa pd).2

private theorem splitOfBarrier (hu : u ∈ S) (hv : v ∈ S) (tu : u ∉ T) (tv : v ∉ T)
    (size : T.card ≤ 2) (P : B → Prop) (pu : P u) (pv : ¬P v)
    (cross : ∀ a ∈ S, ∀ d ∈ S, a ∉ T → d ∉ T → J.Adj a d → P a → ¬P d →
      a = u ∧ d = v) : EdgeSplit J S u v := by
  let A := S.filter (fun z => z ∈ T ∨ P z)
  let D := S.filter (fun z => z ∈ T ∨ ¬P z)
  refine ⟨A,D,?_,?_,by simp [A,hu,pu],by simp [D,tu,pu],by simp [D,hv,pv],by simp [A,tv,pv],?_⟩
  · ext z
    simp only [A,D,mem_union,mem_filter]
    grind
  · refine (card_le_card ?_).trans size
    intro z hz
    simp only [A,D,mem_inter,mem_filter] at hz
    grind
  · intro a ha d hd ad la na rd nd
    simp only [A,D,mem_filter,ha,hd,true_and] at la na rd nd
    exact cross _ ha _ hd (by grind) (by grind) ad (by grind) (by grind)

private noncomputable def middle (S : Finset B) (u v : B) : Finset B :=
  S.filter (fun z => z ≠ u ∧ z ≠ v)

private theorem safeLinks (J : SimpleGraph B) (S : Finset B) (u v : B)
    (conn : ThreeConnected J S) (hu : u ∈ S) (hv : v ∈ S) (adj : J.Adj u v)
    (k : ℕ) (hk : k ≤ 3) (extra : 2 < k → ¬EdgeSplit J S u v) :
    Safe (((middle S u v) ×ˢ (middle S u v)).filter (fun e => J.Adj e.1 e.2))
      (middle S u v) ((middle S u v).filter (J.Adj u)) ((middle S u v).filter (J.Adj v)) k := by
  intro T sub P left right no
  have tu : u ∉ T := fun e => (mem_filter.mp (sub e)).2.1 rfl
  have tv : v ∉ T := fun e => (mem_filter.mp (sub e)).2.2 rfl
  let Q (a : B) := a = u ∨ a ≠ v ∧ P a
  have qu : Q u := .inl rfl
  have qv : ¬Q v := fun h => h.elim adj.ne.symm (fun q => q.1 rfl)
  have cross : ∀ a ∈ S, ∀ d ∈ S, a ∉ T → d ∉ T → J.Adj a d → Q a → ¬Q d →
      a = u ∧ d = v := by
    intro a ha d hd ta td ad qa qd
    have du : d ≠ u := fun e => qd (.inl e)
    by_cases au : a = u
    · refine ⟨au,?_⟩
      by_contra dv
      have h : d ∈ middle S u v := mem_filter.mpr ⟨hd,du,dv⟩
      exact qd (.inr ⟨dv,left d (mem_filter.mpr ⟨h,au ▸ ad⟩) td⟩)
    obtain ⟨av,pa⟩ := qa.resolve_left au
    have am : a ∈ middle S u v := mem_filter.mpr ⟨ha,au,av⟩
    by_cases dv : d = v
    · exact (right a (mem_filter.mpr ⟨am,dv ▸ ad.symm⟩) ta pa).elim
    have dm : d ∈ middle S u v := mem_filter.mpr ⟨hd,du,dv⟩
    exact (no a am d dm (mem_filter.mpr ⟨mem_product.mpr ⟨am,dm⟩,ad⟩) ta td pa
      (fun pd => qd (.inr ⟨dv,pd⟩))).elim
  have low := largeBarrier conn hu hv tu tv Q qu qv cross
  by_contra! bad
  exact extra (by omega) (splitOfBarrier hu hv tu tv (by omega) Q qu qv cross)

public theorem connect (J : SimpleGraph B) (S : Finset B) (u v : B)
    (conn : ThreeConnected J S) (hu : u ∈ S) (hv : v ∈ S) (adj : J.Adj u v)
    (real : Prop) (sep : ¬real → ¬ EdgeSplit J S u v) :
    ∃ r : Fin 3 → Finset B, (∀ i z, z ∈ r i → z ∈ S ∧ z ≠ u ∧ z ≠ v) ∧
    (∀ i j z, z ∈ r i → z ∈ r j → i = j) ∧
    (∀ i, (i ≠ 2 ∨ ¬ real) → ∃ a ∈ r i, ∃ b ∈ r i,
      J.Adj u a ∧ J.Adj v b ∧ Route J a b (· ∈ r i)) := by
  let k : ℕ := if real then 2 else 3
  have hk : k ≤ 3 := by unfold k; split <;> decide
  have no : 2 < k → ¬EdgeSplit J S u v := fun h => sep (by
    intro hr
    simp [k,hr] at h)
  have safe := safeLinks J S u v conn hu hv adj k hk no
  obtain ⟨R,inR,disj,links⟩ := menger J _ _ _ k (filter_subset _ _) (filter_subset _ _) safe
  let r (i : Fin 3) := if h : i.val < k then R ⟨i.val,h⟩ else ∅
  refine ⟨r,?_,?_,?_⟩
  · intro i z hz
    unfold r at hz
    split at hz
    · exact mem_filter.mp (inR _ hz)
    · exact (notMem_empty _ hz).elim
  · intro i j z hi hj
    unfold r at hi hj
    split at hi <;> split at hj
    · exact Fin.ext (congrArg (@Fin.val k) (disj _ _ z hi hj))
    all_goals simp_all only [notMem_empty]
  · intro i hi
    have lt : i.val < k := by
      unfold k
      split
      · rename_i hr
        have ne := hi.resolve_right (fun h => h hr)
        omega
      · exact i.isLt
    obtain ⟨a,ha,b,hb,route⟩ := links ⟨i.val,lt⟩
    have mem : a ∈ R ⟨i.val,lt⟩ ∧ b ∈ R ⟨i.val,lt⟩ := by
      obtain ⟨ia,ib,_⟩ := route
      exact ⟨ia,ib⟩
    rw [show r i = R ⟨i.val,lt⟩ by simp [r,lt]]
    exact ⟨a,mem.1,b,mem.2,(mem_filter.mp ha).2,(mem_filter.mp hb).2,route.route⟩

end HajosL4.Marked
