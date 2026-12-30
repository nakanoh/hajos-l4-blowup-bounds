module

public import Six

/-!
## Triangle-free bases of order at most six

When some vertex has at least two neighbors, those neighbors are independent
and at most three vertices lie outside its closed neighborhood. The latter
induce a complete bipartite graph plus isolates. The labels on the two parts
can be chosen so that every neighbor of the center has two colors left.
-/

open SimpleGraph Finset
open scoped Classical
namespace HajosL4
open Marked

variable {B V : Type} [Fintype B] {F : SimpleGraph B}

private theorem labelMatching
    (m : ∀ x y z, F.Adj x y → F.Adj x z → y = z) :
    Labeling F F Finset.univ := by
  let r := Fintype.equivFin B
  let left (x : B) := ∃ y, F.Adj x y ∧ r x < r y
  let c (x : B) : Palette := if left x then {0,1} else {2,3}
  have opposite (x y : B) (h : F.Adj x y) : left x ↔ r x < r y := by
    constructor
    · rintro ⟨z, hz, e⟩
      rwa [m _ _ _ hz h] at e
    exact fun p => ⟨y,h,p⟩
  refine ⟨c,fun x _ => ?_,fun x _ y _ h => ?_⟩
  · unfold c; split <;> decide
  · unfold c
    simp only [demand,ite_eq_left h,opposite x y h,opposite y x h.symm]
    rcases lt_or_gt_of_ne (r.injective.ne h.ne) with p|p
    · rw [ite_eq_left p,ite_eq_right p.not_gt]
      decide
    · rw [ite_eq_right p.not_gt,ite_eq_left p]
      decide

omit [Fintype B] in
/-- On three or fewer vertices any two edges meet. A fixed edge therefore
identifies both parts of the nontrivial component. -/
private theorem splitOutside (tf : TriangleFree F) (u : B)
    (T : Finset B) (small : T.card ≤ 3)
    (covers : ∀ x y, ¬ F.Adj u x → ¬ F.Adj u y → F.Adj x y → x ∈ T ∧ y ∈ T) :
    ∃ L R : B → Prop, (∀ i j, L i → R j → F.Adj i j) ∧
      (∀ x y, ¬ F.Adj u x → ¬ F.Adj u y → F.Adj x y →
        (L x ∧ R y) ∨ (L y ∧ R x)) := by
  by_cases edge : ∃ v ∈ T, ∃ w ∈ T, F.Adj v w
  · obtain ⟨v,hv,w,hw,vw⟩ := edge
    let L (i : B) := i ∈ T ∧ F.Adj i w
    let R (i : B) := i ∈ T ∧ F.Adj i v
    have meet (x y : B) (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y) :
        x = v ∨ x = w ∨ y = v ∨ y = w := by
      by_contra! h
      have sub : ({x,y,v,w} : Finset B) ⊆ T := by simp [insert_subset_iff,hx,hy,hv,hw]
      have lot := card_le_card sub
      simp [ne,h.1,h.2.1,h.2.2.1,h.2.2.2,vw.ne] at lot
      omega
    refine ⟨L,R,?_,?_⟩
    · rintro i j ⟨hi,iw⟩ ⟨hj,jv⟩
      have ne : i ≠ j := by rintro rfl; exact tf i v w jv iw vw
      rcases meet i j hi hj ne with rfl|rfl|rfl|rfl
      · exact jv.symm
      · exact (iw.ne rfl).elim
      · exact (jv.ne rfl).elim
      · exact iw
    · intro x y nox noy xy
      obtain ⟨hx,hy⟩ := covers x y nox noy xy
      rcases meet x y hx hy xy.ne with rfl|rfl|rfl|rfl
      · exact .inl ⟨⟨hx,vw⟩,⟨hy,xy.symm⟩⟩
      · exact .inr ⟨⟨hy,xy.symm⟩,⟨hx,vw.symm⟩⟩
      · exact .inr ⟨⟨hy,vw⟩,⟨hx,xy⟩⟩
      · exact .inl ⟨⟨hx,xy⟩,⟨hy,vw.symm⟩⟩
  refine ⟨fun _ => False, fun _ => False, fun _ _ p => p.elim, ?_⟩
  intro x y nox noy xy
  have h := covers x y nox noy xy
  exact (edge ⟨x,h.1,y,h.2,xy⟩).elim


public theorem tinyLabels (tf : TriangleFree F) (nb : Fintype.card B ≤ 6) :
    Labeling F F Finset.univ := by
  by_cases m : ∀ x y z, F.Adj x y → F.Adj x z → y = z
  · exact labelMatching m
  push Not at m
  obtain ⟨u,a,b,ua,ub,ab⟩ := m
  let T := univ \ ({u,a,b} : Finset B)
  have sm : T.card ≤ 3 := by
    rw [show T = univ \ ({u,a,b} : Finset B) from rfl,card_sdiff_of_subset (subset_univ _)]
    simp [ua.ne,ub.ne,ab]
    omega
  have off {x y : B} (hx : ¬ F.Adj u x) (hy : ¬ F.Adj u y) (h : F.Adj x y) : x ∈ T := by
    have xu : x ≠ u := by rintro rfl; exact hy h
    have xa : x ≠ a := by rintro rfl; exact hx ua
    have xb : x ≠ b := by rintro rfl; exact hx ub
    simp [T,xu,xa,xb]
  obtain ⟨L,R,cross,cover⟩ := splitOutside tf u T sm
    (fun _ _ hx hy h => ⟨off hx hy h,off hy hx h.symm⟩)
  let sees (x : B) := ∃ y, F.Adj x y ∧ L y
  let c (x : B) : Palette :=
    if F.Adj u x then (if sees x then {3,4} else {2,4})
    else if L x then {0,2} else if R x then {1,3} else {0,1}
  have excludes {x : B} (h : R x) : ¬L x := fun p => (cross _ _ p h).ne rfl
  have across (x y : B) (hx : F.Adj u x) (hy : ¬F.Adj u y) (h : F.Adj x y) :
      (c x ∩ c y).card = 0 := by
    unfold c
    rw [ite_eq_left hx,ite_eq_right hy]
    by_cases l : L y
    · rw [ite_eq_left l,ite_eq_left (show sees x from ⟨y,h,l⟩)]
      decide
    rw [ite_eq_right l]
    by_cases r : R y
    · have n : ¬sees x := by
        rintro ⟨w,e,lw⟩
        exact tf x w y e h (cross _ _ lw r)
      rw [ite_eq_left r,ite_eq_right n]
      decide
    rw [ite_eq_right r]
    split <;> decide
  refine ⟨c,fun x _ => ?_,fun x _ y _ h => ?_⟩
  · unfold c
    split_ifs <;> decide
  rw [demand,ite_eq_left h]
  by_cases hx : F.Adj u x
  · exact across x y hx (fun hy => tf u x y hx hy h) h
  by_cases hy : F.Adj u y
  · rw [inter_comm]; exact across y x hy hx h.symm
  unfold c
  rw [ite_eq_right hx,ite_eq_right hy]
  rcases cover _ _ hx hy h with ⟨lx,ry⟩ | ⟨ly,rx⟩
  · rw [ite_eq_left lx,ite_eq_right (excludes ry),ite_eq_left ry]
    decide
  · rw [ite_eq_left ly,ite_eq_right (excludes rx),ite_eq_left rx]
    decide

public theorem sixSmall [Fintype V] (F : SimpleGraph B) (b : V → B) (ht : Thick b)
    (nb : Fintype.card B ≤ 6) (hc : ((6 : ℕ) : ℕ∞) ≤ (blowup F b).chromaticNumber) :
    TK (blowup F b) 6 :=
  sixViaLabels ht (fun _ tf => tinyLabels tf nb) hc

end HajosL4
