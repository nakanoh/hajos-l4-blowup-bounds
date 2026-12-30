module

public import SmallCritical
public import Lanes

/-! Six bags with an induced five-cycle in the complement. -/

open SimpleGraph Finset
open scoped Classical

namespace HajosL4

private def pick (a d : Fin 7) (i : Fin 2) : Fin 7 := if i = 0 then a else d

set_option maxHeartbeats 1600000 in
public theorem wheelCase {V B : Type} [Fintype V] [Fintype B] (F : SimpleGraph B)
    (b : V → B) (ht : Thick b) (nv : Fintype.card V ≤ 12) (S : Finset B)
    (deg : ∀ a ∈ S, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Fᶜ.Adj a x → Fᶜ.Adj a y → Fᶜ.Adj a z →
      x = y ∨ x = z ∨ y = z)
    (a c d e f : B) (ia : a ∈ S) (ic : c ∈ S) (id : d ∈ S) (ie : e ∈ S)
    (if' : f ∈ S) (nd : [a,c,d,e,f].Nodup) (ac : Fᶜ.Adj a c) (cd : Fᶜ.Adj c d)
    (de : Fᶜ.Adj d e) (ef : Fᶜ.Adj e f) (fa : Fᶜ.Adj f a)
    (big : ¬ S ⊆ ({a,c,d,e,f} : Finset B)) :
    (blowup F b).Colorable 7 ∧ TK (blowup F b) 7 := by
  obtain ⟨z,iz,out⟩ := not_subset.mp big
  have full : [z,a,c,d,e,f].Nodup := List.nodup_cons.mpr ⟨by simpa using out,nd⟩
  let T := [z,a,c,d,e,f].toFinset
  have size : T.card = 6 := List.toFinset_card_of_nodup full
  have six : Fintype.card B = 6 := le_antisymm (sixBase b ht nv) (size ▸ card_le_univ T)
  have casesB (x : B) : x = z ∨ x = a ∨ x = c ∨ x = d ∨ x = e ∨ x = f := by
    have hx : x ∈ T := (eq_univ_of_card _ (size.trans six.symm)).symm ▸ mem_univ x
    simpa [T] using hx
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at full
  constructor
  · let p (x : B) : Fin 2 → Fin 7 :=
      if x = z then pick 5 6 else if x = a then pick 0 1 else if x = c then pick 1 2
      else if x = d then pick 2 3 else if x = e then pick 3 4 else pick 4 0
    have pz : p z = pick 5 6 := by simp [p]
    have pa : p a = pick 0 1 := by unfold p; grind
    have pc : p c = pick 1 2 := by unfold p; grind
    have pd : p d = pick 2 3 := by unfold p; grind
    have pe : p e = pick 3 4 := by unfold p; grind
    have pf : p f = pick 4 0 := by unfold p; grind
    have inj (x : B) : Function.Injective (p x) := by
      unfold Function.Injective
      rcases casesB x with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [pz,pa,pc,pd,pe,pf] <;> decide +kernel
    have apart (x y : B) (h : F.Adj x y) : ∀ i j, p x i ≠ p y j := by
      rcases casesB x with rfl|rfl|rfl|rfl|rfl|rfl <;>
        rcases casesB y with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first
        | exact (h.ne rfl).elim
        | exact (ac.2 h).elim
        | exact (ac.2 h.symm).elim
        | exact (cd.2 h).elim
        | exact (cd.2 h.symm).elim
        | exact (de.2 h).elim
        | exact (de.2 h.symm).elim
        | exact (ef.2 h).elim
        | exact (ef.2 h.symm).elim
        | exact (fa.2 h).elim
        | exact (fa.2 h.symm).elim
        | simp only [pz,pa,pc,pd,pe,pf]; decide +kernel
    let rank (i : B) := Fintype.equivFinOfCardEq (sixFibres b ht nv six i)
    let color (x : V) := p (b x) (rank (b x) ⟨x,rfl⟩)
    refine ⟨Coloring.mk color ?_⟩
    intro x y edge eq
    rcases edge.2 with he|he
    · have rule (i j : B) (hi : b x = i) (hj : b y = j) (ij : i = j)
          (hnum : p i (rank i ⟨x,hi⟩) = p j (rank j ⟨y,hj⟩)) : x = y := by
        cases ij
        exact congrArg Subtype.val ((rank _).injective (inj _ hnum))
      exact edge.ne (rule _ _ rfl rfl he eq)
    · exact apart _ _ he _ _ eq
  · have link {u v w t : B} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (ht' : t ∈ S)
        (uv : Fᶜ.Adj u v) (uw : Fᶜ.Adj u w) (ut : u ≠ t) (vw : v ≠ w)
        (vt : v ≠ t) (wt : w ≠ t) : F.Adj u t := by
      by_contra no
      exact ((deg _ hu _ hv _ hw _ ht' uv uw ⟨ut,no⟩).resolve_left vw).elim vt wt
    apply wheelTK F b ht a d f c e z
    · exact link ia ic if' id ac fa.symm (by grind) (by grind) (by grind) (by grind)
    · exact link id ic ie if' cd.symm de (by grind) (by grind) (by grind) (by grind)
    · exact link if' ia ie ic fa ef.symm (by grind) (by grind) (by grind) (by grind)
    · exact link ic ia id ie ac.symm cd (by grind) (by grind) (by grind) (by grind)
    · exact link ie id if' ia de.symm ef (by grind) (by grind) (by grind) (by grind)
    · exact (link ia ic if' iz ac fa.symm (by grind) (by grind) (by grind) (by grind)).symm
    · exact (link id ic ie iz cd.symm de (by grind) (by grind) (by grind) (by grind)).symm
    · exact (link if' ia ie iz fa ef.symm (by grind) (by grind) (by grind) (by grind)).symm
    · exact (link ic ia id iz ac.symm cd (by grind) (by grind) (by grind) (by grind)).symm
    · exact (link ie id if' iz de.symm ef (by grind) (by grind) (by grind) (by grind)).symm
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      grind

end HajosL4
