module

public import SmallCritical
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
## A six-coloring over five bags

Assume consecutive bags in cyclic order are nonadjacent. Use consecutive
intervals of colors modulo six. Padding the last bag to reach total weight
twelve gives the interval starts used in the proof. The same starts work
without the padding, so vertices need neither insertion nor removal.
-/

open SimpleGraph Finset
open scoped Classical

namespace HajosL4

set_option maxHeartbeats 1200000 in
public theorem fivePaint {V B : Type} [Fintype V] [Fintype B]
    (F : SimpleGraph B) (b : V → B) (ht : Thick b) (nv : Fintype.card V ≤ 12)
    (a c d e f : B) (nd : [a,c,d,e,f].Nodup)
    (ac : Fᶜ.Adj a c) (cd : Fᶜ.Adj c d) (de : Fᶜ.Adj d e)
    (ef : Fᶜ.Adj e f) (fa : Fᶜ.Adj f a) :
    ∃ p : V → ℕ, ∀ x, b x ∈ ({a,c,d,e,f} : Finset B) →
      p x < 6 ∧ ∀ y, b y ∈ ({a,c,d,e,f} : Finset B) →
        (blowup F b).Adj x y → p x ≠ p y := by
  let w (i : B) := Fintype.card {x // b x = i}
  let t (i : B) := Fintype.equivFin {x // b x = i}
  let r (x : V) : ℕ := (t (b x) ⟨x,rfl⟩).val
  have rlt (x : V) : r x < w (b x) := (t _ ⟨x,rfl⟩).isLt
  have uniq (x y : V) (be : b x = b y) (eq : r x = r y) : x = y := by
    have go (i j : B) (hi : b x = i) (hj : b y = j) (ij : i = j)
        (same : (t i ⟨x,hi⟩).val = (t j ⟨y,hj⟩).val) : x = y := by
      cases ij
      exact congrArg Subtype.val ((t _).injective (Fin.ext same))
    exact go _ _ rfl rfl be eq
  have low (i : B) : 2 ≤ w i := by
    obtain ⟨x,y,hx,hy,h⟩ := ht i
    exact Fintype.one_lt_card_iff.mpr ⟨⟨x,hx⟩,⟨y,hy⟩,fun eq => h (congrArg Subtype.val eq)⟩
  have la := low a
  have lc := low c
  have ld := low d
  have le' := low e
  have lf := low f
  have tot : ∑ i : B, w i = Fintype.card V := by
    have total : (univ : Finset V).card =
        ∑ i : B, (univ.filter (fun x => b x = i)).card :=
      card_eq_sum_card_fiberwise (f := b) (fun _ _ => mem_univ _)
    simpa [w,Fintype.card_subtype] using total.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at nd
  obtain ⟨⟨hac,had,hae,haf⟩,⟨hcd,hce,hcf⟩,⟨hde,hdf⟩,⟨hef,_⟩⟩ := nd
  have wt : w a + w c + w d + w e + w f ≤ 12 := by
    have s : ∑ i ∈ ({a,c,d,e,f} : Finset B), w i ≤ ∑ i : B, w i :=
      sum_le_sum_of_subset (subset_univ _)
    rw [tot] at s
    simpa [hac,had,hae,haf,hcd,hce,hcf,hde,hdf,hef,add_assoc] using s.trans nv
  let off (i : B) : ℕ :=
    if i = a then 0 else if i = c then 6 - w c - w e else if i = d then w a
    else if i = e then 6 - w e else w a + w d
  have oa : off a = 0 := by simp [off]
  have oc : off c = 6 - w c - w e := by simp [off,Ne.symm hac]
  have od : off d = w a := by simp [off,Ne.symm had,Ne.symm hcd]
  have oe : off e = 6 - w e := by simp [off,Ne.symm hae,Ne.symm hce,Ne.symm hde]
  have of' : off f = w a + w d := by simp [off,Ne.symm haf,Ne.symm hcf,Ne.symm hdf,Ne.symm hef]
  let p (x : V) := (r x + off (b x)) % 6
  refine ⟨p, fun x hx => ⟨Nat.mod_lt _ (by decide), ?_⟩⟩
  intro y hy adj eq
  have rx := rlt x
  have ry := rlt y
  simp only [mem_insert,mem_singleton] at hx hy
  unfold p at eq
  rcases adj.2 with same | edge
  · have ne : r x ≠ r y := fun h => adj.ne (uniq x y same h)
    rw [← same] at ry eq
    rcases hx with h|h|h|h|h <;> rw [h] at rx ry eq <;>
      simp only [oa,oc,od,oe,of'] at eq <;> omega
  · rcases hx with h|h|h|h|h <;> rcases hy with j|j|j|j|j <;>
      rw [h] at rx <;> rw [j] at ry <;> rw [h,j] at edge eq <;>
      first
      | exact edge.ne rfl
      | exact ac.2 edge
      | exact ac.2 edge.symm
      | exact cd.2 edge
      | exact cd.2 edge.symm
      | exact de.2 edge
      | exact de.2 edge.symm
      | exact ef.2 edge
      | exact ef.2 edge.symm
      | exact fa.2 edge
      | exact fa.2 edge.symm
      | simp only [oa,oc,od,oe,of'] at eq; omega

end HajosL4
