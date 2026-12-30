module

public import Color
public import Lanes

/-! A minimal obstruction at six must already be present in the doubled base. -/
@[expose] public section

open SimpleGraph
open scoped Classical
namespace HajosL4

variable {B V : Type} [Fintype V] {F : SimpleGraph B} {b : V → B}

/-- From the absence of a subdivision one gets the required cycle bound. -/
theorem cycleBound {k : ℕ} (hk : k ≤ 6) (ht : Thick b)
    (no : ¬ TK (blowup F b) k) (u x y : B) (hx : F.Adj u x) (hy : F.Adj u y)
    (xy : x ≠ y) (r : (F.induce {v | v ≠ u}).Reachable ⟨x,hx.ne.symm⟩ ⟨y,hy.ne.symm⟩) :
    k = 6 ∧ Fintype.card {v // b v = u} = 2 := by
  have := thickCard ht u
  have lt : Fintype.card {v // b v = u} + 3 < k :=
    lt_of_not_ge fun e => no (cycleTK ht u x y hx hy xy r e)
  omega

theorem throughFive [Fintype B] (F : SimpleGraph B) (b : V → B) (ht : Thick b)
    (k : ℕ) (hk : k ≤ 5) (hc : (k : ℕ∞) ≤ (blowup F b).chromaticNumber) :
    TK (blowup F b) k := by
  by_cases small : k ≤ 1
  · have hv : k ≤ Fintype.card V := by
      have color : (blowup F b).Colorable (Fintype.card V) :=
        ⟨Coloring.mk (Fintype.equivFin V) (fun {_ _} h => (Fintype.equivFin V).injective.ne h.ne)⟩
      exact ENat.natCast_le_natCast.mp (hc.trans color.chromaticNumber_le)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin k) ≤ Fintype.card V by simpa)
    apply tkClique k (by simp) e
    intro i j h
    exact (h (Fin.ext (by omega))).elim
  by_contra no
  have color := glue F b k (by omega) (by omega) ht (bagBound no)
    (cycleBound (by omega) ht no) (by intro h; omega)
  have := ENat.natCast_le_natCast.mp (hc.trans color.chromaticNumber_le)
  omega

theorem atFive [Fintype B] (F : SimpleGraph B) (b : V → B) (ht : Thick b)
    (hc : ((5 : ℕ) : ℕ∞) ≤ (blowup F b).chromaticNumber) : TK (blowup F b) 5 :=
  throughFive F b ht 5 le_rfl hc

/-- A triangle in the base already yields six pairwise adjacent vertices. -/
theorem triangleTK (ht : Thick b) (x y z : B) (h : F.Adj x y)
    (g : F.Adj x z) (p : F.Adj y z) : TK (blowup F b) 6 := by
  let S := {v | b v = x ∨ b v = y ∨ b v = z}
  have big : 6 ≤ Fintype.card S := by
    obtain ⟨a,d,ha,hd,ad⟩ := ht x
    obtain ⟨u,v,hu,hv,uv⟩ := ht y
    obtain ⟨i,j,hi,hj,ij⟩ := ht z
    let L := [a,d,u,v,i,j]
    have nd : L.Nodup := by
      have h1 := h.ne
      have h2 := g.ne
      have h3 := p.ne
      simp only [L,List.nodup_cons,List.mem_cons,List.not_mem_nil, List.nodup_nil]
      grind (splits := 20)
    have sub : L.toFinset ⊆ Finset.univ.filter (fun v => b v = x ∨ b v = y ∨ b v = z) := by
      intro w hw
      simp only [L,List.mem_toFinset,List.mem_cons,List.not_mem_nil] at hw
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      grind (splits := 20)
    change 6 ≤ Fintype.card {v // b v = x ∨ b v = y ∨ b v = z}
    rw [Fintype.card_subtype]
    simpa only [List.toFinset_card_of_nodup nd, L, List.length_cons, List.length_nil] using
      Finset.card_le_card sub
  apply tkClique 6 big Subtype.val
  intro a d ne
  refine ⟨fun e => ne (Subtype.ext e), ?_⟩
  have ha : b a = x ∨ b a = y ∨ b a = z := a.property
  have hd : b d = x ∨ b d = y ∨ b d = z := d.property
  have := h.symm
  have := g.symm
  have := p.symm
  grind

end HajosL4
