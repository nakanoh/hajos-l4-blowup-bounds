module

public import Model

/-! Each pair receives a region for its interior. The regions for different
unordered pairs must be disjoint. -/
@[expose] public section
open SimpleGraph HajosConjecture
open scoped Classical
namespace HajosL4

variable {V B I : Type} {G : SimpleGraph V}

def Route (G : SimpleGraph V) (a b : V) (P : V → Prop) : Prop :=
  ∃ p : G.Walk a b, p.IsPath ∧ ∀ z ∈ p.support, z = a ∨ z = b ∨ P z

theorem Route.direct {a b : V} {P : V → Prop} (h : G.Adj a b) : Route G a b P := by
  refine ⟨.cons h .nil, Walk.IsPath.nil.cons (by simp [h.ne]), ?_⟩
  simp

theorem Route.flip {a b : V} {P Q : V → Prop}
    (h : Route G a b P) (imp : ∀ z, P z → Q z) : Route G b a Q := by
  obtain ⟨p, hp, hs⟩ := h
  refine ⟨p.reverse, hp.reverse, fun z hz => ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at hz
  exact (hs z hz).elim (fun e => Or.inr (Or.inl e))
    (fun d => d.elim Or.inl (fun e => Or.inr (Or.inr (imp z e))))

theorem Route.interior {a b : V} {P : V → Prop} (h : Route G a b P) :
    ∃ p : G.Walk a b, p.IsPath ∧ ∀ z ∈ p.support.tail.dropLast, P z := by
  obtain ⟨p, hp, hs⟩ := h
  refine ⟨p, hp, ?_⟩
  cases p with
  | nil => simp
  | @cons a v b e q =>
    intro z hz
    change z ∈ q.support.dropLast at hz
    have hz' := List.mem_of_mem_dropLast hz
    have hd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hd
    have he : z ≠ a := by rintro rfl; exact hd.1 hz'
    have hn : (q.support.dropLast ++ [b]).Nodup := by
      rw [q.dropLast_support_concat]; exact hd.2
    have hf : z ≠ b := (List.nodup_append.mp hn).2.2 z hz b (by simp)
    exact ((hs z (by simp [hz'])).resolve_left he).resolve_left hf

theorem assemble [Fintype I] (k : ℕ) (hk : k ≤ Fintype.card I)
    (f : I → V) (hf : Function.Injective f) (P : I → I → V → Prop)
    (route : ∀ a b, a ≠ b → Route G (f a) (f b) (P a b))
    (avoid : ∀ a b c, ¬ P a b (f c))
    (apart : ∀ a b c d z, P a b z → P c d z → s(a,b) = s(c,d)) :
    TK G k := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card I by simpa)
  have r (a b : Fin k) (h : (completeGraph (Fin k)).Adj a b) :=
    (route (e a) (e b) (e.injective.ne h.ne)).interior
  choose p hp hs using r
  refine ⟨f ∘ e, p, hf.comp e.injective, hp, ?_, ?_⟩
  · rintro a b hab _ hz ⟨c, rfl⟩
    exact avoid _ _ (e c) (hs a b hab _ hz)
  · intro a b hab c d hcd hne z hz hz'
    apply hne
    have eq := apart _ _ _ _ z (hs a b hab z hz) (hs c d hcd z hz')
    simpa only [Sym2.eq_iff, e.injective.eq_iff] using eq

theorem tkClique [Fintype I] (k : ℕ) (hk : k ≤ Fintype.card I) (f : I → V)
    (cl : ∀ a b, a ≠ b → G.Adj (f a) (f b)) : TK G k := by
  apply assemble k hk f (fun {a b} h => by by_contra hn; exact (cl a b hn).ne h)
    (fun _ _ _ => False) (fun a b h => Route.direct (cl a b h))
  · simp
  · simp

variable [Fintype V] {F : SimpleGraph B} {b : V → B}

theorem bagBound (htk : ¬ TK (blowup F b) k) (i j : B) (h : i = j ∨ F.Adj i j) :
    Fintype.card {v // b v = i ∨ b v = j} < k := by
  by_contra! hc
  apply htk
  apply tkClique k hc Subtype.val
  intro a d had
  refine ⟨fun e => had (Subtype.ext e), ?_⟩
  rcases a.property with ha | ha <;> rcases d.property with hd | hd <;> rw [ha, hd]
  · exact Or.inl rfl
  · exact h
  · exact h.imp Eq.symm Adj.symm
  · exact Or.inl rfl

theorem thickCard (ht : Thick b) (u : B) : 2 ≤ Fintype.card {v // b v = u} := by
  obtain ⟨x, y, hx, hy, hxy⟩ := ht u
  exact Fintype.one_lt_card_iff.mpr ⟨⟨x,hx⟩, ⟨y,hy⟩, fun e => hxy (congrArg Subtype.val e)⟩

end HajosL4
