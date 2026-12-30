module

public import Routing

/-!
Minimal imperfect induced subgraphs of blowups with at most two missing
neighbours per base vertex. A stable set must miss some maximum clique.
Taking stable sets of size one, two and three produces a chordless chain.
-/

open SimpleGraph
open scoped Classical
namespace HajosL4

variable {B V : Type} {F : SimpleGraph B} {b : V → B}

private def ProperOn (G : SimpleGraph V) (U : Finset V) (n : ℕ) :=
  ∃ c : V → ℕ, (∀ x ∈ U, c x < n) ∧
    ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → c x ≠ c y

private def CliqueOn (G : SimpleGraph V) (C : Finset V) :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y

private def Imperfect (G : SimpleGraph V) (U : Finset V) :=
  ∃ n, (∀ C ⊆ U, CliqueOn G C → C.card ≤ n) ∧ ¬ProperOn G U n

private theorem minimalBad {G : SimpleGraph V} (U : Finset V) (bad : Imperfect G U) :
    ∃ T ⊆ U, Imperfect G T ∧ ∀ W ⊂ T, ¬Imperfect G W := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases p : ∃ W ⊂ U, Imperfect G W
    · obtain ⟨W, hW, h⟩ := p
      obtain ⟨T, hT, pa⟩ := ih W hW h
      exact ⟨T, hT.trans hW.1, pa⟩
    · exact ⟨U, Finset.Subset.refl _, bad, fun W h e => p ⟨W,h,e⟩⟩

private theorem missed {G : SimpleGraph V} {T D : Finset V}
    (bad : Imperfect G T) (min : ∀ W ⊂ T, ¬Imperfect G W)
    (sub : D ⊆ T) (ne : D.Nonempty) (ind : ∀ x ∈ D, ∀ y ∈ D, ¬G.Adj x y) :
    ∃ C ⊆ T \ D, CliqueOn G C ∧ ∀ x ∈ D, ∃ z ∈ C, ¬G.Adj x z := by
  obtain ⟨n, bound, no⟩ := bad
  obtain ⟨x, hx⟩ := ne
  have hn : 0 < n := by
    have h := bound {x} (Finset.singleton_subset_iff.mpr (sub hx)) (by simp [CliqueOn])
    simp at h; omega
  have lt : T \ D ⊂ T := by
    refine ⟨Finset.sdiff_subset, fun s => ?_⟩
    exact (Finset.mem_sdiff.mp (s (sub hx))).2 hx
  by_contra h
  have r : ProperOn G (T \ D) (n-1) := by
    by_contra q
    refine min _ lt ⟨n-1, ?_, q⟩
    intro C hC cl
    by_contra! hc
    apply h
    refine ⟨C, hC, cl, ?_⟩
    intro y hy
    by_contra! p
    have yn : y ∉ C := fun mem => (Finset.mem_sdiff.mp (hC mem)).2 hy
    have t := bound (insert y C) (Finset.insert_subset (sub hy) (hC.trans lt.1)) (by
      intro a ha d hd e
      rcases Finset.mem_insert.mp ha with rfl | aC <;>
        rcases Finset.mem_insert.mp hd with rfl | dC
      · exact (e rfl).elim
      · exact p _ dC
      · exact (p _ aC).symm
      · exact cl _ aC _ dC e)
    rw [Finset.card_insert_of_notMem yn] at t
    omega
  obtain ⟨c, c₁, c₂⟩ := r
  apply no
  refine ⟨fun v => if v ∈ D then n-1 else c v, ?_, ?_⟩
  · intro a ha
    dsimp only
    split
    · omega
    · rename_i d; exact lt_trans (c₁ _ (Finset.mem_sdiff.mpr ⟨ha,d⟩)) (by omega)
  · intro a ha d hd e
    dsimp only
    split <;> split
    · rename_i u v; exact (ind _ u _ v e).elim
    · rename_i _ v; exact (c₁ _ (Finset.mem_sdiff.mpr ⟨hd,v⟩)).ne'
    · rename_i u _; exact (c₁ _ (Finset.mem_sdiff.mpr ⟨ha,u⟩)).ne
    · rename_i u v
      exact c₂ _ (Finset.mem_sdiff.mpr ⟨ha,u⟩) _ (Finset.mem_sdiff.mpr ⟨hd,v⟩) e

private theorem missingBag {T D C : Finset V} (sub : C ⊆ T \ D)
    (cl : CliqueOn (blowup F b) C)
    (miss : ∀ x ∈ D, ∃ z ∈ C, ¬(blowup F b).Adj x z)
    (x : V) (hx : x ∈ D) :
    ∃ z ∈ C, Fᶜ.Adj (b x) (b z) ∧ ∀ y ∈ D, b z ≠ b y := by
  have outside (y : V) (hy : y ∈ D) (z : V) (hz : z ∈ C) : y ≠ z := by
    rintro rfl; exact (Finset.mem_sdiff.mp (sub hz)).2 hy
  obtain ⟨z, hz, h⟩ := miss _ hx
  refine ⟨z, hz, ⟨fun e => h ⟨outside _ hx _ hz, Or.inl e⟩,
    fun e => h ⟨outside _ hx _ hz, Or.inr e⟩⟩, ?_⟩
  intro y hy eq
  obtain ⟨w, hw, p⟩ := miss _ hy
  apply p
  refine ⟨outside _ hy _ hw, ?_⟩
  rw [← eq]
  by_cases u : z = w
  · exact Or.inl (congrArg b u)
  · exact (cl _ hz _ hw u).2

private theorem blocked {T : Finset V} (bad : Imperfect (blowup F b) T)
    (min : ∀ W ⊂ T, ¬Imperfect (blowup F b) W)
    (D : Finset V) (sub : D ⊆ T) (ne : D.Nonempty)
    (ind : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Fᶜ.Adj (b x) (b y)) :
    ∃ C ⊆ T, CliqueOn (blowup F b) C ∧
      ∀ x ∈ D, ∃ z ∈ C, Fᶜ.Adj (b x) (b z) ∧ ∀ y ∈ D, b z ≠ b y := by
  obtain ⟨C, hC, cl, h⟩ := missed bad min sub ne (by
    intro x hx y hy e
    have r := ind x hx y hy e.ne
    exact e.2.elim r.1 r.2)
  exact ⟨C, hC.trans Finset.sdiff_subset, cl, missingBag hC cl h⟩

private theorem chainRules {T : Finset V} {S : Finset B}
    (bad : Imperfect (blowup F b) T)
    (min : ∀ W ⊂ T, ¬Imperfect (blowup F b) W) (sub : T.image b ⊆ S)
    (deg : ∀ a ∈ S, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Fᶜ.Adj a x →
      Fᶜ.Adj a y → Fᶜ.Adj a z → x = y ∨ x = z ∨ y = z) :
    (∃ x ∈ T.image b, ∃ y ∈ T.image b, Fᶜ.Adj x y) ∧
    ∀ x ∈ T.image b, ∀ y ∈ T.image b, Fᶜ.Adj x y →
      ∃ z ∈ T.image b, ∃ w ∈ T.image b, Fᶜ.Adj x z ∧ Fᶜ.Adj y w ∧
        z ≠ y ∧ w ≠ x ∧ F.Adj z w := by
  have mem (x : V) (h : x ∈ T) := Finset.mem_image_of_mem b h
  have noTri (x y z : V) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
      (xy : Fᶜ.Adj (b x) (b y)) (yz : Fᶜ.Adj (b y) (b z))
      (xz : Fᶜ.Adj (b x) (b z)) : False := by
    have sub' : ({x,y,z} : Finset V) ⊆ T := by simp [Finset.insert_subset_iff,hx,hy,hz]
    obtain ⟨C, hC, _, h⟩ := blocked bad min _ sub' (by simp) (by
      intro i hi j hj e
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
        first | exact (e rfl).elim | exact xy | exact xy.symm | exact xz |
          exact xz.symm | exact yz | exact yz.symm)
    obtain ⟨w, hw, xw, out⟩ := h x (by simp)
    exact ((deg _ (sub (mem x hx)) _ (sub (mem y hy)) _ (sub (mem z hz))
      _ (sub (mem w (hC hw))) xy xz xw).resolve_left yz.ne).elim
        (out y (by simp)).symm (out z (by simp)).symm
  constructor
  · have nt : T.Nonempty := by
      by_contra q
      obtain ⟨n, _, hn⟩ := bad
      exact hn ⟨fun _ => 0, fun x hx => (q ⟨x,hx⟩).elim, fun x hx => (q ⟨x,hx⟩).elim⟩
    obtain ⟨x,hx⟩ := nt
    obtain ⟨C,hC,_,h⟩ := blocked bad min {x} (by simpa) (by simp) (by simp)
    obtain ⟨y,hy,e,_⟩ := h x (by simp)
    exact ⟨_,mem x hx,_,mem y (hC hy), e⟩
  · intro i hi j hj xy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨C,hC,cl,h⟩ := blocked bad min {x,y} (by simp [Finset.insert_subset_iff,hx,hy]) (by simp) (by
      intro u hu v hv ne
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
        first | exact (ne rfl).elim | exact xy | exact xy.symm)
    obtain ⟨z,hz,xz,zo⟩ := h x (by simp)
    obtain ⟨w,hw,yw,wo⟩ := h y (by simp)
    have zw : b z ≠ b w := by
      intro eq
      rw [← eq] at yw
      exact noTri _ _ _ hx hy (hC hz) xy yw xz
    exact ⟨_,mem _ (hC hz),_,mem _ (hC hw),xz,yw,zo y (by simp),wo x (by simp),
      (cl _ hz _ hw (fun e => zw (congrArg b e))).2.resolve_left zw⟩


/-- Starting from a missing edge, repeatedly extend both ends. The degree
bound fixes the backward extension. The sixth bag either repeats the first
or supplies a third independent pair. -/
public theorem smallChain [Fintype V] (F : SimpleGraph B) (b : V → B) (k : ℕ)
    (hk : 7 ≤ k) (noTK : ¬TK (blowup F b) k) (S : Finset B)
    (np : ¬∃ c : V → Fin (k-1), ∀ x y, b x ∈ S → b y ∈ S →
      (blowup F b).Adj x y → c x ≠ c y)
    (deg : ∀ a ∈ S, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Fᶜ.Adj a x →
      Fᶜ.Adj a y → Fᶜ.Adj a z → x = y ∨ x = z ∨ y = z) :
    (∃ a c d e f g, [a,c,d,e,f,g].Nodup ∧ Fᶜ.Adj a c ∧ Fᶜ.Adj d e ∧ Fᶜ.Adj f g) ∨
    (∃ a ∈ S, ∃ c ∈ S, ∃ d ∈ S, ∃ e ∈ S, ∃ f ∈ S, [a,c,d,e,f].Nodup ∧
      Fᶜ.Adj a c ∧ Fᶜ.Adj c d ∧ Fᶜ.Adj d e ∧ Fᶜ.Adj e f ∧ Fᶜ.Adj f a) := by
  let U := Finset.univ.filter fun x => b x ∈ S
  have inU (x : V) : x ∈ U ↔ b x ∈ S := by simp [U]
  have bad : Imperfect (blowup F b) U := by
    refine ⟨k-1, ?_, ?_⟩
    · intro C _ cl
      by_contra! r
      apply noTK
      apply tkClique (I := ↥C) k (by rw [Fintype.card_coe]; omega) Subtype.val
      exact fun x y h => cl _ x.property _ y.property (fun e => h (Subtype.ext e))
    · rintro ⟨p, h, q⟩
      apply np
      let c (x : V) : Fin (k-1) :=
        if i : x ∈ U then ⟨p x, h x i⟩ else ⟨0,by omega⟩
      refine ⟨c, fun x y hx hy e eq => q _ ((inU x).mpr hx) _ ((inU y).mpr hy) e ?_⟩
      simpa [c,(inU x).mpr hx,(inU y).mpr hy] using congrArg Fin.val eq
  obtain ⟨T, t, h, m⟩ := minimalBad U bad
  have sub : T.image b ⊆ S := by
    intro i hi
    obtain ⟨x, hx,rfl⟩ := Finset.mem_image.mp hi
    exact (inU x).mp (t hx)
  obtain ⟨⟨c,ic,d,id,cd⟩,ext⟩ := chainRules h m sub deg
  obtain ⟨a,ia,e,ie,ca,de,ad,ec,ae⟩ := ext c ic d id cd
  obtain ⟨c',ic',f,if',dc',ef,ce,fd,cf⟩ := ext d id e ie de
  have hc : c' = c :=
    ((deg _ (sub id) _ (sub ic') _ (sub ie) _ (sub ic)
      dc' de cd.symm).resolve_left ce).resolve_right ec
  subst c'
  have af : a ≠ f := by rintro rfl; exact ef.2 ae.symm
  have five : [a,c,d,e,f].Nodup := by
    simp [ca.ne.symm,ad,ae.ne,af,cd.ne,ec.symm,cf.ne,de.ne,fd.symm,ef.ne]
  obtain ⟨d',id',g,ig,ed',fg,df,ge,dg⟩ := ext e ie f if' ef
  have hd : d' = d :=
    ((deg _ (sub ie) _ (sub id') _ (sub if') _ (sub id)
      ed' ef de.symm).resolve_left df).resolve_right fd
  subst d'
  by_cases ag : a = g
  · subst g
    exact .inr ⟨_,sub ia,_,sub ic,_,sub id,_,sub ie,_,sub if',five,ca.symm,cd,de,ef,fg⟩
  · have cg : c ≠ g := by rintro rfl; exact fg.2 cf.symm
    exact .inl ⟨a,c,d,e,f,g,by
      simp [ca.ne.symm,ad,ae.ne,af,ag,cd.ne,ec.symm,cf.ne,cg,de.ne,fd.symm,dg.ne,
        ef.ne,ge.symm,fg.ne],ca.symm,de,fg⟩

end HajosL4
