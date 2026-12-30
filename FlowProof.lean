module

public import Menger

/-! Arc deletion and gluing along a minimum separator. -/
@[expose] public section

namespace HajosL4.Flow
open SimpleGraph Finset
open scoped Classical
variable {B : Type} {G : SimpleGraph B} {S A D T : Finset B}
    {E : Finset (B × B)} {k : ℕ}

private theorem saturate {I : Type} [Fintype I] (hk : Fintype.card I = k)
    (f : Fin k → B) (hf : Function.Injective f) (g : I → B)
    (im : ∀ i, ∃ j, f i = g j) :
    ∃ e : I ≃ Fin k, ∀ j, f (e j) = g j := by
  choose r hr using im
  have ir : Function.Injective r := fun i l h =>
    hf ((hr i).trans ((congrArg g h).trans (hr l).symm))
  let w := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr
    ⟨ir, by rw [Fintype.card_fin, hk]⟩)
  exact ⟨w.symm, fun j => (hr _).trans (congrArg g (w.apply_symm_apply j))⟩

private theorem stitch {I : Type} [Fintype I] {L R : Finset B} (hk : Fintype.card I = k)
    (g h : I → B) (cover : L ∪ R = S)
    (point : ∀ z ∈ L, z ∈ R → ∃ j, g j = z ∧ h j = z)
    (bridge : ∀ i, g i = h i ∨ G.Adj (g i) (h i))
    (left : Linked G L A (Finset.univ.image g) k)
    (right : Linked G R (Finset.univ.image h) D k) : Linked G S A D k := by
  obtain ⟨U,su,du,pu⟩ := left
  obtain ⟨W,sw,dw,pw⟩ := right
  choose a ia x ix tx using pu
  choose y iy d id' ty using pw
  have ux (i) : x i ∈ U i := (tx i).choose_spec.choose
  have wy (i) : y i ∈ W i := (ty i).choose
  obtain ⟨e,ex⟩ := saturate hk x
    (fun i j eq => du i j _ (ux i) (eq.symm ▸ ux j)) g
    (fun i => by obtain ⟨j,_,m⟩ := mem_image.mp (ix i); exact ⟨j,m.symm⟩)
  obtain ⟨f,fy⟩ := saturate hk y
    (fun i j eq => dw i j _ (wy i) (eq.symm ▸ wy j)) h
    (fun i => by obtain ⟨j,_,m⟩ := mem_image.mp (iy i); exact ⟨j,m.symm⟩)
  have cross (i j : I) (z : B) (mi : z ∈ U (e i)) (mj : z ∈ W (f j)) : i = j := by
    obtain ⟨l,gl,hl⟩ := point z (su _ mi) (sw _ mj)
    have il := e.injective (du _ (e l) z mi (by rw [← gl,← ex]; apply ux))
    have jl := f.injective (dw _ (f l) z mj (by rw [← hl,← fy]; apply wy))
    exact il.trans jl.symm
  refine ⟨fun i => U i ∪ W (f (e.symm i)), ?_, ?_, ?_⟩
  · intro i
    rw [← cover]
    exact union_subset_union (su _) (sw _)
  · intro i j z hi hj
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [Equiv.symm_apply_apply, mem_union] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact du _ _ z hi hj
    · exact congrArg e (cross i j z hi hj)
    · exact congrArg e (cross j i z hj hi).symm
    · exact congrArg e (f.injective (dw _ _ z hi hj))
  · intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    simp only [Equiv.symm_apply_apply]
    refine ⟨_,ia (e i),_,id' (f i),?_⟩
    let H := U (e i) ∪ W (f i)
    obtain ⟨aH,xH,path⟩ := (tx (e i)).mono (show U (e i) ⊆ H from subset_union_left)
    obtain ⟨yH,dH,rest⟩ := (ty (f i)).mono (show W (f i) ⊆ H from subset_union_right)
    refine ⟨aH,dH,path.trans (Reachable.trans ?_ rest)⟩
    have edge := bridge i
    rw [← ex,← fy] at edge
    rcases edge with eq | ad
    · have same : (⟨x (e i),xH⟩ : (H : Set B)) = ⟨y (f i),yH⟩ := Subtype.ext eq
      rw [same]
    · exact Adj.reachable (G := G.induce (H : Set B)) ad

private theorem emptyArcs (sub : A ⊆ S) (safe : Safe ∅ S A D k) :
    Linked G S A D k := by
  have h := safe (A ∩ D) (inter_subset_left.trans sub) (· ∈ A)
    (fun _ h _ => h) (fun _ hd hn ha => hn (mem_inter.mpr ⟨ha,hd⟩))
    (fun _ _ _ _ he => (notMem_empty _ he).elim)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show
    Fintype.card (Fin k) ≤ Fintype.card ↥(A ∩ D) by simpa)
  refine ⟨fun i => {(f i).val}, ?_, ?_, ?_⟩
  · intro i
    exact singleton_subset_iff.mpr (sub (mem_inter.mp (f i).property).1)
  · intro i j z hi hj
    exact f.injective (Subtype.ext ((mem_singleton.mp hi).symm.trans (mem_singleton.mp hj)))
  · intro i
    obtain ⟨ha, hd⟩ := mem_inter.mp (f i).property
    exact ⟨_,ha,_,hd,mem_singleton_self _,mem_singleton_self _,.rfl⟩

private def tip (T : Finset B) (x : B) : Option ↥T → B
  | none => x
  | some t => t.val

private theorem targets (T : Finset B) (x : B) :
    univ.image (tip T x) = insert x T := by
  ext z
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    cases i with
    | none => exact mem_insert_self _ _
    | some i => exact mem_insert_of_mem i.property
  · intro h
    rcases mem_insert.mp h with rfl | m
    · exact mem_image.mpr ⟨none,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨some ⟨z,m⟩,mem_univ _,rfl⟩

private theorem arcInduction (valid : ∀ i j, (i,j) ∈ E → G.Adj i j)
    (hA : A ⊆ S) (hD : D ⊆ S) (safe : Safe E S A D k) : Linked G S A D k := by
  induction E using Finset.strongInductionOn generalizing S A D with
  | _ E ih =>
    by_cases em : E = ∅
    · subst E; exact emptyArcs hA safe
    obtain ⟨⟨x,y⟩,he⟩ := nonempty_iff_ne_empty.mpr em
    let E' := E.erase (x,y)
    have step {U W Z : Finset B} := ih E'  (erase_ssubset he) (S := U) (A := W) (D := Z)
      (fun i j m => valid i j (mem_erase.mp m).2)
    by_cases ok : Safe E' S A D k
    · exact step hA hD ok
    unfold Safe at ok
    push Not at ok
    obtain ⟨T,ts,P,start,stop,bar,lt⟩ := ok
    have unique (a) (ma : a ∈ S) (d) (md : d ∈ S) (e : (a,d) ∈ E) (na : a ∉ T)
        (nd : d ∉ T) (pa : P a) (pd : ¬ P d) : a = x ∧ d = y := by
      have h : (a,d) = (x,y) := by
        by_contra hn
        exact bar a ma d md (mem_erase.mpr ⟨hn,e⟩) na nd pa pd
      exact Prod.mk.inj h
    have facts : x ∈ S ∧ y ∈ S ∧ x ∉ T ∧ y ∉ T ∧ P x ∧ ¬P y := by
      by_contra bad
      apply lt.not_ge
      apply safe T ts P start stop
      intro a ma d md e na nd pa pd
      obtain ⟨rfl,rfl⟩ := unique a ma d md e na nd pa pd
      exact bad ⟨ma,md,na,nd,pa,pd⟩
    obtain ⟨xs,ys,nx,ny,px,py⟩ := facts
    have count : k ≤ (insert x T).card := by
      apply safe _ (insert_subset xs ts) P
      · exact fun a ha n => start a ha (fun h => n (mem_insert_of_mem h))
      · exact fun a ha n => stop a ha (fun h => n (mem_insert_of_mem h))
      intro a ma d md e na nd pa pd
      exact na (mem_insert.mpr (.inl (unique a ma d md e
        (fun h => na (mem_insert_of_mem h)) (fun h => nd (mem_insert_of_mem h)) pa pd).1))
    rw [card_insert_of_notMem nx] at count
    let L := S.filter fun z => z ∈ T ∨ P z
    let R := S.filter fun z => z ∈ T ∨ ¬ P z
    have ls : L ⊆ S := filter_subset _ _
    have rs : R ⊆ S := filter_subset _ _
    have cov : L ∪ R = S := by
      ext z; simp only [L,R,mem_union,mem_filter]; tauto
    have both (z) (il : z ∈ L) (ir : z ∈ R) : z ∈ T := by
      have hl := (mem_filter.mp il).2
      have hr := (mem_filter.mp ir).2
      by_contra n
      exact (hr.resolve_left n) (hl.resolve_left n)
    have al : A ⊆ L := fun a ha => mem_filter.mpr
      ⟨hA ha, or_iff_not_imp_left.mpr (start a ha)⟩
    have dr : D ⊆ R := fun d hd => mem_filter.mpr
      ⟨hD hd, or_iff_not_imp_left.mpr (stop d hd)⟩
    have xl : insert x T ⊆ L := insert_subset (mem_filter.mpr ⟨xs,.inr px⟩)
      (fun _ m => mem_filter.mpr ⟨ts m,.inl m⟩)
    have yr : insert y T ⊆ R := insert_subset (mem_filter.mpr ⟨ys,.inr py⟩)
      (fun _ m => mem_filter.mpr ⟨ts m,.inl m⟩)
    have safeL : Safe E' L A (insert x T) k := by
      intro W wl Q qa qx block
      apply safe W (wl.trans ls) (fun a => a ∈ L ∧ Q a)
      · exact fun a ha n => ⟨al ha,qa a ha n⟩
      · intro d hd n pair
        exact qx d (mem_insert_of_mem (both d pair.1 (dr hd))) n pair.2
      intro a ma d md e na nd pa pd
      have away : a ∉ insert x T := fun m => qx a m na pa.2
      have ax := (not_or.mp (mt mem_insert.mpr away)).1
      have at' := (not_or.mp (mt mem_insert.mpr away)).2
      have dl : d ∈ L := by
        refine mem_filter.mpr ⟨md, or_iff_not_imp_left.mpr fun nt => ?_⟩
        by_contra neg
        exact ax (unique a ma d md e at' nt ((mem_filter.mp pa.1).2.resolve_left at') neg).1
      exact block a pa.1 d dl (mem_erase.mpr ⟨fun h => ax (Prod.mk.inj h).1,e⟩)
        na nd pa.2 (fun q => pd ⟨dl,q⟩)
    have safeR : Safe E' R (insert y T) D k := by
      intro W wr Q qy qd block
      apply safe W (wr.trans rs) (fun a => a ∈ R → Q a)
      · exact fun a ha n ar => qy a (mem_insert_of_mem (both a (al ha) ar)) n
      · exact fun d hd n h => qd d hd n (h (dr hd))
      intro a ma d md e na nd pa pd
      have dd := not_imp.mp pd
      have away : d ∉ insert y T := fun m => dd.2 (qy d m nd)
      have dy := (not_or.mp (mt mem_insert.mpr away)).1
      have dt := (not_or.mp (mt mem_insert.mpr away)).2
      have ar : a ∈ R := by
        refine mem_filter.mpr ⟨ma, or_iff_not_imp_left.mpr fun nt p => ?_⟩
        exact dy (unique a ma d md e nt dt p ((mem_filter.mp dd.1).2.resolve_left dt)).2
      exact block a ar d dd.1 (mem_erase.mpr ⟨fun h => dy (Prod.mk.inj h).2,e⟩)
        na nd (pa ar) dd.2
    apply stitch (show Fintype.card (Option ↥T) = k by
      rw [Fintype.card_option, Fintype.card_coe]; omega) (tip T x) (tip T y) cov
    · exact fun z l r => ⟨some ⟨z,both z l r⟩,rfl,rfl⟩
    · rintro (_|i)
      · exact .inr (valid x y he)
      · exact .inl rfl
    · rw [targets]; exact step al xl safeL
    · rw [targets]; exact step yr dr safeR

theorem menger (G : SimpleGraph B) (S A D : Finset B) (k : ℕ)
    (hA : A ⊆ S) (hD : D ⊆ S)
    (safe : Safe ((S ×ˢ S).filter fun e => G.Adj e.1 e.2) S A D k) :
    Linked G S A D k :=
  arcInduction (fun _ _ m => (mem_filter.mp m).2) hA hD safe

end HajosL4.Flow
