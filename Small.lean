module

public import SmallCore
public import SmallFive
public import SmallWheel

/-!
## Order at most twelve, thresholds at least seven

First restrict to the bags met by a minimal obstruction to coloring. Each
remaining bag then has at most two nonneighbors in the remaining base.
A second minimization, now for imperfectness, produces three disjoint
nonedges or a complementary five-cycle. We give explicit colorings in both cases.
Only the six-bag configuration with a five-cycle can require seven colors
in this reduction, and there we build the subdivision directly.
-/

open SimpleGraph
open scoped Classical
namespace HajosL4

public theorem smallSeven {V B : Type} [Fintype V] [Fintype B]
    (F : SimpleGraph B) (b : V → B) (ht : Thick b) (nv : Fintype.card V ≤ 12)
    (k : ℕ) (hk : 7 ≤ k) (hc : (k : ℕ∞) ≤ (blowup F b).chromaticNumber) :
    TK (blowup F b) k := by
  by_contra no
  obtain ⟨S,_,np,deg⟩ := smallCritical F b ht nv k hk hc
  have bound := le_chromaticNumber_iff_colorable.mp hc
  rcases smallChain F b k hk no S np deg with
    ⟨a,c,d,e,f,g,nd,ac,de,fg⟩ | ⟨a,ia,c,ic,d,id,e,ie,f,if',nd,ac,cd,de,ef,fa⟩
  · have := bound 6 (threePairs F b ht nv a c d e f g nd ac de fg)
    omega
  by_cases cover : S ⊆ ({a,c,d,e,f} : Finset B)
  · obtain ⟨p, hp⟩ := fivePaint F b ht nv a c d e f nd ac cd de ef fa
    have small (x : V) (h : b x ∈ S) : p x < k-1 := by
      have := (hp _ (cover h)).1
      omega
    let paint (x : V) : Fin (k-1) :=
      if hx : b x ∈ S then ⟨p x, small _ hx⟩ else ⟨0,by omega⟩
    apply np
    refine ⟨paint,fun x y hx hy edge eq => (hp _ (cover hx)).2 _ (cover hy) edge ?_⟩
    simpa [paint,hx,hy] using congrArg Fin.val eq
  · obtain ⟨col, tk⟩ := wheelCase F b ht nv S deg a c d e f ia ic id ie if'
      nd ac cd de ef fa cover
    have ke : k = 7 := le_antisymm (bound 7 col) hk
    exact no (ke.symm ▸ tk)

end HajosL4
