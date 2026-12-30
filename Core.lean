module

public import Six
public import Connect
public import Connector
public import Expansion

/-!
A three-connected terminal piece cannot retain a real edge. Each virtual
edge admits a small separator after its deletion, so the proved local
connectivity bound gives a four-coloring. This closes the labeling induction.
-/

open SimpleGraph
namespace HajosL4
open Marked

variable {B V : Type} [Fintype B] {F J : SimpleGraph B} {S : Finset B}

private theorem extendsBase (p : Piece F J S) : F ≤ J := by
  induction p with
  | root => exact le_rfl
  | left _ _ ih => exact fun i j h => Or.inl (ih h)
  | right _ _ ih => exact fun i j h => Or.inl (ih h)

public theorem terminal {b : V → B} (ht : Thick b)
    (no : ¬TK (blowup F b) 6) : CoreCase F := by
  intro J S piece conn
  obtain ⟨model⟩ := piece.realize
  have block (u) (hu : u ∈ S) (v) (hv : v ∈ S) (adj : J.Adj u v)
      (sep : ¬F.Adj u v → ¬EdgeSplit J S u v) : False := by
    obtain ⟨r,inside,apart,paths⟩ := connect J S u v conn hu hv adj (F.Adj u v) sep
    obtain ⟨x,hx,y,hy,nd,⟨g⟩⟩ := connector (real := F.Adj u v) conn hu hv adj r inside apart paths
    exact no (expand model ht hu hv hx hy nd adj g)
  have virtual (u) (hu : u ∈ S) (v) (hv : v ∈ S) (e : F.Adj u v) : False :=
    block u hu v hv (extendsBase piece e) (fun n => (n e).elim)
  have splits (u) (hu : u ∈ S) (v) (hv : v ∈ S) (adj : J.Adj u v) : EdgeSplit J S u v :=
    Classical.byContradiction fun n => block u hu v hv adj (fun _ => n)
  obtain ⟨c, proper⟩ := fourColor J S splits
  exact ofFourColor virtual c proper

public theorem atSix [Fintype V] (F : SimpleGraph B) (b : V → B) (ht : Thick b)
    (hc : ((6 : ℕ) : ℕ∞) ≤ (blowup F b).chromaticNumber) : TK (blowup F b) 6 :=
  sixViaCore F b ht (fun no _ => terminal ht no) hc

end HajosL4
