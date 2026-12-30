module

public import Marked
public import Bounds

/-! The remaining uniform case is formulated as a five-color labeling problem. -/
@[expose] public section

open SimpleGraph
open scoped Classical

namespace HajosL4
open Marked
variable {B V : Type} [Fintype V] [Fintype B] {F : SimpleGraph B} {b : V → B}

/-- An explicit reduction to the labeling of the base after the real
triangles have been excluded. -/
theorem sixViaLabels (ht : Thick b)
    (lab : ¬ TK (blowup F b) 6 → TriangleFree F → Labeling F F Finset.univ)
    (hc : ((6 : ℕ) : ℕ∞) ≤ (blowup F b).chromaticNumber) : TK (blowup F b) 6 := by
  by_contra no
  have tf : TriangleFree F := fun x y z h g p => no (triangleTK ht x y z h g p)
  have color := glue F b 6 (by decide) le_rfl ht (bagBound no)
    (cycleBound le_rfl ht no) (fun _ => colors b (lab no tf))
  have := ENat.natCast_le_natCast.mp (hc.trans color.chromaticNumber_le)
  omega

theorem sixViaCore (F : SimpleGraph B) (b : V → B) (ht : Thick b)
    (core : ¬ TK (blowup F b) 6 → TriangleFree F → CoreCase F)
    (hc : ((6 : ℕ) : ℕ∞) ≤ (blowup F b).chromaticNumber) : TK (blowup F b) 6 :=
  sixViaLabels ht (fun no tf => ofCore tf (core no tf) Piece.root) hc

theorem sixSeries (F : SimpleGraph B) (b : V → B) (ht : Thick b)
    (sp : SeriesParallel F) (hc : ((6 : ℕ) : ℕ∞) ≤ (blowup F b).chromaticNumber) :
    TK (blowup F b) 6 :=
  sixViaLabels ht (fun _ tf => ofBuilt tf sp) hc

end HajosL4
