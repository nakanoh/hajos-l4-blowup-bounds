module

public import Routing

/-! A connector between two alternate paths. The last arm avoids the
edge whose expansion will supply the second pair of lanes. -/

@[expose] public section
open SimpleGraph
open scoped Classical

namespace HajosL4.Marked

structure Gadget {B : Type} (J : SimpleGraph B) (S : Finset B) (u v x y : B) (real : Prop) where
  region : Fin 6 → B → Prop
  inside : ∀ i z, region i z → z ∈ S
  avoid : ∀ i z, region i z → z ≠ u ∧ z ≠ v ∧ z ≠ x ∧ z ≠ y
  apart : ∀ i j z, region i z → region j z → i = j
  ux : Route J u x (region 0)
  vx : Route J v x (region 1)
  uy : Route J u y (region 2)
  vy : Route J v y (region 3)
  xy : Route J x y (region 4)
  uv : ¬ real → Route (J.deleteEdges {s(u,v)}) u v (region 5)

end HajosL4.Marked
