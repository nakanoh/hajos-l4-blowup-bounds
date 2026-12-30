module

public import Gadget

/-! Assemble six disjoint route regions from the three linkage sets. -/
open SimpleGraph
open scoped Classical

namespace HajosL4.Marked

public theorem armJoin {B : Type} {J : SimpleGraph B} {S : Finset B} {u v x y : B} {real : Prop}
    (r : Fin 3 → Finset B) (inside : ∀ i z, z ∈ r i → z ∈ S ∧ z ≠ u ∧ z ≠ v)
    (apart : ∀ i j z, z ∈ r i → z ∈ r j → i = j)
    (j k : Fin 3) (nj : j ≠ 0) (nk : k ≠ 0) (jk : j ≠ k)
    (ix : x ∈ r 0) (iy : y ∈ r j)
    (A C D E : B → Prop)
    (a : ∀ z, A z → z ∈ r 0 ∧ z ≠ x) (c : ∀ z, C z → z ∈ r 0 ∧ z ≠ x)
    (d : ∀ z, D z → z ∈ r j ∧ z ≠ y) (e : ∀ z, E z → z ∈ r j ∧ z ≠ y)
    (ac : ∀ z, A z → C z → False) (de : ∀ z, D z → E z → False)
    (ux : Route J u x A) (vx : Route J v x C)
    (uy : Route J u y D) (vy : Route J v y E)
    (xy : Route J x y (fun z => z ∈ S ∧ z ≠ u ∧ z ≠ v ∧ ∀ i, z ∉ r i))
    (uv : ¬ real → Route (J.deleteEdges {s(u,v)}) u v (· ∈ r k)) :
    Nonempty (Gadget J S u v x y real) := by
  let R : Fin 6 → B → Prop
    | 0 => A
    | 1 => C
    | 2 => D
    | 3 => E
    | 4 => fun z => z ∈ S ∧ z ≠ u ∧ z ≠ v ∧ ∀ i, z ∉ r i
    | _ => (· ∈ r k)
  let tag (z : B) : Fin 6 :=
    if z ∈ r 0 then if A z then 0 else 1
    else if z ∈ r j then if D z then 2 else 3
    else if z ∈ r k then 5 else 4
  have unique (i : Fin 6) (z : B) (h : R i z) :
      z ∈ S ∧ z ≠ u ∧ z ≠ v ∧ z ≠ x ∧ z ≠ y ∧ tag z = i := by
    have nj0 (p : z ∈ r j) : z ∉ r 0 := fun m => nj (apart j 0 z p m)
    have nk0 (p : z ∈ r k) : z ∉ r 0 := fun m => nk (apart k 0 z p m)
    have nkj (p : z ∈ r k) : z ∉ r j := fun m => jk (apart j k z m p)
    have l (p : z ∈ r 0) : z ≠ y := fun eq => nj (apart j 0 z (eq.symm ▸ iy) p)
    have ri (p : z ∈ r j) : z ≠ x := fun eq => nj0 p (eq.symm ▸ ix)
    have fromSet (m : Fin 3) (p : z ∈ r m) (zx : z ≠ x) (zy : z ≠ y) (t : tag z = i) :
        z ∈ S ∧ z ≠ u ∧ z ≠ v ∧ z ≠ x ∧ z ≠ y ∧ tag z = i :=
      ⟨(inside _ _ p).1,(inside _ _ p).2.1,(inside _ _ p).2.2,zx,zy,t⟩
    fin_cases i
    · change A z at h
      obtain ⟨p,n⟩ := a z h
      exact fromSet _ p n (l p) (by simp [tag,p,h])
    · change C z at h
      obtain ⟨p,n⟩ := c z h
      exact fromSet _ p n (l p) (by simp [tag,p,show ¬A z from fun m => ac z m h])
    · change D z at h
      obtain ⟨p,n⟩ := d z h
      exact fromSet _ p (ri p) n (by simp [tag,nj0 p,p,h])
    · change E z at h
      obtain ⟨p,n⟩ := e z h
      exact fromSet _ p (ri p) n (by simp [tag,nj0 p,p,show ¬D z from fun m => de z m h])
    · change z ∈ S ∧ z ≠ u ∧ z ≠ v ∧ ∀ i, z ∉ r i at h
      obtain ⟨sz,nu,nv,o⟩ := h
      exact ⟨sz,nu,nv,fun eq => o _ (eq.symm ▸ ix),fun eq => o _ (eq.symm ▸ iy),by simp [tag,o]⟩
    · change z ∈ r k at h
      exact fromSet _ h (fun eq => nk0 h (eq.symm ▸ ix)) (fun eq => nkj h (eq.symm ▸ iy))
        (by simp [tag,nk0 h,nkj h,h])
  refine ⟨⟨R,fun i z h => (unique i z h).1,?_,?_,ux,vx,uy,vy,xy,uv⟩⟩
  · intro i z h
    obtain ⟨_,nu,nv,nx,ny,_⟩ := unique i z h
    exact ⟨nu,nv,nx,ny⟩
  · intro i j' z hi hj
    exact (unique i z hi).2.2.2.2.2.symm.trans (unique j' z hj).2.2.2.2.2

end HajosL4.Marked
