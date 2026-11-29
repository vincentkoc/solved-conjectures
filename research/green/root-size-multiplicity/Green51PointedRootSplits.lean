import Green51LinearFibreSpectrum
import Green51RankThreeGraphRoots

/-! # Two pointed factors giving roots of the same one-hole square -/

open scoped Pointwise

namespace Green51NestedRootSizes

open Finset Green51OneHoleRoots Green51FibreGraphs Green51BoundaryPairs Green51HyperplaneRoots
open scoped Classical Pointwise
variable {V K : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable [AddCommGroup K] [Fintype K] [DecidableEq K]

def Split (B : Finset V) (u : V) (c d : ℕ) : Prop :=
  ∃ C D : Finset V, 0∈C ∧ 0∈D ∧ C.card=c ∧ D.card=d ∧ C+D=B ∧ (C+C)∪(D+D)=univ.erase u

theorem swap_split {B : Finset V} {u : V} {c d : ℕ} (h : Split B u c d) : Split B u d c := by
  obtain ⟨C,D,zc,zd,hc,hd,add,sq⟩ := h
  exact ⟨D,C,zd,zc,hd,hc,(add_comm ..).trans add,(union_comm ..).trans sq⟩

theorem split_root [Module (ZMod 2) V] {B : Finset V} {u : V} (nz : u≠0) (hole : B+B=univ.erase u)
    {c d : ℕ} (h : Split B u c d) :
    ∃ A : Finset (ZMod 2×V), A+A=modified B ∧ A.card=c+d ∧ (rows A 0).card=c ∧ (rows A 1).card=d := by
  obtain ⟨C,D,_,_,hc,hd,add,sq⟩ := h
  let A := slab C D
  have f0 : rows A 0=C := by simp [A,slab_rows]
  have f1 : rows A 1=D := by simp [A,slab_rows]
  refine ⟨A,?_,by rw [root_card_sum,f0,f1,hc,hd],f0 ▸ hc,f1 ▸ hd⟩
  rw [modified_rows _ _ nz hole]
  ext ⟨a,v⟩
  rcases (show ∀ a : ZMod 2, a=0 ∨ a=1 by decide) a with rfl|rfl
  · rw [internal_slice,f0,f1,sq]; simp [slab,pack_mem]
  · rw [off_slice,f0,f1,add]; simp [slab,pack_mem]

theorem split_transport (e : V≃+K) {B : Finset V} {u : V} {c d : ℕ} (h : Split B u c d) :
    Split (B.image e) (e u) c d := by
  obtain ⟨C,D,zc,zd,hc,hd,add,sq⟩ := h
  refine ⟨C.image e,D.image e,by simpa using mem_image_of_mem e zc,by simpa using mem_image_of_mem e zd,
    (card_image_of_injective _ e.injective).trans hc,(card_image_of_injective _ e.injective).trans hd,?_,?_⟩
  · rw [←image_add,add]
  · rw [←image_add,←image_add,←image_union,sq]
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp [e.injective.eq_iff]

end Green51NestedRootSizes

#print axioms Green51NestedRootSizes.Split
#print axioms Green51NestedRootSizes.swap_split
#print axioms Green51NestedRootSizes.split_root
#print axioms Green51NestedRootSizes.split_transport
