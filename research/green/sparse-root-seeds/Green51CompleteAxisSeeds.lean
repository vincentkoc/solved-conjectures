import Green51CrossAxisCover

/-! # A partially defined graph covering all nonzero first-coordinate differences -/

open scoped Pointwise

namespace Green51SparseRootExamples
open Finset Green51FibreGraphs Green51OneHoleRoots
open scoped Classical Pointwise
variable {Z X Y V : Type*}
variable [AddCommGroup Z] [Module (ZMod 2) Z] [Fintype Z] [DecidableEq Z]
variable [AddCommGroup X] [Module (ZMod 2) X] [Fintype X] [DecidableEq X]
variable [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y] [DecidableEq Y]
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

def axisSeed (Z X : Type*) [Fintype Z] [Zero X] [Fintype X] [DecidableEq X] (e : Y) : Finset (Z×(X×Y)) :=
  univ ×ˢ (horizontal X e ∪ vertical X Y)

def axisLabel (f : Z→V) (p : Z×(X×Y)) : V := if p.2∈vertical X Y then f p.1 else 0

omit [Module (ZMod 2) Z] [Module (ZMod 2) X] [Module (ZMod 2) Y] [DecidableEq Z] in
theorem axis_seed_nonempty (e : Y) (he : e≠0) : (axisSeed Z X e).Nonempty :=
  ⟨(0,(0,e)),mem_product.mpr ⟨mem_univ _,mem_union_right _ (by simp [vertical,he])⟩⟩

omit [Module (ZMod 2) Z] [Module (ZMod 2) X] [Module (ZMod 2) Y] [DecidableEq Z] [AddCommGroup Z] in
theorem axis_seed_card (e : Y) (he : e≠0) :
    (axisSeed Z X e).card=Fintype.card Z*(2*Fintype.card X+Fintype.card Y-2) := by
  rw [axisSeed,card_product,card_univ,axes_card e he]

theorem axis_seed_complete (f : Z→V) (good : Complete f) (e : Y) (he : e≠0) :
    CompleteOn (axisSeed Z X e) (axisLabel f) := by
  rintro ⟨t,k⟩ nz a
  by_cases hk : k=0
  · subst k
    have nt : t≠0 := fun h => nz (Prod.ext h rfl)
    obtain ⟨z,hz⟩ := good.2 t nt a
    have hv : ((0:X),e)∈vertical X Y := by simp [vertical,he]
    refine ⟨(z,(0,e)),mem_product.mpr ⟨mem_univ _,mem_union_right _ hv⟩,?_,?_⟩
    · change (z+t,((0:X),e)+0)∈axisSeed Z X e
      rw [add_zero]
      exact mem_product.mpr ⟨mem_univ _,mem_union_right _ hv⟩
    · change (if (0,e)∈vertical X Y then f z else 0)+(if ((0:X),e)+0∈vertical X Y then f (z+t) else 0)=a
      simpa only [add_zero,if_pos hv] using hz
  · obtain ⟨h,hh,v,hv,eq⟩ := axes_cross e he hk
    obtain ⟨z,hz⟩ := good.1 a
    have hv' : h+k=v := by rw [←eq,←add_assoc,ZModModule.add_self,zero_add]
    have hn : h∉vertical X Y := fun m => disjoint_left.mp (axes_disjoint e) hh m
    have ht : z+t+t=z := by rw [add_assoc,ZModModule.add_self,add_zero]
    refine ⟨(z+t,h),mem_product.mpr ⟨mem_univ _,mem_union_left _ hh⟩,?_,?_⟩
    · change (z+t+t,h+k)∈axisSeed Z X e
      rw [ht,hv']
      exact mem_product.mpr ⟨mem_univ _,mem_union_right _ hv⟩
    · change (if h∈vertical X Y then f (z+t) else 0)+(if h+k∈vertical X Y then f (z+t+t) else 0)=a
      simpa only [if_neg hn,hv',ht,if_pos hv,zero_add] using hz

end Green51SparseRootExamples

#print axioms Green51SparseRootExamples.axisSeed
#print axioms Green51SparseRootExamples.axisLabel
#print axioms Green51SparseRootExamples.axis_seed_nonempty
#print axioms Green51SparseRootExamples.axis_seed_card
#print axioms Green51SparseRootExamples.axis_seed_complete
