import Green51PartialGraphSquares

/-! # Two disjoint sets of axis points whose mixed sums cover every nonzero point -/

open scoped Pointwise

namespace Green51SparseRootExamples
open Finset
open scoped Classical Pointwise
variable {X Y : Type*} [AddCommGroup X] [Module (ZMod 2) X] [Fintype X] [DecidableEq X]
variable [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y] [DecidableEq Y]

def horizontal (X : Type*) [Zero X] [Fintype X] [DecidableEq X] (e : Y) : Finset (X×Y) :=
  (univ×ˢ{0}) ∪ ((univ.erase 0)×ˢ{e})

def vertical (X : Type*) [Zero X] [DecidableEq X] (Y : Type*) [Zero Y] [Fintype Y] [DecidableEq Y] : Finset (X×Y) :=
  {0}×ˢ(univ.erase 0)

omit [Module (ZMod 2) X] [Module (ZMod 2) Y] in
theorem axes_disjoint (e : Y) : Disjoint (horizontal X e) (vertical X Y) := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ hx hy
  obtain ⟨zero,ny⟩ := mem_product.mp hy
  have zx : x=0 := mem_singleton.mp zero
  rcases mem_union.mp hx with left|right
  · exact (mem_erase.mp ny).1 (mem_singleton.mp (mem_product.mp left).2)
  · exact (mem_erase.mp (mem_product.mp right).1).1 zx

omit [Module (ZMod 2) X] in
theorem axes_cross (e : Y) (ne : e≠0) {w : X×Y} (nw : w≠0) :
    ∃ h∈horizontal X e, ∃ v∈vertical X Y, h+v=w := by
  obtain ⟨x,y⟩ := w
  by_cases z : y=0
  · subst y
    have hx : x≠0 := fun h => nw (Prod.ext h rfl)
    exact ⟨(x,e),by simp [horizontal,hx],(0,e),by simp [vertical,ne],
      Prod.ext (add_zero _) (ZModModule.add_self _)⟩
  · exact ⟨(x,0),by simp [horizontal],(0,y),by simp [vertical,z],Prod.ext (add_zero _) (zero_add _)⟩

omit [Module (ZMod 2) X] [Module (ZMod 2) Y] in
theorem axes_card (e : Y) (ne : e≠0) :
    ((horizontal X e)∪vertical X Y).card=2*Fintype.card X+Fintype.card Y-2 := by
  have dis : Disjoint ((univ : Finset X)×ˢ({0}:Finset Y)) ((univ.erase (0:X))×ˢ({e}:Finset Y)) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h j
    have l : y=0 := mem_singleton.mp (mem_product.mp h).2
    have r : y=e := mem_singleton.mp (mem_product.mp j).2
    exact ne (r.symm.trans l)
  rw [card_union_of_disjoint (axes_disjoint e),horizontal,card_union_of_disjoint dis,vertical]
  simp only [card_product,card_univ,card_singleton,mul_one,one_mul,card_erase_of_mem (mem_univ _)]
  have p := Fintype.card_pos (α:=X)
  have q := Fintype.card_pos (α:=Y)
  omega

end Green51SparseRootExamples

#print axioms Green51SparseRootExamples.horizontal
#print axioms Green51SparseRootExamples.vertical
#print axioms Green51SparseRootExamples.axes_disjoint
#print axioms Green51SparseRootExamples.axes_cross
#print axioms Green51SparseRootExamples.axes_card
