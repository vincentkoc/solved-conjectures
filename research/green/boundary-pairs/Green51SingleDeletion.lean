import Green51HyperplaneSlabs

/-! # Changing one exceptional set into a sumset -/

open scoped Pointwise

namespace Green51BoundaryPairs
open Finset Green51HyperplaneRoots Green51FibreGraphs
open scoped Classical Pointwise
abbrev F := ZMod 2
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

theorem split_square (B : Finset V) :
    slab {0} B + slab {0} B = slab (insert 0 (B+B)) B := by
  ext ⟨a,x⟩
  rcases (show ∀ z:F, z=0 ∨ z=1 by decide) a with rfl|rfl
  · rw [internal_slice]
    simp only [slab_rows]
    simp [slab,pack_mem]
  · rw [off_slice]
    simp only [slab_rows,if_true,one_ne_zero,if_false]
    change x ∈ (0 : Finset V) + B ↔ _
    simp [slab,pack_mem]

theorem remove_missing (B : Finset V) (u : V) (hu : u≠0)
    (only : B+B=univ.erase u) :
    (slab univ B).erase (0,u) = slab {0} B + slab {0} B := by
  rw [split_square,only]
  ext ⟨a,x⟩
  rcases (show ∀ z:F, z=0 ∨ z=1 by decide) a with rfl|rfl
  · by_cases h : x=u <;> simp_all [slab,pack_mem]
  · simp [slab,pack_mem]

end Green51BoundaryPairs

#print axioms Green51BoundaryPairs.F
#print axioms Green51BoundaryPairs.split_square
#print axioms Green51BoundaryPairs.remove_missing
