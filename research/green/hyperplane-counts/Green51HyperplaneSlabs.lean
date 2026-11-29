import Green51HyperplaneRecognition

/-! # Recognizing every set that contains a fixed hyperplane -/

open scoped Pointwise

namespace Green51HyperplaneRoots
open Finset Green51FibreGraphs
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G] [Fintype G]

def slab (P Q : Finset G) : Finset (ZMod 2 × G) :=
  pack fun b => if b = 0 then P else Q

theorem slab_rows (P Q : Finset G) (b : ZMod 2) :
    rows (slab P Q) b = if b=0 then P else Q := by
  ext z
  simp [rows, slab, pack_mem]

theorem internal_slice (A : Finset (ZMod 2 × G)) (v : G) :
    (0,v) ∈ A+A ↔ v ∈ (rows A 0 + rows A 0) ∪ (rows A 1 + rows A 1) := by
  rw [vertical, mem_union]
  constructor
  · rintro ⟨w, hw⟩
    rcases (show ∀ z : ZMod 2, z=0 ∨ z=1 by decide) w with rfl|rfl
    · exact Or.inl hw
    · exact Or.inr hw
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

theorem root_equations (B : Finset G) (A : Finset (ZMod 2 × G)) :
    A+A = slab univ B ↔ rows A 0 + rows A 1 = B ∧
      (rows A 0 + rows A 0) ∪ (rows A 1 + rows A 1) = univ := by
  constructor
  · intro rep
    constructor
    · ext v
      rw [← off_slice, rep]
      simp [slab, pack_mem]
    · apply eq_univ_of_forall
      intro v
      rw [← internal_slice, rep]
      simp [slab, pack_mem]
  · rintro ⟨cross, full⟩
    ext ⟨w, v⟩
    rcases (show ∀ z : ZMod 2, z=0 ∨ z=1 by decide) w with rfl|rfl
    · rw [internal_slice, full]
      simp [slab, pack_mem]
    · rw [off_slice, cross]
      simp [slab, pack_mem]

theorem hyperplane_recognition (B : Finset G) :
    (∃ A : Finset (ZMod 2 × G), A + A = slab univ B) ↔ B = ∅ ∨ B + B = univ := by
  rw [← two_fibre_test]
  constructor
  · rintro ⟨A, rep⟩
    exact ⟨_, _, (root_equations _ _).1 rep⟩
  · rintro ⟨P,Q,cross,full⟩
    refine ⟨slab P Q, (root_equations _ _).2 ?_⟩
    simpa [slab_rows] using And.intro cross full

end Green51HyperplaneRoots

#print axioms Green51HyperplaneRoots.slab
#print axioms Green51HyperplaneRoots.slab_rows
#print axioms Green51HyperplaneRoots.internal_slice
#print axioms Green51HyperplaneRoots.root_equations
#print axioms Green51HyperplaneRoots.hyperplane_recognition
