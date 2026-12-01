import Erdos722ErasedDirectionPlaneBijection

/-! All rows and columns and one diagonal suffice to put a rectangular
line grid in one scalar plane. The target affine space may be larger. -/
namespace Erdos722.TransversalGrids
open Set SublinePencils ErasedDirections
variable {S L : Type*} [Field S] [Field L]

def straight (F : Subfield L) (u : S → L) : Prop :=
  ∀ i j : S,i≠j → range u=line F (u i) (u j)

def gridTests (F : Subfield L) (g : S → S → L) : Prop :=
  (∀ j,straight F (fun i ↦ g i j)) ∧ (∀ i,straight F (g i)) ∧ straight F (fun i ↦ g i i)

def diagonalFlat (F : Subfield L) (g : S → S → L) :=
  flat F (g 0 0) (g 1 0-g 0 0) (g 1 1-g 0 0)

theorem grid_planar (F : Subfield L) (g : S → S → L) (test : gridTests F g)
    (c : S) (c0 : c≠0) (c1 : c≠1) (i j : S) : g i j∈diagonalFlat F g := by
  let P := diagonalFlat F g
  have origin : g 0 0∈P := ⟨0,0,by simp⟩
  have east : g 1 0∈P := ⟨1,0,by simp⟩
  have diag : g 1 1∈P := ⟨0,1,by simp⟩
  have fill {u : S → L} (h : straight F u) {x y : S} (xy : x≠y) (hx : u x∈P) (hy : u y∈P) (a : S) :
      u a∈P := by
    have on : u a∈line F (u x) (u y) := h x y xy ▸ mem_range_self a
    exact flat_closed F _ _ _ hx hy on
  have bottom (x : S) : g x 0∈P := fill (test.1 0) zero_ne_one origin east x
  have diagonal (x : S) : g x x∈P := fill test.2.2 zero_ne_one origin diag x
  have vertical (x : S) (nz : x≠0) (y : S) : g x y∈P := fill (test.2.1 x) nz.symm (bottom x) (diagonal x) y
  exact fill (test.1 j) c1 (vertical c c0 j) (vertical 1 one_ne_zero j) i

theorem full_grid_plane [Finite L] (F : Subfield L) (g : S → S → L) (test : gridTests F g)
    (inj : Function.Injective (fun z : S×S ↦ g z.1 z.2)) (orders : Nat.card S=Nat.card F)
    (c : S) (c0 : c≠0) (c1 : c≠1) :
    range (fun z : S×S ↦ g z.1 z.2)=diagonalFlat F g := by
  apply eq_of_subset_of_ncard_le _ _ (Set.toFinite _)
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    exact grid_planar F g test c c0 c1 i j
  · rw [ncard_range_of_injective inj,Nat.card_prod,orders]
    exact flat_card_le _ _ _ _

#print axioms straight
#print axioms gridTests
#print axioms diagonalFlat
#print axioms grid_planar
#print axioms full_grid_plane
end Erdos722.TransversalGrids
