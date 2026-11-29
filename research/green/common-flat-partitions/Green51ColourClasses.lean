import Mathlib

/-! # A partition of a finite input by the colours of its points -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51ColouredSubbases

variable {G : Type*} [DecidableEq G] {L : ℕ}

def cell (A : Finset G) (f : A → Fin L) (i : Fin L) : Finset G :=
  (A.attach.filter (fun x => f x=i)).map (Function.Embedding.subtype _)

theorem in_cell {A : Finset G} (f : A → Fin L) (i : Fin L) (x : A) :
    x.val∈cell A f i ↔ f x=i := by
  simp [cell,Finset.mem_map]

theorem cell_sub (A : Finset G) (f : A → Fin L) (i : Fin L) : cell A f i⊆A := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
  exact y.property

theorem cells_disjoint (A : Finset G) (f : A → Fin L) : Pairwise (fun i j => Disjoint (cell A f i) (cell A f j)) := by
  intro i j ne
  apply disjoint_left.mpr
  intro x hi hj
  let y : A := ⟨x,cell_sub A f i hi⟩
  exact ne (((in_cell f i y).mp hi).symm.trans ((in_cell f j y).mp hj))

theorem cells_cover (A : Finset G) (f : A → Fin L) : univ.biUnion (cell A f)=A := by
  apply Subset.antisymm (biUnion_subset.mpr fun i _ => cell_sub A f i)
  intro x hx
  let y : A := ⟨x,hx⟩
  exact mem_biUnion.mpr ⟨f y,mem_univ _,(in_cell f _ y).mpr rfl⟩

end Green51ColouredSubbases

#print axioms Green51ColouredSubbases.cell
#print axioms Green51ColouredSubbases.in_cell
#print axioms Green51ColouredSubbases.cell_sub
#print axioms Green51ColouredSubbases.cells_disjoint
#print axioms Green51ColouredSubbases.cells_cover
