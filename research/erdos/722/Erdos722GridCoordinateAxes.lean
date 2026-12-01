import Erdos722GridPlaneCoordinates

/-! The coordinate axes of a tested grid consist exactly of the first
row and column, even if the target has a larger ambient dimension. -/
namespace Erdos722.TransversalGrids
open Set SublinePencils
variable {S L : Type*} [Field S] [Field L]

theorem grid_coordinates (F : Subfield L) (g : S → S → L) (test : gridTests F g)
    (inj : Function.Injective (fun z : S×S ↦ g z.1 z.2)) (c : S) (c0 : c≠0) (c1 : c≠1) :
    let o := g 0 0
    let P := point F o (g 1 0-o) (g 0 1-o)
    Function.Injective P ∧ ∃ z : S → S → F×F,(∀ i j,g i j=P (z i j)) ∧
      z 0 0=(0,0) ∧ z 1 0=(1,0) ∧ z 0 1=(0,1) := by
  obtain ⟨uz,ind,plane⟩ := grid_axes_flat F g test inj c c0 c1
  let o := g 0 0
  let P := point F o (g 1 0-o) (g 0 1-o)
  have pi := point_injective F o _ _ uz ind
  obtain ⟨x,y⟩ := Classical.axiomOfChoice (fun ij : S×S ↦
    show ∃ z : F×F,g ij.1 ij.2=P z by
      obtain ⟨a,b,h⟩ := plane ij.1 ij.2
      exact ⟨(a,b),h⟩)
  let z (i j : S) := x (i,j)
  have real (i j : S) : g i j=P (z i j) := y (i,j)
  refine ⟨pi,z,real,pi ((real 0 0).symm.trans ?_),pi ((real 1 0).symm.trans ?_),pi ((real 0 1).symm.trans ?_)⟩ <;>
    simp [point,o]

theorem axis_coordinate_tests (F : Subfield L) (g : S → S → L) (test : gridTests F g)
    (inj : Function.Injective (fun z : S×S ↦ g z.1 z.2))
    {o u v : L} (pi : Function.Injective (point F o u v)) (z : S → S → F×F)
    (rep : ∀ i j,g i j=point F o u v (z i j))
    (oo : z 0 0=(0,0)) (east : z 1 0=(1,0)) (north : z 0 1=(0,1)) :
    (∀ i j,(z i j).2=0 ↔ j=0) ∧ (∀ i j,(z i j).1=0 ↔ i=0) := by
  have eq0 : g 0 0=o := by rw [rep,oo];simp [point]
  have eq1 : g 1 0=o+u := by rw [rep,east];simp [point]
  have eq2 : g 0 1=o+v := by rw [rep,north];simp [point]
  have row := test.1 0 0 1 zero_ne_one
  have col := test.2.1 0 0 1 zero_ne_one
  change range (fun i ↦ g i 0)=line F (g 0 0) (g 1 0) at row
  rw [eq0,eq1] at row
  rw [eq0,eq2] at col
  constructor
  · intro i j
    constructor
    · intro h
      have on : g i j∈line F o (o+u) := ⟨(z i j).1,by simp [rep,point,h]⟩
      obtain ⟨x,hx⟩ := row.symm ▸ on
      exact (congrArg Prod.snd (inj (a₁:=(x,0)) (a₂:=(i,j)) hx)).symm
    · rintro rfl
      obtain ⟨a,ha⟩ := row ▸ mem_range_self i
      have eq : z i 0=(a,0) := pi (by rw [←rep];simpa [point] using ha)
      exact congrArg Prod.snd eq
  · intro i j
    constructor
    · intro h
      have on : g i j∈line F o (o+v) := ⟨(z i j).2,by simp [rep,point,h]⟩
      obtain ⟨x,hx⟩ := col.symm ▸ on
      exact (congrArg Prod.fst (inj (a₁:=(0,x)) (a₂:=(i,j)) hx)).symm
    · rintro rfl
      obtain ⟨a,ha⟩ := col ▸ mem_range_self j
      have eq : z 0 j=(0,a) := pi (by rw [←rep];simpa [point] using ha)
      exact congrArg Prod.fst eq

#print axioms grid_coordinates
#print axioms axis_coordinate_tests
end Erdos722.TransversalGrids
