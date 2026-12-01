import Erdos722AffineQuadrangleFrames
import Erdos722AffineCircleSections

/-! Three affine points forming a frame determine an ordinary circle in
each of the Steiner designs: their common block cannot contain infinity. -/
namespace Erdos722.EllipsePencil
open Finset OvoidSections
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable section

def Frame.through (F : Frame K) (B : Finset (Label K)) : Prop :=
  some (F.point 0 0)∈B ∧ some (F.point 1 0)∈B ∧ some (F.point 0 1)∈B

def Frame.anchors (F : Frame K) : Finset (Label K) :=
  {some (F.point 0 0),some (F.point 1 0),some (F.point 0 1)}

omit [Fintype K] in
theorem Frame.anchor_card (F : Frame K) : F.anchors.card=3 := by
  have one : F.point 0 0≠F.point 1 0 := fun h ↦ zero_ne_one (F.point_inj h).1
  have two : F.point 0 0≠F.point 0 1 := fun h ↦ zero_ne_one (F.point_inj h).2
  have three : F.point 1 0≠F.point 0 1 := fun h ↦ one_ne_zero (F.point_inj h).1
  simp [Frame.anchors,one,two,three]

theorem Frame.affine_block (F : Frame K) (N : K → K → K) {B : Finset (Label K)}
    (circ : circle N B) (h : F.through B) : none∉B := by
  intro inf
  let O := F.point 0 0
  let E := F.point 1 0
  have diff : (O.1,O.2)≠(E.1,E.2) := fun e ↦ zero_ne_one (F.point_inj e).1
  have unique := pointed_unique N O.1 O.2 E.1 E.2 diff
  have eq : B=pointedLine O.1 O.2 E.1 E.2 :=
    unique.unique ⟨circ,inf,h.1,h.2.1⟩
      ⟨⟨line_card _ _ _ _ diff,_,_,_,_,line_plane N _ _ _ _ diff⟩,line_points ..⟩
  have third := h.2.2
  rw [eq] at third
  simp only [pointedLine,mem_insert,Option.some_ne_none,false_or] at third
  obtain ⟨t,_,mem⟩ := mem_image.mp third
  have claim : F.point t 0=F.point 0 1 := by
    simpa [O,E,Frame.point,mul_comm] using Option.some.inj mem
  exact zero_ne_one (F.point_inj claim).2

omit [CharP K 2] in
theorem Frame.anchor_exists (F : Frame K) {D : Finset (Finset (Label K))}
    (three : F.anchors.card=3) (des : D.IsBlockDesign 3 (Fintype.card K+1)) :
    ∃ B∈D,F.through B := by
  obtain ⟨B,⟨hb,inc⟩,_⟩ := des.2 F.anchors three
  refine ⟨B,hb,inc ?_,inc ?_,inc ?_⟩ <;> simp [Frame.anchors]

#print axioms Frame.through
#print axioms Frame.anchors
#print axioms Frame.anchor_card
#print axioms Frame.affine_block
#print axioms Frame.anchor_exists
end
end Erdos722.EllipsePencil
