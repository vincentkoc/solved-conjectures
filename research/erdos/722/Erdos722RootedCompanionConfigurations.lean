import Erdos722FiveIntersectionSeed

/-! Thirteen labelled copies of the seventeen-point design at one root block.
The reference and the next six contain the root. The last six avoid every reference block. -/
namespace Erdos722.FivePointSharing
open Finset FiveIntersectionSpectrum

def rootBlock : Finset (Fin 17) := {0,1,2,6,13}

private def labels : Fin 13 → Fin 17 → Fin 17 := ![
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],
  ![0,1,2,5,15,8,6,16,9,10,4,3,14,13,7,12,11],
  ![0,1,2,5,14,11,6,10,16,3,7,9,8,13,12,4,15],
  ![0,1,2,15,14,9,6,16,7,4,8,11,10,13,5,12,3],
  ![0,1,2,16,3,5,6,11,7,8,15,10,12,13,4,14,9],
  ![0,1,2,12,7,5,6,10,9,3,11,14,16,13,15,4,8],
  ![0,1,2,4,16,10,6,11,12,9,7,8,5,13,14,3,15],
  ![4,0,9,12,10,16,14,11,5,3,6,8,13,2,1,7,15],
  ![11,12,15,3,14,6,5,1,16,2,0,10,7,13,9,4,8],
  ![3,6,11,15,13,12,9,8,14,7,2,4,0,5,16,10,1],
  ![1,3,2,0,11,4,10,8,15,7,12,14,13,6,16,5,9],
  ![3,15,0,13,7,2,14,8,16,1,12,4,9,11,10,6,5],
  ![16,9,11,3,10,4,8,14,2,1,13,0,15,5,7,12,6]]

private theorem injective_labels : ∀ i, Function.Injective (labels i) := by
  change ∀ i x y, labels i x=labels i y → x=y
  decide +kernel

noncomputable def perm (i : Fin 13) : Equiv.Perm (Fin 17) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (injective_labels i))

theorem perm_zero : perm 0=Equiv.refl _ := by
  apply Equiv.ext
  change ∀ x, labels 0 x=x
  decide +kernel

noncomputable def optionBlocks (i : Fin 13) : Finset (Finset (Fin 17)) :=
  pattern.map (perm i).finsetCongr.toEmbedding

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem intersections : ∀ i j : Fin 13,i<j →
    optionBlocks i ∩ optionBlocks j = if j.val≤6 then {rootBlock} else ∅ := by decide +kernel

#print axioms perm_zero
#print axioms intersections
end Erdos722.FivePointSharing
