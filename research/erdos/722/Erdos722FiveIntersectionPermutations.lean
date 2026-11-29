import Erdos722FiveIntersectionSeed
import Erdos722FiveBlockSumInterval

/-! Permutations of the seventeen points with prescribed numbers of common blocks. -/
namespace Erdos722.FiveIntersectionSpectrum
open Finset

private def score : Fin 19 → ℕ := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,23,24,38,68]

private def labels : Fin 19 → Fin 17 → Fin 17 := ![
  ![0,4,3,11,5,10,6,7,8,9,1,15,12,13,14,2,16],
  ![0,4,9,3,2,5,7,15,1,8,10,11,12,13,14,6,16],
  ![0,12,2,3,4,14,6,5,7,9,10,11,15,13,1,8,16],
  ![12,1,2,3,4,5,9,16,8,15,10,11,0,13,14,7,6],
  ![0,3,2,5,4,11,6,7,8,9,10,13,1,12,14,15,16],
  ![14,1,2,3,4,5,16,7,8,9,10,13,12,0,11,15,6],
  ![3,2,9,6,4,5,1,7,8,0,10,11,12,13,14,15,16],
  ![0,1,2,3,4,5,15,7,10,9,8,11,12,13,6,16,14],
  ![0,1,2,3,15,5,10,7,8,9,4,11,12,13,6,14,16],
  ![0,1,9,3,4,5,6,2,8,11,10,15,12,13,14,7,16],
  ![3,1,2,0,4,8,6,7,10,9,12,11,5,13,14,15,16],
  ![0,10,2,3,4,5,6,7,8,9,14,13,12,11,1,15,16],
  ![8,7,2,3,4,5,6,1,0,9,10,15,12,13,14,11,16],
  ![0,1,8,2,4,5,6,7,3,9,10,13,12,11,14,15,16],
  ![0,1,14,3,4,5,6,7,8,9,10,11,2,13,16,15,12],
  ![0,1,2,3,4,7,6,12,8,9,10,11,5,13,14,15,16],
  ![0,1,2,15,4,5,6,7,8,9,10,11,12,13,16,3,14],
  ![0,10,2,3,4,5,6,7,8,9,1,11,12,13,14,15,16],
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]]

private theorem labels_injective : ∀ j, Function.Injective (labels j) := by
  change ∀ j x y, labels j x=labels j y → x=y
  decide +kernel

private noncomputable def option (j : Fin 19) : Equiv.Perm (Fin 17) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (labels_injective j))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem hits : ∀ j : Fin 19,
    (pattern ∩ pattern.map (option j).finsetCongr.toEmbedding).card=score j := by
  decide +kernel

theorem local_overlap {a : ℕ} (ha : Allowed a) :
    ∃ g : Equiv.Perm (Fin 17), (pattern ∩ pattern.map g.finsetCongr.toEmbedding).card=a := by
  have choose : ∃ j, score j=a := by
    rcases ha with h|rfl|rfl|rfl|rfl
    · have h' : ∀ i : Fin 15, score (Fin.castLE (by decide : 15≤19) i)=i.val := by decide +kernel
      exact ⟨_,h' ⟨a,by omega⟩⟩
    · exact ⟨15,rfl⟩
    · exact ⟨16,rfl⟩
    · exact ⟨17,rfl⟩
    · exact ⟨18,rfl⟩
  obtain ⟨j,rfl⟩ := choose
  exact ⟨option j,hits j⟩

#print axioms local_overlap
end Erdos722.FiveIntersectionSpectrum
