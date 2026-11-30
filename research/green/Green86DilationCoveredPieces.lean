import Green86DilationAffineSets

/-! Pass from bounds on translated pieces to the sliding-interval count
on their union, using the reciprocal of the union's full cardinality. -/

namespace Green86DilationCoveredPieces

open Finset Green86DilationAffineSets Green86DilationIntervalTransfer

variable {J : Type*}

theorem count_le (A : Finset ℤ) (F : Finset J) (S : J → Finset ℤ)
    (covers : A ⊆ F.biUnion S) (sizes : ∀ j∈F, (S j).card≤A.card)
    (θ t : ℝ) :
    Green86.numInInterval A θ t ≤ ∑ j ∈ F, Green86.numInInterval (S j) θ t := by
  classical
  let B (P : Finset ℤ) := P.filter fun x : ℤ => Int.fract (θ*(x:ℝ)-t)<1/(P.card:ℝ)
  have inc : B A ⊆ F.biUnion (fun j => B (S j)) := by
    intro x hx
    obtain ⟨hA,good⟩ := mem_filter.mp hx
    obtain ⟨j,hj,inS⟩ := mem_biUnion.mp (covers hA)
    have small : 0 < ((S j).card:ℝ) := by exact_mod_cast card_pos.mpr ⟨x,inS⟩
    have le : (1:ℝ)/A.card ≤ 1/(S j).card := one_div_le_one_div_of_le small
      (by exact_mod_cast sizes j hj)
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨inS,good.trans_le le⟩⟩
  exact (card_le_card inc).trans card_biUnion_le

end Green86DilationCoveredPieces

#print axioms Green86DilationCoveredPieces.count_le
