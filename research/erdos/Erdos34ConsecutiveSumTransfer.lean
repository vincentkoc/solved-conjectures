import Erdos34ExceptionalCutPairs

/-! Compare the literal consecutive sums of two permutations. At ordinary
cuts only the difference set of prefix discrepancies enters the estimate. -/

open Finset Erdos34PermutationPrefixSums Erdos34ExceptionalCutPairs
open scoped Pointwise

namespace Erdos34ConsecutiveSumTransfer

theorem coverage {n : ℕ} (f g : Fin (n+1) → ℤ) (bad : Finset (Fin (n+1))) (D : Finset ℤ)
    (good : ∀ i, i∉bad → f i-g i∈D) :
    values f ⊆ (values g+(D-D)) ∪ losses f bad := by
  intro z hz
  obtain ⟨i,j,lt,rfl⟩ := mem_values.mp hz
  by_cases hi : i∈bad
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,left_incident f lt⟩)
  by_cases hj : j∈bad
  · exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,right_incident f lt⟩)
  apply mem_union_left _
  apply mem_add.mpr
  refine ⟨g j-g i,mem_values.mpr ⟨i,j,lt,rfl⟩,(f j-g j)-(f i-g i),?_,by ring⟩
  exact mem_sub.mpr ⟨_,good j hj,_,good i hi,rfl⟩

theorem count {n : ℕ} (f g : Fin (n+1) → ℤ) (bad : Finset (Fin (n+1))) (D : Finset ℤ)
    (good : ∀ i, i∉bad → f i-g i∈D) :
    (values f).card ≤ (values g).card*(D-D).card + bad.card*n :=
  (card_le_card (coverage f g bad D good)).trans
    ((card_union_le _ _).trans (add_le_add card_add_le (card_losses f bad)))

theorem permutation_transfer {n : ℕ} (p q : Equiv.Perm (Fin n)) (bad : Finset (Fin (n+1)))
    (D : Finset ℤ) (good : ∀ i, i∉bad → prefixSum p i-prefixSum q i∈D) :
    (Erdos34.consecutiveSums n p).card ≤
      (Erdos34.consecutiveSums n q).card*(D-D).card+bad.card*n := by
  simpa only [card_host] using count (prefixSum p) (prefixSum q) bad D good

end Erdos34ConsecutiveSumTransfer
