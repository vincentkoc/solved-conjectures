import Green51SeededRowPacking

/-! # Counting covered subsets on the residual circuit positions -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51SparseDirections

variable {I V : Type*} [DecidableEq I] [DecidableEq V] [Fintype I]

theorem count_subsets (W : Finset V) (S : I → Finset V) (k h : ℕ)
    (cover : ∀ P ⊆ W,P.card = k → ∃ i,P ⊆ S i) (small : ∀ i,(S i ∩ W).card ≤ h) :
    W.card.choose k ≤ Fintype.card I * h.choose k := by
  classical
  let rows (i : I) := (S i ∩ W).powersetCard k
  have included : W.powersetCard k ⊆ univ.biUnion rows := by
    intro P hp
    obtain ⟨pw,size⟩ := mem_powersetCard.mp hp
    obtain ⟨i,inc⟩ := cover P pw size
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_powersetCard.mpr ⟨subset_inter inc pw,size⟩⟩
  have upper := card_le_card included
  rw [card_powersetCard] at upper
  apply (upper.trans (card_biUnion_le (s := univ) (t := rows))).trans
  calc ∑ i : I,(rows i).card ≤ ∑ _ : I,h.choose k := sum_le_sum (fun i _ => by
        simpa [rows] using Nat.choose_le_choose k (small i))
       _ = _ := by simp [Nat.mul_comm]

end Green51SparseDirections

#print axioms Green51SparseDirections.count_subsets
