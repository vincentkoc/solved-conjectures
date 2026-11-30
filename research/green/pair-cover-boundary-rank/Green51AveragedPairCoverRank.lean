import Green51CoveredTripleRows
import Green51ResidualCircuitCoordinates
import Green51SharpBoundarySlack

/-! # Rank of a pair-covering row family under every binary contraction inequality -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51CircuitMatching
open scoped Classical
namespace Green51BoundaryRank

variable {V E I : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq I] [Fintype I]

theorem pair_cover_budget (C : Finset V) (Z : Finset E) (S : I → Finset V) (A : I → Finset E)
    (sc : ∀ i,S i⊆C) (az : ∀ i,A i⊆Z) (pair : ∀ P⊆C,P.card=2 → ∃ i,P⊆S i)
    (contract : ∀ P,(bits S P).card≤ P.card+(bits A P).card) :
    2*C.card≤3*Z.card+3 := by
  classical
  obtain ⟨X,_,three,clean⟩ := whole_rows C (univ : Finset I) S
  let W := C\X.biUnion S
  let H := Z\X.biUnion A
  obtain ⟨Q,sym,edge⟩ := clean_rows C W H S A sdiff_subset pair (fun i => clean i (mem_univ i))
  have zero := residual_controls C Z S A X az contract Q edge
  have full := sharp_slack_budget Q sym univ ⊥ _ zero
  rw [card_univ,Fintype.card_coe] at full
  norm_num at full
  have left := card_sdiff_add_card_eq_card (biUnion_subset.mpr (fun i (_ : i∈X) => sc i))
  have right := card_sdiff_add_card_eq_card (biUnion_subset.mpr (fun i (_ : i∈X) => az i))
  have positive := union_bound S A X (fun P _ => contract P)
  change W.card+(X.biUnion S).card=C.card at left
  change H.card+(X.biUnion A).card=Z.card at right
  change 2*W.card≤3*H.card+4*((X.card+(X.biUnion A).card-(X.biUnion S).card)/2)+3 at full
  omega

end Green51BoundaryRank

#print axioms Green51BoundaryRank.pair_cover_budget
