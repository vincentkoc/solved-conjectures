import Green51SeededRowPacking
import Green51AveragedPairCoverRank

/-! # Deleting a bounded set leaves at most three positions in every row -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51CircuitMatching
open scoped Classical
open Green51BoundaryRank
namespace Green51HigherCircuitCovers

variable {V E I : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq I] [Fintype I]

theorem seeded_pair_budget (C : Finset V) (Z : Finset E) (S : I → Finset V) (A : I → Finset E)
    (sc : ∀ i,S i⊆C) (az : ∀ i,A i⊆Z) (pair : ∀ P⊆C,P.card=2 → ∃ i,P⊆S i)
    (contract : ∀ P,(bits S P).card≤ P.card+(bits A P).card) (B : Finset I) :
    2*C.card+(B.biUnion S).card≤3*Z.card+3*B.card+3 := by
  classical
  obtain ⟨X,_,_,three,clean⟩ := extend_rows C (univ : Finset I) B S 2 (subset_univ _)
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

theorem three_point_remainder (C : Finset V) (Z : Finset E) (S : I → Finset V) (A : I → Finset E)
    (sc : ∀ i,S i⊆C) (az : ∀ i,A i⊆Z) (pair : ∀ P⊆C,P.card=2 → ∃ i,P⊆S i)
    (contract : ∀ P,(bits S P).card≤ P.card+(bits A P).card) :
    ∃ B : Finset I,B.card+2*C.card≤3*Z.card+3 ∧
      (B.biUnion S).card≤4*(3*Z.card+3-2*C.card) ∧ ∀ i,(S i\B.biUnion S).card≤3 := by
  classical
  obtain ⟨B,_,_,gain,clean⟩ := extend_rows C (univ : Finset I) ∅ S 3 (empty_subset _)
  simp only [biUnion_empty,card_empty,Nat.zero_add,Nat.mul_zero,Nat.add_zero] at gain
  have bound := seeded_pair_budget C Z S A sc az pair contract B
  refine ⟨B,by omega,by omega,?_⟩
  intro i
  have h := clean i (mem_univ _)
  have eq : S i\B.biUnion S=S i∩(C\B.biUnion S) := by
    ext v
    by_cases hs : v∈S i
    · simp [hs,sc i hs]
    · simp [hs]
  simpa only [eq] using h

end Green51HigherCircuitCovers

#print axioms Green51HigherCircuitCovers.seeded_pair_budget
#print axioms Green51HigherCircuitCovers.three_point_remainder
