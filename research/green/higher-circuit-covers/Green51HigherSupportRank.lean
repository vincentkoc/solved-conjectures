import Green51SeededRowPacking
import Green51AnchoredSetPairs
import Green51HigherCoverArithmetic
import Green51ResidualCircuitCoordinates
import Green51StarContractionRank

/-! # A finite syndrome bound for families covering every fixed-size subset -/

open scoped Pointwise

open Finset Green51CircuitMatching Green51BoundaryRank
open scoped BigOperators Classical
namespace Green51HigherCircuitCovers

variable {V E I : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq I] [Fintype I]

theorem seeded_support_bound (C : Finset V) (Z : Finset E) (S : I → Finset V) (A : I → Finset E)
    (k : ℕ) (hk : 2≤ k) (sc : ∀ i,S i⊆C) (az : ∀ i,A i⊆Z)
    (cover : ∀ P⊆C,P.card=k → ∃ i,P⊆S i)
    (contract : ∀ P,(bits S P).card≤ P.card+(bits A P).card) (B : Finset I) :
    k*C.card+(B.biUnion S).card≤(k+1)*Z.card+(k+1)*B.card+cost k := by
  classical
  obtain ⟨X,_,_,seed,clean⟩ := extend_rows C univ B S k (subset_univ _)
  let R := X.biUnion S
  let W := C\R
  let HZ := X.biUnion A
  let E' := Z\HZ
  let a := (X.card+HZ.card-R.card)/2
  have vertices : W.card+R.card=C.card := card_sdiff_add_card_eq_card (biUnion_subset.mpr fun i _ => sc i)
  have labels : E'.card+HZ.card=Z.card := card_sdiff_add_card_eq_card (biUnion_subset.mpr fun i _ => az i)
  have occupied := union_bound S A X (fun P _ => contract P)
  apply seeded_budget vertices labels occupied seed
  change k*W.card≤(k+1)*E'.card+2*k*a+cost k
  by_cases short : W.card< k-2
  · have h := Nat.mul_le_mul_left k short.le
    unfold cost
    omega
  · obtain ⟨H,hw,size⟩ := exists_subset_card_eq (show k-2≤ W.card by omega)
    have anchor : H.card+2=k := by omega
    have sw : W\H=(C\H)\R := by
      ext v
      by_cases vc : v∈C <;> by_cases vr : v∈R <;> by_cases vh : v∈H <;> simp [W,vc,vr,vh]
    have chosen := anchored_rows C W H E' S A k hw sdiff_subset anchor cover (fun i => clean i (mem_univ i))
    rw [sw] at chosen
    obtain ⟨Q,sym,edge⟩ := chosen
    have ctrl := residual_controls (C\H) Z S A X az contract Q edge
    have bound := slack_budget Q sym k univ ⊥ a ctrl
    have relative : k*((C\H)\R).card≤(k+1)*E'.card+2*k*a+k*(4*2^k+1) := by
      simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using bound
    apply residual_allowance (f:=((C\H)\R).card) _ relative
    have count := card_sdiff_add_card_eq_card hw
    rw [sw,size] at count
    exact count.ge

theorem support_bound (C : Finset V) (Z : Finset E) (S : I → Finset V) (A : I → Finset E)
    (k : ℕ) (hk : 2≤ k) (sc : ∀ i,S i⊆C) (az : ∀ i,A i⊆Z)
    (cover : ∀ P⊆C,P.card=k → ∃ i,P⊆S i) (contract : ∀ P,(bits S P).card≤ P.card+(bits A P).card) :
    k*C.card≤(k+1)*Z.card+cost k := by
  simpa using seeded_support_bound C Z S A k hk sc az cover contract ∅

end Green51HigherCircuitCovers

#print axioms Green51HigherCircuitCovers.seeded_support_bound
#print axioms Green51HigherCircuitCovers.support_bound
