import Green51ClippedCircuitRows
import Green51PairCoverDefect
import Green51StarContractionRank

/-! # Extracting disjoint triples near equality in the pair-cover rank bound -/

open scoped Pointwise

open Finset Green51CircuitMatching Green51BoundaryRank Green51HigherCircuitCovers
open scoped BigOperators Classical
namespace Green51RowPacking

variable {I V E : Type*} [DecidableEq I] [DecidableEq V] [DecidableEq E] [Fintype I]

theorem triple_packing (C : Finset V) (Z : Finset E) (S : I → Finset V) (A : I → Finset E)
    (sc : ∀ i,S i⊆C) (az : ∀ i,A i⊆Z) (pair : ∀ P⊆C,P.card=2 → ∃ i,P⊆S i)
    (contract : ∀ P,(bits S P).card≤P.card+(bits A P).card) :
    let D := 3*Z.card+3-2*C.card
    ∃ K⊆C,K.card≤4*D ∧ ∃ X : Finset I,
      (X : Set I).PairwiseDisjoint (fun i => S i\K) ∧ (∀ i∈X,(S i\K).card=3) ∧
      C.card≤3*X.card+40*D+285 ∧ Z.card≤2*X.card+27*D+189 ∧
      ∀ P⊆X,2*P.card≤(bits A P).card := by
  classical
  let D := 3*Z.card+3-2*C.card
  have Dspec := Nat.sub_add_cancel (pair_cover_budget C Z S A sc az pair contract)
  change D+2*C.card=3*Z.card+3 at Dspec
  obtain ⟨B,_,bs,three⟩ := three_point_remainder C Z S A sc az pair contract
  let K := B.biUnion S
  let C' := C\K
  let V' (i : I) := S i\K
  have kc : K⊆C := biUnion_subset.mpr (fun i _ => sc i)
  have count := card_sdiff_add_card_eq_card kc
  change C'.card+K.card=C.card at count
  have free : ∀ i,V' i⊆C' := fun i x hx => mem_sdiff.mpr ⟨sc i (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have p' (P : Finset V) (pc : P⊆C') (sz : P.card=2) : ∃ i,P⊆V' i := by
    obtain ⟨i,sub⟩ := pair P (pc.trans sdiff_subset) sz
    exact ⟨i,fun x hx => mem_sdiff.mpr ⟨sub hx,(mem_sdiff.mp (pc hx)).2⟩⟩
  have ct (P : Finset I) : (bits V' P).card≤P.card+(bits A P).card := by
    rw [show bits V' P=bits S P\K from clipped_bits S K P]
    exact (card_le_card sdiff_subset).trans (contract P)
  obtain ⟨X,_,pack,clean⟩ := whole_rows C' (univ : Finset I) V'
  obtain ⟨sep,sz⟩ := tight_rows V' X 3 (fun i _ => three i) pack
  let R := X.biUnion V'
  let H := X.biUnion A
  let W := C'\R
  let E' := Z\H
  obtain ⟨Q,sym,edge⟩ := clean_rows C' W E' V' A sdiff_subset p' (fun i => clean i (mem_univ i))
  have zero := residual_controls C' Z V' A X az ct Q edge
  have full := slack_budget Q sym 3 univ ⊥ _ zero
  rw [card_univ,Fintype.card_coe] at full
  norm_num at full
  change 3*W.card≤4*E'.card+99+6*((X.card+H.card-R.card)/2) at full
  have rv := card_sdiff_add_card_eq_card (biUnion_subset.mpr fun i (_ : i∈X) => free i)
  have eh := card_sdiff_add_card_eq_card (biUnion_subset.mpr fun i (_ : i∈X) => az i)
  change W.card+R.card=C'.card at rv
  change E'.card+H.card=Z.card at eh
  have occ := union_bound V' A X (fun P _ => ct P)
  change R.card≤X.card+H.card at occ
  change 3*X.card≤R.card at pack
  change K.card≤4*D at bs
  refine ⟨K,kc,bs,X,sep,sz,by omega,by omega,?_⟩
  intro P hp
  have pp : (P : Set I).PairwiseDisjoint V' := fun _ a _ b ne => sep (hp a) (hp b) ne
  have word := triple_expansion V' P pp (fun i h => sz i (hp h))
  have bound := ct P
  omega

end Green51RowPacking

#print axioms Green51RowPacking.triple_packing
