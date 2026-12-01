import Erdos722ErasedPencilPartition
import Erdos722LocalPointReplication

/-! Exact numbers of omitted and retained blocks per tested pole. -/
namespace Erdos722.ErasedDirections
open Finset OnePoint SublinePencils
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
variable (E : Subfield K) [Fintype E]

noncomputable def tested (d : K) := (design E).filter fun B ↦ ∞∈B ∧ visible E d B

theorem omitted_count (d : K) (d0 : d≠0) : (omitted E d).card*Nat.card E=Fintype.card K := by
  classical
  let blocks := omitted E d
  let affine (B : Finset (OnePoint K)) := B.erase ∞
  have union : blocks.biUnion affine=(univ : Finset (OnePoint K)).erase ∞ := by
    ext z
    cases z with
    | infty => simp [affine]
    | coe z =>
      obtain ⟨B,⟨hb,bz⟩,_⟩ := omitted_partition E d d0 z
      exact iff_of_true (mem_biUnion.mpr ⟨B,hb,mem_erase.mpr ⟨coe_ne_infty z,bz⟩⟩) (by simp)
  have dis : (blocks : Set (Finset (OnePoint K))).PairwiseDisjoint affine := by
    intro A ha B hb ne
    apply disjoint_left.mpr
    intro z za zb
    obtain ⟨zi,am⟩ := mem_erase.mp za
    cases z with
    | infty => contradiction
    | coe z =>
      have un := omitted_partition E d d0 z
      exact ne (un.unique ⟨ha,am⟩ ⟨hb,(mem_erase.mp zb).2⟩)
  have fc (B : Finset (OnePoint K)) (hb : B∈blocks) : (affine B).card=Nat.card E := by
    obtain ⟨h,hi,_⟩ := mem_filter.mp hb
    change (B.erase ∞).card=_
    rw [card_erase_of_mem hi,((TwoPunctures.supports_of_order E.subtype B).mp h).2]
    omega
  have eq := congrArg card union
  rw [card_biUnion dis,sum_const_nat fc,card_erase_of_mem (mem_univ _),card_univ,
    show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option,Nat.add_sub_cancel] at eq
  exact eq

theorem tests_and_omissions (d : K) :
    ((tested E d).card+(omitted E d).card)*(Nat.card E).choose 2=(Fintype.card K).choose 2 := by
  classical
  have split := card_filter_add_card_filter_not (s:=(design E).filter fun B ↦ ∞∈B) (visible E d)
  have sum : (tested E d).card+(omitted E d).card=((design E).filter fun B ↦ ∞∈B).card := by
    simpa only [tested,omitted,filter_filter] using split
  rw [sum]
  have rep := BlockRefinements.point_replication (Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))) ∞
  simpa only [design,Nat.card_eq_fintype_card,show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option,
    Nat.add_sub_cancel] using rep

#print axioms tested
#print axioms omitted_count
#print axioms tests_and_omissions
end Erdos722.ErasedDirections
