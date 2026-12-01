import Erdos722ErasedPencilTestCounts

/-! The blocks common to two distinct poles partition the remaining
points after the two poles are removed. -/
namespace Erdos722.ErasedDirections
open Finset OnePoint SublinePencils
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
variable (E : Subfield K) [Fintype E]

noncomputable def poleBlocks (p : OnePoint K) := (design E).filter fun B ↦ p∈B

theorem common_pencil_count (t s : OnePoint K) (ts : t≠s) :
    (poleBlocks E t ∩ poleBlocks E s).card*(Nat.card E-1)=Fintype.card K-1 := by
  classical
  let D := poleBlocks E t ∩ poleBlocks E s
  let pair : Finset (OnePoint K) := {t,s}
  have two : pair.card=2 := by simp [pair,ts]
  let part (B : Finset (OnePoint K)) := B\pair
  have design' := Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))
  have data {B : Finset (OnePoint K)} : B∈D ↔ B∈design E ∧ pair⊆B := by
    constructor
    · intro h
      obtain ⟨ht,hs⟩ := mem_inter.mp h
      exact ⟨(mem_filter.mp ht).1,insert_subset (mem_filter.mp ht).2 (singleton_subset_iff.mpr (mem_filter.mp hs).2)⟩
    · rintro ⟨hb,h⟩
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hb,h (mem_insert_self ..)⟩,
        mem_filter.mpr ⟨hb,h (mem_insert_of_mem (mem_singleton_self _))⟩⟩
  have uniq (z : OnePoint K) (out : z∉pair) :
      ∃! B : Finset (OnePoint K),B∈D ∧ z∈B := by
    have size : (insert z pair).card=3 := by rw [card_insert_of_notMem out,two]
    obtain ⟨B,⟨hb,sub⟩,un⟩ := design'.2 _ size
    refine ⟨B,⟨data.mpr ⟨hb,(insert_subset_iff.mp sub).2⟩,(insert_subset_iff.mp sub).1⟩,?_⟩
    rintro A ⟨hA,za⟩
    exact un A ⟨(data.mp hA).1,insert_subset za (data.mp hA).2⟩
  have eq : D.biUnion part=univ\pair := by
    ext z
    constructor
    · intro h
      obtain ⟨_,_,hz⟩ := mem_biUnion.mp h
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2⟩
    · intro h
      have out := (mem_sdiff.mp h).2
      obtain ⟨B,⟨hb,bz⟩,_⟩ := uniq z out
      exact mem_biUnion.mpr ⟨B,hb,mem_sdiff.mpr ⟨bz,out⟩⟩
  have dis : (D : Set (Finset (OnePoint K))).PairwiseDisjoint part := by
    intro A ha B hb ne
    apply disjoint_left.mpr
    intro z za zb
    exact ne ((uniq z (mem_sdiff.mp za).2).unique ⟨ha,(mem_sdiff.mp za).1⟩ ⟨hb,(mem_sdiff.mp zb).1⟩)
  have each (B : Finset (OnePoint K)) (hB : B∈D) : (part B).card=Nat.card E-1 := by
    change (B\pair).card=_
    rw [card_sdiff_of_subset (data.mp hB).2,two,((TwoPunctures.supports_of_order E.subtype _).mp (data.mp hB).1).2]
    omega
  have h := congrArg card eq
  rw [card_biUnion dis,sum_const_nat each,card_sdiff_of_subset (subset_univ _),two,card_univ,
    show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option] at h
  exact h.trans (by omega)

#print axioms poleBlocks
#print axioms common_pencil_count
end Erdos722.ErasedDirections
