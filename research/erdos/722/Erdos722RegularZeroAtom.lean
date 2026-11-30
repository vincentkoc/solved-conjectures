import Erdos722InvolutionUnionCounts
import Erdos722SparseLabelProbability
import Erdos722HigherRankFailureFraction

/-! The zero involution atom differs from successful regular labellings only by off-diagonal or higher-order matches. -/
namespace Erdos722.RegularPoisson
open Finset Equiv SparseTarget GlobalOverlap PoissonOverlap HigherRegularPacking CyclicPacking RegularPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

def successfulLabels (D : Finset (Finset G)) : Finset (Perm G) := univ \ failingLabels D

def zeroLabels (D T : Finset (Finset G)) : Finset (Perm G) := univ.filter fun e => common D T e=0

def residualLabels (D : Finset (Finset G)) : Finset (Perm G) :=
  univ.filter fun e => ∃ g : G,g≠1 ∧ ∃ A∈D,∃ B∈D,(A≠B ∨ 3≤orderOf g) ∧ translateMatch A B (Equiv.mulRight g) e

theorem involution_overlap_pos {D : Finset (Finset G)} {k : ℕ} (uniform : ∀ A∈D,A.card=k) (e : Perm G) :
    0<common D (involutionBlocks G k) e ↔
      ∃ g : G,orderOf g=2 ∧ ∃ A∈D,translateMatch A A (Equiv.mulRight g) e := by
  constructor
  · intro pos
    obtain ⟨B,hB⟩ := card_pos.mp pos
    obtain ⟨im,st⟩ := mem_inter.mp hB
    obtain ⟨A,a,rfl⟩ := mem_image.mp im
    obtain ⟨g,hg,fixed⟩ := mem_biUnion.mp st
    exact ⟨g,(mem_filter.mp hg).2,A,a,(mem_filter.mp fixed).2⟩
  · rintro ⟨g,og,A,a,fixed⟩
    apply card_pos.mpr
    refine ⟨A.map e.toEmbedding,mem_inter.mpr ⟨mem_image_of_mem _ a,?_⟩⟩
    exact mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,og⟩,mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,uniform A a]⟩,fixed⟩⟩

theorem successful_zero_counts {D : Finset (Finset G)} {k : ℕ} (uniform : ∀ A∈D,A.card=k) :
    (successfulLabels D).card ≤ (zeroLabels D (involutionBlocks G k)).card ∧
    (zeroLabels D (involutionBlocks G k)).card ≤ (successfulLabels D).card+(residualLabels D).card := by
  constructor
  · apply card_le_card
    intro e he
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra ne
    obtain ⟨g,og,A,a,fixed⟩ := (involution_overlap_pos uniform e).mp (Nat.pos_of_ne_zero ne)
    have ng : g≠1 := fun z => by simp [z] at og
    exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ _,g,ng,A,a,A,a,fixed⟩)
  · apply (card_le_card (t:=successfulLabels D ∪ residualLabels D) ?_).trans (card_union_le ..)
    intro e he
    by_cases fail : e∈failingLabels D
    · apply mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      obtain ⟨g,ng,A,a,B,b,hit⟩ := (mem_filter.mp fail).2
      refine ⟨g,ng,A,a,B,b,?_,hit⟩
      by_cases eq : A=B
      · subst B
        have no : orderOf g≠2 := fun og => (Nat.ne_of_gt ((involution_overlap_pos uniform e).mpr ⟨g,og,A,a,hit⟩)) (mem_filter.mp he).2
        have gt := orderOf_pos g
        have n1 : orderOf g≠1 := fun h => ng (orderOf_eq_one_iff.mp h)
        exact Or.inr (by omega)
      · exact Or.inl eq
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,fail⟩)

omit [Group G] in
theorem zero_labels_atom (D T : Finset (Finset G)) :
    ((zeroLabels D T).card:ℝ)/(Fintype.card G).factorial=blockAtom D T 0 := by
  simp only [zeroLabels,blockAtom,histogram,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

#print axioms involution_overlap_pos
#print axioms successful_zero_counts
#print axioms zero_labels_atom
end
end Erdos722.RegularPoisson
