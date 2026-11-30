import Erdos722OrientedSourceCensus
import Erdos722OddTargetCensus
import Erdos722MarkedPermutationLaw
import Erdos722RegularZeroAtom

/-! With odd block size only disjoint, distinct block matches survive at leading order. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv CyclicPacking RegularPacking HigherRegularPacking RegularPoisson BlockRefinements
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

def oddExceptional (D : Finset (Finset G)) (r k : ℕ) :=
  ((univ : Finset G).erase 1).biUnion fun g =>
    ((range r).erase 0).biUnion (rankMatchLabels D (Equiv.mulRight g))∪D.biUnion (blockHit (fixedBlocks g k))

def markedZero (D : Finset (Finset G)) (k : ℕ) :=
  univ.filter fun e : Perm G => markedCount (orientedSources D) (regularPairTargets G k) e=0

theorem disjoint_match_orientation {k : ℕ} {D : Finset (Finset G)} (uniform : ∀ A∈D,A.card=k)
    {A B : Finset G} (a : A∈D) (b : B∈D) (ne : A≠B) (d : Disjoint A B) {g : G} {e : Perm G}
    (hit : translateMatch A B (Equiv.mulRight g) e) :
    0<markedCount (orientedSources D) (regularPairTargets G k) e := by
  have intro_hit {C F : Finset G} (c : C∈D) (f : F∈D) (ds : Disjoint C F)
      (o : blockIndex C<blockIndex F) {u : G} (h : translateMatch C F (Equiv.mulRight u) e) :
      (C,F)∈markedWinners (orientedSources D) (regularPairTargets G k) e := by
    have am : (C,F)∈ambientPairs G k := mem_ambientPairs.mpr ⟨uniform C c,uniform F f,ds⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨c,f⟩,ds⟩,o⟩,
      mem_filter.mpr ⟨(ambient_preserved e k _).mp am,u,h⟩⟩
  apply card_pos.mpr
  rcases lt_or_gt_of_ne (show blockIndex A≠blockIndex B from fun h => ne (block_index_injective h)) with ab|ba
  · exact ⟨_,intro_hit a b d ab hit⟩
  · have back : translateMatch B A (Equiv.mulRight g⁻¹) e := by
      have out := congrArg (fun S => rightImage S g⁻¹) hit
      change rightImage (rightImage (A.map e.toEmbedding) g) g⁻¹=rightImage (B.map e.toEmbedding) g⁻¹ at out
      rw [right_image_mul,mul_inv_cancel] at out
      change rightImage (B.map e.toEmbedding) g⁻¹=A.map e.toEmbedding
      rw [←out]
      unfold rightImage
      rw [show (Equiv.mulRight (1:G)).toEmbedding=Function.Embedding.refl G from Function.Embedding.ext (fun x => mul_one x),map_refl]
    exact ⟨_,intro_hit b a d.symm ba back⟩

theorem odd_success_zero_counts {r k : ℕ} (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) :
    (successfulLabels D).card≤(markedZero D k).card ∧
      (markedZero D k).card≤(successfulLabels D).card+(oddExceptional D r k).card := by
  classical
  constructor
  · apply card_le_card
    intro e he
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra nz
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
    obtain ⟨src,dst⟩ := mem_filter.mp hz
    obtain ⟨both,o⟩ := mem_filter.mp src
    obtain ⟨family,_⟩ := mem_filter.mp both
    obtain ⟨a,b⟩ := mem_product.mp family
    obtain ⟨_,g,hg⟩ := mem_filter.mp dst
    have non : g≠1 := by
      rintro rfl
      have mp : z.1.map e.toEmbedding=z.2.map e.toEmbedding := by
        change rightImage (z.1.map e.toEmbedding) 1=z.2.map e.toEmbedding at hg
        unfold rightImage at hg
        rwa [show (Equiv.mulRight (1:G)).toEmbedding=Function.Embedding.refl G from Function.Embedding.ext (fun x => mul_one x),map_refl] at hg
      exact (Nat.ne_of_lt o) (congrArg blockIndex (map_inj.mp mp))
    exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ _,g,non,z.1,a,z.2,b,hg⟩)
  · have sub : markedZero D k⊆successfulLabels D∪oddExceptional D r k := by
      intro e he
      by_cases success : e∈successfulLabels D
      · exact mem_union_left _ success
      · have fail : e∈failingLabels D := by simpa [successfulLabels] using success
        obtain ⟨g,ng,A,a,B,b,hit⟩ := (mem_filter.mp fail).2
        apply mem_union_right
        apply mem_biUnion.mpr
        refine ⟨g,mem_erase.mpr ⟨ng,mem_univ _⟩,?_⟩
        by_cases same : A=B
        · subst B
          apply mem_union_right
          apply mem_biUnion.mpr
          refine ⟨A,a,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
          simp only [fixedBlocks,mem_filter]
          exact ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,uniform A a]⟩,hit⟩
        · have touched : ¬Disjoint A B := fun d => (Nat.pos_iff_ne_zero.mp (disjoint_match_orientation uniform a b same d hit))
              (mem_filter.mp he).2
          have pos : 0<(B∩A).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (fun d => touched d.symm))
          apply mem_union_left
          apply mem_biUnion.mpr
          exact ⟨(B∩A).card,mem_erase.mpr ⟨pos.ne',mem_range.mpr (thin B b A a (Ne.symm same))⟩,
            mem_biUnion.mpr ⟨(A,B),mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,rfl⟩,mem_filter.mpr ⟨mem_univ _,hit⟩⟩⟩
    exact (card_le_card sub).trans (card_union_le ..)

#print axioms oddExceptional
#print axioms markedZero
#print axioms disjoint_match_orientation
#print axioms odd_success_zero_counts
end
end Erdos722.OddRegularPoisson
