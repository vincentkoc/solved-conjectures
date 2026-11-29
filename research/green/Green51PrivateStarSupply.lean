import Green51NonstarMatchingScore
import Green51MatchingPrivateCharge
import Green51PartialMatchingBudget

/-! # Repairing private vertex stars by matching the remaining vertices -/

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency Green51PartialMatchings
open scoped Classical
namespace Green51MatchingDeficits
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

private def away (V : Finset Site) (b : Factor) : Finset Edge :=
  (matching b).filter fun e => Disjoint (endpoints e) V

private theorem free_sites : ∀ V : Finset Site, ∃ b : Factor, 5 ≤ V.card + 2 * (away V b).card := by
  decide +kernel

noncomputable def exceptions (Z : Finset β) (Q : ι → Edge → Finset β) (b : ι) : Finset β :=
  (exclusive Z Q b).filter fun z => ¬ HasCentre (marked Q b z)

private theorem avoid_private_stars (Z : Finset β) (Q : ι → Edge → Finset β) (b : ι) :
    ∃ M : Finset Edge, IsMatching M ∧
      5 + 2 * (bits (fun e => Q b e ∩ exclusive Z Q b) M).card ≤
        (exclusive Z Q b).card + (exceptions Z Q b).card + 2*M.card := by
  classical
  let P := exclusive Z Q b
  let T := exceptions Z Q b
  let label (z : β) : Site := if h : HasCentre (marked Q b z) then h.choose else 0
  let V := (P \ T).image label
  have inc : T ⊆ P := filter_subset _ _
  have budget := (card_image_le : V.card ≤ (P \ T).card)
  have parts := card_sdiff_add_card_eq_card inc
  obtain ⟨f,free⟩ := free_sites V
  let M := away V f
  refine ⟨M, matching_mono (factors f).2 (filter_subset _ _), ?_⟩
  have only : bits (fun e => Q b e ∩ P) M ⊆ T := by
    intro z hz
    obtain ⟨e,he,hz'⟩ := mem_biUnion.mp (bits_subset _ _ hz)
    obtain ⟨used,privateMem⟩ := mem_inter.mp hz'
    by_contra notBad
    have centred : HasCentre (marked Q b z) := by
      by_contra h
      exact notBad (mem_filter.mpr ⟨privateMem,h⟩)
    have inV : label z ∈ V := mem_image_of_mem _ (mem_sdiff.mpr ⟨privateMem,notBad⟩)
    have incident : label z ∈ endpoints e := by
      dsimp only [label]
      rw [dif_pos centred]
      exact centred.choose_spec e (mem_filter.mpr ⟨mem_univ _,used⟩)
    exact disjoint_left.mp (mem_filter.mp he).2 incident inV
  have count := card_le_card only
  change 5 + 2 * (bits (fun e => Q b e ∩ P) M).card ≤ P.card + T.card + 2 * (away V f).card
  change V.card ≤ (P \ T).card at budget
  omega

noncomputable def badPrivate (Z : Finset β) (Q : ι → Edge → Finset β) : Finset β :=
  univ.biUnion (exceptions Z Q)

theorem bad_card (Z : Finset β) (Q : ι → Edge → Finset β) :
    (badPrivate Z Q).card = ∑ b, (exceptions Z Q b).card := by
  apply card_biUnion
  intro b _ c _ ne
  apply disjoint_left.mpr
  intro z hb hc
  obtain ⟨j,hj⟩ := (mem_filter.mp (mem_filter.mp hc).1).2.1
  exact (mem_filter.mp (mem_filter.mp hb).1).2.2 c ne.symm j hj

theorem star_supply (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) : 5 * Fintype.card ι ≤ Z.card + (shared Z Q).card + (badPrivate Z Q).card := by
  choose M hm h using avoid_private_stars Z Q
  have total := sum_le_sum (s := univ) (fun b _ => h b)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at total
  have support := (grow (pack M) (pack_matching M hm)).trans (support_budget Z Q sub M)
  rw [card_pack] at support
  have pool := partition_budget Z Q
  rw [bad_card]
  omega

end Green51MatchingDeficits
#print axioms Green51MatchingDeficits.exceptions
#print axioms Green51MatchingDeficits.badPrivate
#print axioms Green51MatchingDeficits.bad_card
#print axioms Green51MatchingDeficits.star_supply
