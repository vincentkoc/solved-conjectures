import Green51PrivateStarSupply
import Green51SmallPrivateSupply

/-! # Joint budget for shared coordinates and the loss on private nonstars -/

open Finset Green51SixBlocks Green51PartialMatchings
open scoped BigOperators Classical
namespace Green51MatchingDeficits
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

private theorem nonstar_bias (H : Finset Edge) (outside : ¬ HasCentre H) : -3/5 ≤ bias H := by
  have bound : (-63:ℚ) ≤ ((∑ x, paritySign H x : ℤ) : ℚ) := by exact_mod_cast nonstar_score H outside
  have n : Fintype.card Choice = 105 := by decide
  rw [bias, Fintype.expect_eq_sum_div_card, n, ←Int.cast_sum]
  linarith

private theorem private_occupancy (Z : Finset β) (Q : ι → Edge → Finset β) {z : β}
    (bad : z ∈ badPrivate Z Q) : z ∈ Z ∧ z ∉ shared Z Q ∧ occupancy Q z ≤ 4/5 := by
  obtain ⟨b,_,hz⟩ := mem_biUnion.mp bad
  obtain ⟨privateMem,outside⟩ := mem_filter.mp hz
  obtain ⟨inZ,_,own⟩ := mem_filter.mp privateMem
  refine ⟨inZ,?_,?_⟩
  · intro hs
    obtain ⟨i,j,ij,⟨e,he⟩,⟨f,hf⟩⟩ := (mem_filter.mp hs).2
    by_cases h : i=b
    · exact own j (h ▸ ij.symm) f hf
    · exact own i h e he
  · have other (c : ι) (ne : c ≠ b) : marked Q c z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun e he => own c ne e (mem_filter.mp he).2
    have eq := occupancy_identity Q z
    rw [prod_eq_single b (fun c _ ne => by rw [other c ne,bias_empty]) (by simp)] at eq
    linarith [nonstar_bias (marked Q b z) outside]

theorem weighted_budget (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) : 15 * (shared Z Q).card + 7 * (badPrivate Z Q).card ≤
      105 * (Z.card - 3 * Fintype.card ι) := by
  have per (z : β) : occupancy Q z ≤ 6/7 - 6/49 * (if z ∈ shared Z Q then 1 else 0) -
      2/35 * (if z ∈ badPrivate Z Q then 1 else 0) := by
    by_cases h : z ∈ badPrivate Z Q
    · obtain ⟨_,notShared,bound⟩ := private_occupancy Z Q h
      rw [if_pos h,if_neg notShared]
      linarith
    · simpa only [if_neg h,mul_zero,sub_zero] using occupancy_cap Z Q z
  have total := sum_le_sum (fun z (_ : z ∈ Z) => per z)
  have inZ : badPrivate Z Q ⊆ Z := fun _ h => (private_occupancy Z Q h).1
  have sharedIn : shared Z Q ⊆ Z := filter_subset _ _
  simp only [sum_sub_distrib, ←mul_sum, sum_boole, filter_mem_eq_inter,
    inter_eq_right.mpr inZ, inter_eq_right.mpr sharedIn, sum_const, nsmul_eq_mul] at total
  have supply := expected_input Z Q sub grow
  have combined : 15 * (shared Z Q).card + 7 * (badPrivate Z Q).card + 315 * Fintype.card ι ≤ 105 * Z.card := by
    exact_mod_cast (show 15 * ((shared Z Q).card:ℚ) + 7 * (badPrivate Z Q).card +
      315 * Fintype.card ι ≤ 105 * Z.card by linarith)
  omega

theorem matching_excess (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) : 15 * Fintype.card ι ≤ 64 * (Z.card - 3 * Fintype.card ι) := by
  have a := private_supply Z Q sub grow
  have b := star_supply Z Q sub grow
  have c := weighted_budget Z Q sub grow
  have e := (excess_controls_shared Z Q sub grow).1
  omega

end Green51MatchingDeficits
#print axioms Green51MatchingDeficits.weighted_budget
#print axioms Green51MatchingDeficits.matching_excess
