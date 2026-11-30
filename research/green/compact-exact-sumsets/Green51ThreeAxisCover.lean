import Green51VacancyStripeCoordinates

/-! # A binary plane seed with quadratically many vacant sites -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise BigOperators
namespace Green51ExactMasks
variable {V K : Type*} [AddCommGroup V] [AddCommGroup K] [Fintype V] [Fintype K]
  [DecidableEq V] [DecidableEq K]

theorem partial_seed {f : Fin 3 → V →+ K} (coords : Coordinates f) (D : Finset V)
    (miss : ∀ i d,d ∈ D → f i d ≠ 0) :
    (pruned f D).card ≤ 3 * Fintype.card K ∧ Disjoint (pruned f D + pruned f D) D ∧
      (pruned f D + pruned f D)ᶜ.card ≤ 48 * D.card ^ 2 := by
  classical
  refine ⟨?_,pruned_avoids D miss,?_⟩
  · calc (pruned f D).card ≤ ∑ i : Fin 3,(axis f i \ cut f D i).card := card_biUnion_le
         _ ≤ ∑ _i : Fin 3,Fintype.card K := sum_le_sum fun i _ => (card_le_card sdiff_subset).trans (axis_bound coords i)
         _ = _ := by simp
  · let P := stripPair f D
    have cover : (pruned f D + pruned f D)ᶜ ⊆ (P 0 1 ∪ P 0 2) ∪ P 1 2 := by
      intro x h
      have pair {i j : Fin 3} (ne : i ≠ j) := missed_pair coords D (mem_compl.mp h) ne
      have mk {i j : Fin 3} (a : f i x ∈ offsets f D i) (b : f j x ∈ offsets f D j) : x ∈ P i j :=
        mem_filter.mpr ⟨mem_univ _,a,b⟩
      by_cases z : f 0 x ∈ offsets f D 0
      · rcases pair (by decide : (1 : Fin 3) ≠ 2) with o | t
        · exact mem_union_left _ (mem_union_left _ (mk z o))
        · exact mem_union_left _ (mem_union_right _ (mk z t))
      · exact mem_union_right _ (mk ((pair (by decide : (0 : Fin 3) ≠ 1)).resolve_left z)
            ((pair (by decide : (0 : Fin 3) ≠ 2)).resolve_left z))
    have c := (card_le_card cover).trans (card_union_le _ _)
    have u := card_union_le (P 0 1) (P 0 2)
    have a : (P 0 1).card ≤ (4 * D.card)^2 := double_bad coords D (by decide)
    have b : (P 0 2).card ≤ (4 * D.card)^2 := double_bad coords D (by decide)
    have d : (P 1 2).card ≤ (4 * D.card)^2 := double_bad coords D (by decide)
    nlinarith only [a,b,d,c,u]

end Green51ExactMasks

#print axioms Green51ExactMasks.partial_seed
