import Green51CircuitUnionBudget

/-! # Binary support expansion for a pair of subfamilies -/

open Finset Green53ParityThreshold Green51CircuitMatching
open scoped Classical symmDiff
namespace Green51SixBlocks
variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

theorem bits_indicator (Q : ι → Finset β) (U : Finset ι) (z : β) :
    (if z ∈ bits Q U then (1 : F) else 0) = ∑ i ∈ U, if z ∈ Q i then 1 else 0 := by
  induction U using Finset.induction with
  | empty => simp [bits]
  | insert i U hi ih =>
    rw [show bits Q (insert i U) = Q i ∆ bits Q U from fold_insert hi, sum_insert hi, ← ih]
    by_cases a : z ∈ Q i <;> by_cases b : z ∈ bits Q U <;>
      simp [mem_symmDiff, a, b, ZModModule.add_self]

theorem bits_delta (Q : ι → Finset β) (U V : Finset ι) :
    bits Q (U ∆ V) = bits Q U ∆ bits Q V := by
  ext z
  let f (i : ι) : F := if z ∈ Q i then 1 else 0
  have h := Green51FourSpace.subset_sum_add f U V
  dsimp only [f] at h
  rw [← bits_indicator, ← bits_indicator, ← bits_indicator] at h
  by_cases a : z ∈ bits Q U <;> by_cases b : z ∈ bits Q V <;> by_cases c : z ∈ bits Q (U ∆ V) <;>
    simp_all [mem_symmDiff, ZModModule.add_self]

theorem triple_count (U V : Finset ι) : U.card + V.card + (U ∆ V).card = 2 * (U ∪ V).card := by
  have one := (Green51GirthFrame.card_symmDiff_parts U V).2
  have two := card_union_add_card_inter U V
  omega

theorem two_bit_support (M : Finset ι) (Q : ι → Finset β)
    (expand : ∀ T ⊆ M, T.card ≤ (bits Q T).card)
    {U V : Finset ι} (cover : U ∪ V = M) :
    M.card ≤ (bits Q U ∪ bits Q V).card := by
  have u := expand U (cover ▸ subset_union_left)
  have v := expand V (cover ▸ subset_union_right)
  have w := expand (U ∆ V) (cover ▸ symmDiff_subset_union)
  rw [bits_delta] at w
  have a := triple_count U V
  have b := triple_count (bits Q U) (bits Q V)
  rw [cover] at a
  omega
end Green51SixBlocks
#print axioms Green51SixBlocks.bits_indicator
#print axioms Green51SixBlocks.bits_delta
#print axioms Green51SixBlocks.triple_count
#print axioms Green51SixBlocks.two_bit_support
