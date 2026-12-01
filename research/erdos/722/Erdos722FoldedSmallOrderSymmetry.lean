import Erdos722EightPointAffineCover
import Erdos722FoldedCoverCardinalities

/-! The one exceptional automorphism order in the binary folded-cover family. -/

namespace Erdos722.FoldedSystems
open Finset OnePoint
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

omit [DecidableEq K] [CharP K 2] in
theorem small_cover (small : Fintype.card K≤4) (e : Equiv.Perm K) : mapsCover e := by
  classical
  intro t
  refine ⟨t,fun B ↦ ?_⟩
  by_cases h : B.card=4
  · have all := B.eq_univ_of_card (by have := card_le_univ B; omega)
    subst B
    simp
  · simp only [mem_row,card_map,h,false_and]

theorem cover_group_order {d : ℕ} (hd : 0<d) (size : Fintype.card K=2^d) :
    Nat.card {e : Equiv.Perm K // mapsCover e}=if d=3 then 1344 else 2^d*(2^d-1)*d := by
  by_cases special : d=3
  · subst d
    rw [if_pos rfl,Nat.card_congr (Equiv.subtypeEquivRight (order_eight_iff size)),affine_parameter_count size]
    decide +kernel
  rw [if_neg special]
  by_cases small : d≤2
  · have few : Fintype.card K≤4 := size.trans_le (Nat.pow_le_pow_right (by decide) small)
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (small_cover few)),Nat.card_eq_fintype_card,Fintype.card_perm,size]
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl <;> decide
  · have large : 11≤Fintype.card K := by
      rw [size]
      exact (by decide : 11≤2^4).trans (Nat.pow_le_pow_right (by decide) (by omega : 4≤d))
    exact (Nat.card_congr (Equiv.subtypeEquivRight (unlabelled_cover_iff large))).trans (semi_parameter_count size)

theorem order_eight_excess (size : Fintype.card K=8) :
    Nat.card {e : Equiv.Perm K // mapsCover e}=1344 ∧ Nat.card {e : Equiv.Perm K // semiaffine e}=168 := by
  exact ⟨cover_group_order (d:=3) (by decide) size,semi_parameter_count (d:=3) size⟩

#print axioms small_cover
#print axioms cover_group_order
#print axioms order_eight_excess
end Erdos722.FoldedSystems
