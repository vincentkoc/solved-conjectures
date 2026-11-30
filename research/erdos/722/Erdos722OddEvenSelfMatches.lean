import Erdos722RegularSelfMatchRatio

/-! Odd block sizes exclude stabilizing involutions. Other nonidentity periods cost at most
one freely chosen coset per three block points. -/
namespace Erdos722.HigherRegularPacking
open Finset RegularPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

def selfNumerator (v k : ℕ) := if 2∣k then (v/2).choose (k/2) else v.choose (k/3)

theorem noninvolution_fixed_bound (g : G) {k : ℕ} (period : 3≤orderOf g)
    (room : 2*k≤Fintype.card G) : (fixedBlocks g k).card≤(Fintype.card G).choose (k/3) := by
  refine (fixed_blocks_card_le g k).trans ?_
  exact (Nat.choose_le_choose _ (Nat.div_le_self ..)).trans
    (choose_rank_mono (Nat.div_le_div_left period (by decide)) (by omega))

theorem self_block_envelope (g : G) (ne : g≠1) {k : ℕ} (room : 2*k≤Fintype.card G) :
    (fixedBlocks g k).card≤selfNumerator (Fintype.card G) k := by
  have pos := orderOf_pos g
  have h : orderOf g≠1 := fun eq => ne (orderOf_eq_one_iff.mp eq)
  by_cases even : 2∣k
  · rw [selfNumerator,if_pos even]
    have per : 2≤orderOf g := by omega
    exact (fixed_blocks_card_le g k).trans ((Nat.choose_le_choose _
      (Nat.div_le_div_left per (by decide))).trans
      (choose_rank_mono (Nat.div_le_div_left per (by decide)) (by omega)))
  · rw [selfNumerator,if_neg even]
    by_cases inv : orderOf g=2
    · rw [fixed_blocks_empty g (by rwa [inv])]
      simp
    · exact noninvolution_fixed_bound g (by omega) room

#print axioms noninvolution_fixed_bound
#print axioms self_block_envelope
end
end Erdos722.HigherRegularPacking
