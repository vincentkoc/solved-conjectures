import Green53TwoValueMarginalCounts
import Green53MarginalTestSizes

/-! # Sharp deletion budget when one colour type has two labels -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green53ColourProducts

variable {ι I V : Type*} [Fintype ι] [Fintype V]

noncomputable def deletion_budget (Y : Finset (ι → V)) := (Nat.card (ι → V)-Y.card)*Nat.card V

theorem sharp_type_deletions [Nonempty ι] (tag : V → I)
    (pairs : ∀ j,∃ a b, a≠b ∧ tag a=j ∧ tag b=j)
    (rare : ∃ j a b, a≠b ∧ ∀ v,tag v=j ↔ v=a ∨ v=b) :
    (∀ Y : Finset (ι → V), deletion_budget Y < 2*Nat.card (ι → V) →
      hits_types tag (Y : Set (ι → V))) ∧
    ∃ Y : Finset (ι → V), deletion_budget Y=2*Nat.card (ι → V) ∧
      ¬ hits_types tag (Y : Set (ι → V)) := by
  classical
  constructor
  · intro Y few i j
    by_contra! no
    obtain ⟨a,b,ne,ha,hb⟩ := pairs j
    have incl : pair_filter i a b ⊆ univ \ Y := by
      intro x hx
      refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
      rcases (mem_filter.mp hx).2 with e|e
      · exact no x h ((congrArg tag e).trans ha)
      · exact no x h ((congrArg tag e).trans hb)
    have le := card_le_card incl
    rw [card_sdiff_of_subset (subset_univ _),card_univ,← Nat.card_eq_fintype_card] at le
    exact (not_lt_of_ge (two_value_count i a b ne).ge) (lt_of_le_of_lt
      (Nat.mul_le_mul_right (Nat.card V) le) few)
  · obtain ⟨j,a,b,ne,types⟩ := rare
    let i : ι := Classical.arbitrary _
    let Y := univ \ pair_filter i a b
    refine ⟨Y,?_,?_⟩
    · have sub := card_le_card (subset_univ (pair_filter i a b))
      rw [card_univ] at sub
      unfold deletion_budget
      rw [show Y=univ \ pair_filter i a b from rfl,card_sdiff_of_subset (subset_univ _),card_univ,
        Nat.card_eq_fintype_card (α:=ι → V),Nat.sub_sub_self sub]
      simpa only [Nat.card_eq_fintype_card] using two_value_count i a b ne
    · intro hit
      obtain ⟨v,hv,h⟩ := hit i j
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,(types (v i)).mp h⟩)

end Green53ColourProducts

#print axioms Green53ColourProducts.deletion_budget
#print axioms Green53ColourProducts.sharp_type_deletions
