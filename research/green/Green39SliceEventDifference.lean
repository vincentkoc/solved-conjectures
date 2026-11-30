import Green39UnrestrictedIntervalExpansion

/-! # Two probability events suffice for all long expansion lengths -/

open Finset Green39SliceExtensions Green39IndependentSliceProbability
open scoped Classical

namespace Green39SliceEventDifference

theorem compare {X : Type*} [Fintype X] (k : ℕ) (P Q R : Finset X → Prop)
    (h : ∀ A,P A → ¬Q A → R A) : chance P k ≤ chance R k+chance Q k := by
  have incl : good P k ⊆ good R k ∪ good Q k := by
    intro A ha
    obtain ⟨sz,win⟩ := mem_good.mp ha
    by_cases b : Q A
    · exact mem_union_right _ (mem_good.mpr ⟨sz,b⟩)
    · exact mem_union_left _ (mem_good.mpr ⟨sz,h A win b⟩)
  unfold chance
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card incl).trans (card_union_le ..)

#print axioms compare

end Green39SliceEventDifference
