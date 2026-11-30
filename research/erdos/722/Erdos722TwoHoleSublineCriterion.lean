import Erdos722BinarySubfieldFibers

/-! Closure at any two prescribed points recognizes the projective sublines. -/

namespace Erdos722.TwoPunctures
open OnePoint Matrix Finset HoleGeometry
variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2]
local instance : DecidableEq (OnePoint K) := inferInstanceAs (DecidableEq (Option K))

theorem two_hole_criterion {U : Finset (OnePoint K)} (size : 3≤U.card) {t s : OnePoint K}
    (ht : t∈U) (hs : s∈U) (diff : t≠s) :
    closedAt t U ∧ closedAt s U ↔ isSubfieldLine U := by
  constructor
  · rintro ⟨ct,cs⟩
    obtain ⟨a,ha,out⟩ := exists_mem_notMem_of_card_lt_card
      (show ({t,s} : Finset (OnePoint K)).card<U.card by simp [diff]; omega)
    simp only [mem_insert,mem_singleton,not_or] at out
    exact frame_support U ht hs ha diff (Ne.symm out.1) (Ne.symm out.2) ct cs
  · exact fun h ↦ ⟨subfieldLine_closed h ht,subfieldLine_closed h hs⟩

theorem two_force_all {U : Finset (OnePoint K)} (size : 3≤U.card) {t s : OnePoint K}
    (ht : t∈U) (hs : s∈U) (diff : t≠s) (ct : closedAt t U) (cs : closedAt s U) :
    ∀ u∈U, closedAt u U := fun _ hu ↦ subfieldLine_closed ((two_hole_criterion size ht hs diff).mp ⟨ct,cs⟩) hu

#print axioms two_hole_criterion
#print axioms two_force_all
end Erdos722.TwoPunctures
