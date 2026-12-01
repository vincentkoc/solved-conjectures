import Erdos424ClassDensityTransfer

/-! For every nonzero modulus the modulo-three condition characterizes the
positive lower-density fibres, given any global linear count. -/

namespace Erdos424PositiveResidueClasses

open Erdos424 Erdos424AdmissibleLifts Erdos424TailInjectionCounts Erdos424ClassDensityTransfer

theorem counts {M y : ℕ} (hM : M ≠ 0) (hy : admissible M y) (pos : linearCount generatedSet) :
    linearCount (fibre M y) := by
  obtain ⟨K,B,hK,hb⟩ := class_count (Nat.pos_of_ne_zero hM) hy
  exact rescale hK (by omega) hb pos

theorem profile {M y : ℕ} (hM : M ≠ 0) (pos : linearCount generatedSet) :
    0 < (fibre M y).lowerDensity ↔ admissible M y := by
  constructor
  · contrapose!
    intro bad
    rw [inadmissible bad]
    simp [Set.lowerDensity,Set.partialDensity]
  · intro hy
    exact lower_of_linear (counts hM hy pos)

end Erdos424PositiveResidueClasses

#print axioms Erdos424PositiveResidueClasses.counts
#print axioms Erdos424PositiveResidueClasses.profile
