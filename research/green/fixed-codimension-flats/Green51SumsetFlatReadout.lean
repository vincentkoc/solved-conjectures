import Green51OmissionFlatDimension
import Green51ConditioningErrorBound

/-! # The event for the largest affine dimension in the actual binary sumset -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Green53BasisHoles Green51ConditionalPlaneRanks Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow
open scoped Classical Pointwise

noncomputable def readout (n r : ℕ) (p : ℝ) := prob p (univ : Finset (Cube (n+2)))
  (fun A => n+2-r≤ maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _))

theorem readout_eq {n r : ℕ} (room : r< n+2) (p : ℝ) :
    readout n r p=tracking n p (avoidsFlat r) := by
  apply expect_congr_on
  intro A _
  have h := flat_event room A
  by_cases f : avoidsFlat r (sites n∩(A+A)ᶜ)
  · simp only [if_pos f,if_pos (h.mp f)]
  · simp only [if_neg f,if_neg (fun v => f (h.mpr v))]

theorem readout_error {n r : ℕ} (room : r< n+2) {p : ℝ} (lo : 0≤ p) (hi : p≤1)
    (live : 1≤ hole_mean n p) (small : budget n p≤1/1024) :
    |readout n r p-prob (vacancy n p) (sites n) (avoidsFlat r)|≤32*Real.sqrt (budget n p) := by
  rw [readout_eq room]
  exact physical_discrepancy lo hi live small (avoidsFlat r)

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.readout_eq
#print axioms Green51FixedCodimensionFlats.readout_error
