import Green51PhysicalFlatMultiplicity
import Green51CalibratedFlatReadout

/-! # Positive multiplicity is occurrence of the original affine dimension event -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Finset Filter Real Green53BasisHoles Green51FixedCodimensionFlats Green51OmissionHyperplaneWindow
open scoped Classical Pointwise

noncomputable def present (n r : ℕ) (p : ℝ) := prob p (univ : Finset (Cube (n+2))) (fun A => 0< contained r A)

theorem present_eq {n r : ℕ} (room : r< n+2) (p : ℝ) : present n r p=readout n r p := by
  apply expect_congr_on
  intro A _
  have h : 0< contained r A ↔ n+2-r≤ maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _) := by
    rw [contained_eq room,positive_iff]
    exact flat_event room A
  by_cases hit : 0< contained r A
  · simp only [if_pos hit,if_pos (h.mp hit)]
  · simp only [if_neg hit,if_neg (h.not.mp hit)]

theorem exact_conditional (n r : ℕ) (p v : ℝ) (vp : 0≤ v) :
    prob p (univ : Finset (Cube (n+2))) (fun A => 0< contained r A ∧ v< log (1+(contained r A:ℝ)))=
    prob p (univ : Finset (Cube (n+2))) (fun A => v< log (1+(contained r A:ℝ))) := by
  apply expect_congr_on
  intro A _
  have h : v< log (1+(contained r A:ℝ)) → 0< contained r A := by
    intro gt
    by_contra! hn
    have eq : contained r A=0 := by omega
    simp [eq] at gt
    linarith
  by_cases hi : v< log (1+(contained r A:ℝ))
  · simp [hi,h hi]
  · simp [hi]

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.present_eq
#print axioms Green51FlatMultiplicityLaw.exact_conditional
