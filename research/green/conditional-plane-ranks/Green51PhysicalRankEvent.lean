import Green51CalibratedOmissionSlices
import Green51LargestPlaneEvent
import Green51CardinalityAffineEnclosure

/-! # The conditioned event for the largest affine coset in the physical sumset -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset Green53BasisHoles Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow
open scoped Classical Pointwise

noncomputable def physicalPlane (n k : ℕ) (p : ℝ) : ℝ :=
  prob p (univ : Finset (Cube (n+2))) (fun A =>
    ((univ.erase 0)∩(A+A)ᶜ).card=k ∧ n+1≤ maxCosetDim Bit (Cube (n+2)) (↑(A+A))) /
    prob p (univ : Finset (Cube (n+2))) (fun A => ((univ.erase 0)∩(A+A)ᶜ).card=k)

theorem source_event (n k : ℕ) (p : ℝ) :
    physicalPlane n k p=conditional n k p enclosed := by
  unfold physicalPlane conditional tracking
  congr 1
  apply expect_congr_on
  intro A _
  have iff := (largest_dimension_event A).symm.trans (contains_plane_iff A)
  have eq : (((univ.erase 0)∩(A+A)ᶜ).card=k ∧ n+1≤ maxCosetDim Bit (Cube (n+2)) (↑(A+A))) ↔
      (((sites n)∩(A+A)ᶜ).card=k ∧ enclosed ((sites n)∩(A+A)ᶜ)) := and_congr_right fun _ => iff
  by_cases h : ((univ.erase 0)∩(A+A)ᶜ).card=k ∧ n+1≤ maxCosetDim Bit (Cube (n+2)) (↑(A+A))
  · simp only [if_pos h,if_pos (eq.mp h)]
  · simp only [if_neg h,if_neg (fun z => h (eq.mpr z))]

theorem conditional_complement {n k : ℕ} {p : ℝ} (P : Finset (Cube (n+2)) → Prop)
    (pos : 0< tracking n p (fun D => D.card=k)) :
    conditional n k p P = 1-conditional n k p (fun D => ¬P D) := by
  have split : tracking n p (fun D => D.card=k ∧ P D)+
      tracking n p (fun D => D.card=k ∧ ¬P D)=tracking n p (fun D => D.card=k) := by
    unfold tracking prob
    rw [← expect_add]
    apply expect_congr_on
    intro A _
    by_cases hc : ((sites n)∩(A+A)ᶜ).card=k <;> by_cases h : P ((sites n)∩(A+A)ᶜ) <;> simp [hc,h]
  unfold conditional
  field_simp
  linarith

theorem guaranteed {n k : ℕ} {p : ℝ} (few : k≤ n+2)
    (pos : 0< tracking n p (fun D => D.card=k)) : physicalPlane n k p=1 := by
  rw [source_event]
  unfold conditional
  apply (div_eq_one_iff_eq pos.ne').mpr
  unfold tracking
  apply expect_congr_on
  intro A _
  by_cases h : ((sites n)∩(A+A)ᶜ).card=k
  · have he := enclosed_of_card_le (by omega : 0< n+2) _ (h.le.trans few)
    simp only [h,he,and_self,if_true]
  · simp only [h,false_and,if_false]

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.source_event
#print axioms Green51ConditionalPlaneRanks.conditional_complement
#print axioms Green51ConditionalPlaneRanks.guaranteed
