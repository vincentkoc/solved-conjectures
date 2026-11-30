import Green51FlatPrecisionRegions
import Green51SumsetMultiplicityBound

/-! # Relative deviations of the actual distinct flat count in a Bernoulli sumset -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51ConditionalPlaneRanks Real
open scoped Classical Pointwise

noncomputable def jointFailure (n r : ℕ) (p ε : ℝ) :=
  prob p (univ : Finset (Cube (n+2))) (fun A => 0< contained r A ∧
    ε≤|(contained r A:ℝ)/fullMean (n+2-r) r (vacancies A)-1|)

theorem physical_bad_eq {n r : ℕ} (room : r< n+2) (p ε : ℝ) :
    jointFailure n r p ε=tracking n p (fun D => bad (n+2-r) r D.card ε D) := by
  apply expect_congr_on
  intro A _
  let D := (sites n)∩(A+A)ᶜ
  have hD : ((univ.erase 0)∩(A+A)ᶜ : Finset (Cube (n+2)))=D := by ext x;simp [D,sites]
  have hZ : contained r A=tally r D := by simpa only [hD] using contained_eq room A
  have hK : vacancies A=D.card := congrArg Finset.card hD
  have h : (0< contained r A ∧ ε≤|(contained r A:ℝ)/fullMean (n+2-r) r (vacancies A)-1|) ↔
      bad (n+2-r) r D.card ε D := by rw [hZ,hK];rfl
  by_cases hit : bad (n+2-r) r D.card ε D
  · exact (if_pos (h.mpr hit)).trans (if_pos hit).symm
  · exact (if_neg (h.not.mpr hit)).trans (if_neg hit).symm

theorem finite_relative (n t : ℕ) {r : ℕ} (hr : 0< r) (room : r< n+2)
    (space : t≤⌊slope r*((n+2-r:ℕ):ℝ)⌋₊) (p : Set.Icc (0:ℝ) 1) {ε : ℝ}
    (ep : 0<ε) (live : 1≤ hole_mean n p) (tiny : budget n p≤1/1024) :
    jointFailure n r p ε≤
      below (vacancy n p) n (upperIndex (n+2-r) r t)-below (vacancy n p) n (lowerIndex (n+2-r) r t)+
      lowerLoss r t/ε^2+upperLoss r t+transferError n p := by
  rw [physical_bad_eq room]
  exact physical_comparison n t hr room space p ep live tiny (fun k D => bad (n+2-r) r k ε D) (fun _ _ _ h => h.2)
    (fun _ _ D h => (Green51FlatMultiplicityLaw.positive_iff (r:=r) D).mp h.1)

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.physical_bad_eq
#print axioms Green51AffineCountConcentration.finite_relative
