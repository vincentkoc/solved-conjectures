import Green51PhysicalFlatMultiplicity
import Green51MarkedCountError
import Green51PhysicalFlatCountWindow

/-! # Finite logarithmic count control for the Bernoulli self-sumset -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Finset Green53BasisHoles Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51ConditionalPlaneRanks Real
open scoped Classical Pointwise

noncomputable def vacancies {d : ℕ} (A : Finset (Cube d)) := ((univ.erase 0)∩(A+A)ᶜ).card

noncomputable def failure (n r : ℕ) (p t : ℝ) := prob p (univ : Finset (Cube (n+2))) (fun A =>
  t≤|logGap (graphMean (n+2-r) r (vacancies A)) (contained r A)|)

theorem failure_eq {n r : ℕ} (room : r< n+2) (p t : ℝ) :
    failure n r p t=tracking n p (fun D => largeError (n+2-r) r D.card t D) := by
  apply expect_congr_on
  intro A _
  let D := (sites n)∩(A+A)ᶜ
  have hD : ((univ.erase 0)∩(A+A)ᶜ : Finset (Cube (n+2)))=D := by ext x;simp [D,sites]
  have hZ : contained r A=tally r D := by simpa only [hD] using contained_eq room A
  have hK : vacancies A=D.card := by unfold vacancies;exact congrArg Finset.card hD
  have h : (t≤|logGap (graphMean (n+2-r) r (vacancies A)) (contained r A)|) ↔ largeError (n+2-r) r D.card t D := by
    rw [hZ,hK]
    rfl
  by_cases hit : largeError (n+2-r) r D.card t D
  · exact (if_pos (h.mpr hit)).trans (if_pos hit).symm
  · exact (if_neg (h.not.mpr hit)).trans (if_neg hit).symm

theorem physical_bound {n r : ℕ} (hr : 0< r) (room : r< n+2) (p : Set.Icc (0:ℝ) 1) {t : ℝ}
    (ht : log 2≤ t) (live : 1≤ hole_mean n p) (tiny : budget n p≤1/1024) :
    failure n r p t≤ errorCap r t+transferError n p := by
  let q := Green51GaussianPlaneWindow.mark n p
  let P := fun D : Finset (Cube (n+2)) => largeError (n+2-r) r D.card t D
  let m := hole_mean n p
  let e := (m*(1-(q:ℝ))+m^2)/(2:ℝ)^(n+2)
  have b := dimension_deviation (n+2) hr room.le q.2.1 q.2.2 ht
  change prob (vacancy n p) (sites n) P≤ errorCap r t+e at b
  have h := (abs_le.mp (physical_discrepancy p.2.1 p.2.2 live tiny P)).2
  rw [failure_eq room]
  change tracking n p P≤ errorCap r t+(e+32*sqrt (budget n p))
  linarith

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.failure_eq
#print axioms Green51FlatMultiplicityLaw.physical_bound
