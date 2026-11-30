import Green51SamplingThresholdSlices
import Green51PhysicalFlatCountWindow
import Green51ConditioningErrorBound
import Green51PhysicalFlatMultiplicity

/-! # Transferring the positive-query experiment to the actual sumset -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Filter Finset Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51GaussianPlaneWindow Green51ConditionalPlaneRanks Green51HiddenFlatSampling
open scoped Classical Pointwise

noncomputable def carriersIn {d : ℕ} (r : ℕ) (A : Finset (Cube d)) := (flatFamily d r).filter (fun S => S⊆A+A)
noncomputable def distance {d : ℕ} (r h : ℕ) (A : Finset (Cube d)) :=
  variation (fun z : Fin h → Cube d => density r (carriersIn r A) z)
noncomputable def closeMass (n r h : ℕ) (p δ : ℝ) := prob p (univ : Finset (Cube (n+2)))
  (fun A => 0< contained r A ∧ distance r h A≤δ)

theorem physical_carriers {d r : ℕ} (room : r< d) (A : Finset (Cube d)) :
    carriersIn r A=survivors r ((univ.erase 0)∩(A+A)ᶜ) := by
  ext S
  simp only [carriersIn,survivors,mem_filter]
  exact and_congr_right fun hs => (physical_survival room A S hs).symm

theorem physical_close {n r : ℕ} (room : r< n+2) (h : ℕ) (p δ : ℝ) :
    closeMass n r h p δ=tracking n p (quiet r h δ) := by
  unfold closeMass tracking
  apply congrArg (prob p (univ : Finset (Cube (n+2))))
  funext A
  apply propext
  change (0<contained r A ∧ distance r h A≤δ) ↔ 0<tally r ((sites n)∩(A+A)ᶜ) ∧ tv r h ((sites n)∩(A+A)ᶜ)≤δ
  rw [contained_eq room A]
  unfold distance tv
  rw [physical_carriers room A]
  rfl

theorem dimension_window (d b h s : ℕ) {r : ℕ} (hr : 0< r) (eqn : d=b+h+r)
    (space : s≤⌊slope r*b⌋₊) {δ q : ℝ} (dp : 0<δ) (dl : δ<1) (lo : 0≤q) (hi : q≤1) :
    let T := (univ : Finset (Cube d)).erase 0
    let m := (T.card:ℝ)*q
    let e := (m*(1-q)+m^2)/(2:ℝ)^d
    prob q T (fun D => D.card<lowerIndex b r s)-lowerLoss r s/(δ/2)^2-e≤prob q T (quiet r h δ) ∧
      prob q T (quiet r h δ)≤prob q T (fun D => D.card<upperIndex b r s)+upperLoss r s/(1-δ)+e := by
  subst d
  exact quiet_mixture b h s hr space dp dl lo hi

theorem finite_query_window (n b h s : ℕ) {r : ℕ} (hr : 0< r) (room : r< n+2) (eqn : n+2=b+h+r)
    (space : s≤⌊slope r*b⌋₊) (p : Set.Icc (0:ℝ) 1) {δ : ℝ} (dp : 0<δ) (dl : δ<1)
    (live : 1≤ hole_mean n p) (tiny : budget n p≤1/1024) :
    below (vacancy n p) n (lowerIndex b r s)-lowerLoss r s/(δ/2)^2-transferError n p≤ closeMass n r h p δ ∧
      closeMass n r h p δ≤ below (vacancy n p) n (upperIndex b r s)+upperLoss r s/(1-δ)+transferError n p := by
  let q := mark n p
  let m := hole_mean n p
  let e := (m*(1-(q:ℝ))+m^2)/(2:ℝ)^(n+2)
  have bounds := dimension_window (n+2) b h s hr eqn space dp dl q.2.1 q.2.2
  change below (vacancy n p) n (lowerIndex b r s)-lowerLoss r s/(δ/2)^2-e≤prob (vacancy n p) (sites n) (quiet r h δ) ∧
    prob (vacancy n p) (sites n) (quiet r h δ)≤below (vacancy n p) n (upperIndex b r s)+upperLoss r s/(1-δ)+e at bounds
  have err := abs_le.mp (physical_discrepancy p.2.1 p.2.2 live tiny (quiet r h δ))
  rw [physical_close room]
  change _- (e+32*Real.sqrt (budget n p))≤_ ∧ _≤_+(e+32*Real.sqrt (budget n p))
  constructor <;> linarith [bounds.1,bounds.2,err.1,err.2]

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.physical_carriers
#print axioms Green51HiddenQuotientExperiments.physical_close
#print axioms Green51HiddenQuotientExperiments.dimension_window
#print axioms Green51HiddenQuotientExperiments.finite_query_window
