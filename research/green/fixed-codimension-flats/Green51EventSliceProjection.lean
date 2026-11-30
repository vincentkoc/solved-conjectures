import Green51CalibratedOmissionSlices
import Green51IndependentMarkVariance

/-! # Projecting a Bernoulli event onto its cardinality levels -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51ConditionalPlaneRanks
open scoped Classical
variable {X : Type*} [DecidableEq X]

theorem average_by_card (q : ℝ) (T : Finset X) (v : Finset X → ℝ) :
    expect q T v = ∑ k∈range (T.card+1), expect q T (fun D => if D.card=k then v D else 0) := by
  rw [←expect_sum]
  apply expect_congr_on
  intro D sub
  have hk : D.card< T.card+1 := by have := card_le_card sub;omega
  simp [hk]

theorem project_event (q : ℝ) (T : Finset X) (P : Finset X → Prop) :
    prob q T P=expect q T (fun D => slice T D.card P) := by
  unfold prob
  rw [average_by_card q T (fun D => if P D then (1:ℝ) else 0),
      average_by_card q T (fun D => slice T D.card P)]
  apply sum_congr rfl
  intro k hk
  have cap : k≤ T.card := by have := mem_range.mp hk;omega
  have first : expect q T (fun D => if D.card=k then (if P D then (1:ℝ) else 0) else 0)=
      prob q T (fun D => D.card=k ∧ P D) := by
    apply expect_congr_on
    intro D _
    by_cases c : D.card=k <;> simp [c]
  rw [first,level_factor _ _ _ _ cap,←level_mass,prob,←expect_scale]
  apply expect_congr_on
  intro D _
  by_cases c : D.card=k <;> simp [c]

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.average_by_card
#print axioms Green51FixedCodimensionFlats.project_event
