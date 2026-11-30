import Green51CardinalMarkedSlices
import Green51OrderedMarkMixtures

/-! # Bernoulli comparison for events jointly marked by their own cardinality -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Finset Green53BasisHoles Green51ConditionalPlaneRanks Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green39WeightedSubsetAverage Green51FixedCodimensionFlats
open scoped Classical

theorem marked_mixture (d : ℕ) (P : ℕ → Finset (Cube d) → Prop) {q : ℝ} (lo : 0≤ q) (hi : q≤1) :
    let T := (univ : Finset (Cube d)).erase 0
    let m := (T.card:ℝ)*q
    |prob q T (fun D => P D.card D)-expect q T (fun D => trialProb d D.card (P D.card))|≤
      (m*(1-q)+m^2)/(2:ℝ)^d := by
  intro T m
  rw [project_event]
  let f := fun D : Finset (Cube d) => slice T D.card (fun D => P D.card D)
  let g := fun D : Finset (Cube d) => trialProb d D.card (P D.card)
  let e := fun D : Finset (Cube d) => (D.card:ℝ)^2/(2:ℝ)^d
  change |expect q T f-expect q T g|≤_
  have err : expect q T e=(m*(1-q)+m^2)/(2:ℝ)^d := by
    dsimp [e,m]
    simp_rw [div_eq_inv_mul]
    rw [expect_scale,expect_count_square]
  rw [←err,abs_le]
  have b (D : Finset (Cube d)) (h : D⊆T) : |f D-g D|≤ e D := by
    dsimp [f,g,e]
    rw [cardinal_slice]
    exact punctured_trials d _ _ (card_le_card h)
  have one : expect q T f ≤ expect q T (fun D => g D+e D) :=
    avg_mono lo (sub_nonneg.mpr hi) T (fun D h => by linarith [(abs_le.mp (b D h)).2])
  have two : expect q T g ≤ expect q T (fun D => f D+e D) :=
    avg_mono lo (sub_nonneg.mpr hi) T (fun D h => by linarith [(abs_le.mp (b D h)).1])
  rw [expect_add] at one two
  constructor <;> linarith

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.marked_mixture
