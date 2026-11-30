import Green51PuncturedSliceComparison
import Green51EventSliceProjection

/-! # Comparing independent ordered samples to Bernoulli marks on the punctured cube -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Green53BasisHoles Green51ConditionalPlaneRanks Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green39WeightedSubsetAverage
open scoped Classical

theorem mixture_error (d r : ℕ) {q : ℝ} (lo : 0≤ q) (hi : q≤1) :
    let T := (univ : Finset (Cube d)).erase 0
    let m := (T.card:ℝ)*q
    |prob q T (avoidsFlat r)-expect q T (fun D => ordered d r D.card)|≤
      (m*(1-q)+m^2)/(2:ℝ)^d := by
  intro T m
  rw [project_event]
  let f := fun D : Finset (Cube d) => slice T D.card (avoidsFlat r)
  let g := fun D : Finset (Cube d) => ordered d r D.card
  let e := fun D : Finset (Cube d) => (D.card:ℝ)^2/(2:ℝ)^d
  change |expect q T f-expect q T g|≤_
  have err : expect q T e=(m*(1-q)+m^2)/(2:ℝ)^d := by
    dsimp [e,m]
    simp_rw [div_eq_inv_mul]
    rw [expect_scale,expect_count_square]
  rw [←err,abs_le]
  have b (D : Finset (Cube d)) (h : D⊆T) : |f D-g D|≤ e D := punctured_slice d r _ (card_le_card h)
  have one : expect q T f ≤ expect q T (fun D => g D+e D) :=
    avg_mono lo (sub_nonneg.mpr hi) T (fun D h => by linarith [(abs_le.mp (b D h)).2])
  have two : expect q T g ≤ expect q T (fun D => f D+e D) :=
    avg_mono lo (sub_nonneg.mpr hi) T (fun D h => by linarith [(abs_le.mp (b D h)).1])
  rw [expect_add] at one two
  constructor <;> linarith

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.mixture_error
