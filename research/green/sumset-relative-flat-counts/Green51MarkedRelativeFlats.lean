import Green51RelativeFlatSlices
import Green51CardinalMarkedMixtures

/-! # Comparing distinct-flat count errors on random cardinality slices -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green39WeightedSubsetAverage
open scoped Classical

theorem marked_comparison (n t : ℕ) {r : ℕ} (hr : 0< r) (space : t≤⌊slope r*n⌋₊)
    {q ε : ℝ} (lo : 0≤ q) (hi : q≤1) (ep : 0<ε) (P : ℕ → Finset (Cube (n+r)) → Prop)
    (early : ∀ k,k< lowerIndex n r t → ∀ D,P k D → inaccurate n r k ε D)
    (late : ∀ k,upperIndex n r t≤ k → ∀ D,P k D → avoidsFlat r D) :
    let T := (univ : Finset (Cube (n+r))).erase 0
    let m := (T.card:ℝ)*q
    prob q T (fun D => P D.card D) ≤
      prob q T (fun D => D.card< upperIndex n r t)-prob q T (fun D => D.card< lowerIndex n r t)+
      lowerLoss r t/ε^2+upperLoss r t+(m*(1-q)+m^2)/(2:ℝ)^(n+r) := by
  intro T m
  let f := fun D : Finset (Cube (n+r)) => trialProb (n+r) D.card (P D.card)
  let u := fun D : Finset (Cube (n+r)) => if D.card< upperIndex n r t then (1:ℝ) else 0
  let l := fun D : Finset (Cube (n+r)) => if D.card< lowerIndex n r t then (1:ℝ) else 0
  let e := lowerLoss r t/ε^2+upperLoss r t
  have h : expect q T (fun D => f D+l D) ≤ expect q T (fun D => u D+e) := by
    apply avg_mono lo (sub_nonneg.mpr hi)
    intro D _
    have b := trial_three_ranges n D.card t hr space ep (P D.card) (early _) (late _)
    change f D≤(u D-l D)+lowerLoss r t/ε^2+upperLoss r t at b
    dsimp only [e]
    linarith
  rw [expect_add,expect_add,expect_const] at h
  have lu : expect q T u=prob q T (fun D => D.card< upperIndex n r t) := by
    apply expect_congr_on
    intro D _
    by_cases h : D.card< upperIndex n r t <;> simp [u,h]
  have ll : expect q T l=prob q T (fun D => D.card< lowerIndex n r t) := by
    apply expect_congr_on
    intro D _
    by_cases h : D.card< lowerIndex n r t <;> simp [l,h]
  rw [lu,ll] at h
  have b := (abs_le.mp (marked_mixture (n+r) P lo hi)).2
  change prob q T (fun D => P D.card D)-expect q T f≤(m*(1-q)+m^2)/(2:ℝ)^(n+r) at b
  dsimp [e] at h
  linarith

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.marked_comparison
