import Green51SumsetFlatReadout
import Green51PlaneSamplingOrder
import Green51GaussianMidpoint
import Mathlib.Probability.CDF

/-! # Monotonicity in the vacancy mean and Gaussian tail probabilities -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Green53BasisHoles Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51GaussianPlaneWindow ProbabilityTheory Filter MeasureTheory
open scoped Classical Pointwise Topology

theorem readout_mono (n r : ℕ) {p q : ℝ} (low : 0≤ p) (ord : p≤ q) (high : q≤1) :
    readout n r p≤ readout n r q := by
  apply sampling_mono low ord high
  intro A B sub
  have order : maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _)≤
      maxCosetDim (ZMod 2) (Cube (n+2)) ((B+B:Finset _) : Set _) :=
    maxCosetDim_mono _ _ (Finset.coe_subset.mpr (add_subset_add sub sub))
  by_cases a : n+2-r≤ maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _)
  · simp only [if_pos a,if_pos (a.trans order),le_refl]
  · simp only [if_neg a]
    split <;> norm_num

theorem readout_by_mean (n r : ℕ) {p q : ℝ} (pv : p∈Set.Icc (0:ℝ) 1) (qv : q∈Set.Icc (0:ℝ) 1)
    (ord : hole_mean n q≤ hole_mean n p) : readout n r p≤ readout n r q := by
  apply readout_mono n r pv.1 _ qv.2
  by_contra! neg
  exact (mean_strict n qv pv neg).not_ge ord

theorem normal_tails : Tendsto normalCDF atBot (𝓝 0) ∧ Tendsto normalCDF atTop (𝓝 1) := by
  let μ := gaussianReal (0:ℝ) 1
  letI : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have eq : normalCDF=(fun y => cdf μ y) := by
    funext y
    rw [cdf_eq_real]
    exact measureReal_congr Iio_ae_eq_Iic
  rw [eq]
  exact ⟨tendsto_cdf_atBot μ,tendsto_cdf_atTop μ⟩

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.readout_mono
#print axioms Green51FixedCodimensionFlats.readout_by_mean
#print axioms Green51FixedCodimensionFlats.normal_tails
