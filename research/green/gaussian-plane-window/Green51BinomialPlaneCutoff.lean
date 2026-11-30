import Green51OmissionHyperplaneWindow
import Green51CenteredBinomialTransform
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The finite plane count as a cutoff of the normalized binomial law -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open Finset MeasureTheory ProbabilityTheory Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow
open scoped ProbabilityTheory Topology

theorem at_cut (n k : ℕ) (q : Set.Icc (0:ℝ) 1) {s : ℝ} (pos : 0< s) :
    (normalized (sites n).card q k s : Measure ℝ).real (Set.Iio 0)=below (q:ℝ) n k := by
  let m := (sites n).card
  let f : ℝ → ℝ := (Set.Iio (0:ℝ)).indicator 1
  have measurable : Measurable f := measurable_const.indicator measurableSet_Iio
  rw [← integral_indicator_one measurableSet_Iio,binomial_cdf,Nat.range_succ_eq_Iic]
  change (∫ x : ℝ, f x ∂((Bin(ℝ,m,q)).map (fun y => (y-k)/s)))=_
  rw [integral_map (by fun_prop) measurable.aestronglyMeasurable,integral_map_cast_binomial]
  apply sum_congr rfl
  intro j _
  have test : ((j:ℝ)-k)/s<0 ↔ j< k := by rw [div_lt_iff₀ pos,zero_mul,sub_lt_zero,Nat.cast_lt]
  change (_ : ℝ)*f (((j:ℝ)-k)/s)=_
  by_cases h : j< k
  · have mem : ((j:ℝ)-k)/s ∈ Set.Iio (0:ℝ) := test.mpr h
    simp only [f,Set.indicator_of_mem mem,Pi.one_apply,mul_one,if_pos h,m,mul_assoc]
  · have mem : ((j:ℝ)-k)/s ∉ Set.Iio (0:ℝ) := fun hh => h (test.mp hh)
    simp only [f,Set.indicator_of_notMem mem,mul_zero,if_neg h]

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.at_cut
