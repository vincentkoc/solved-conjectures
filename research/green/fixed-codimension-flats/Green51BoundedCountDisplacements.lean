import Green51GrowingCountScales
import Green51ShiftedBinomialLimits
import Green51BinomialPlaneCutoff
import Green51CriticalBernoulliMarks

/-! # All bounded integer displacements have the same limiting count probability -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Filter Real Green51GaussianPlaneWindow Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow
open scoped Topology

theorem bounded_displacement {c V : ℕ → ℝ} (g : Tendsto V atTop atTop) {C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop,|c n-V n|≤ C) :
    Tendsto (fun n => (c n-V n)/sqrt (V n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have decay : Tendsto (fun n => C/sqrt (V n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp g)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ decay
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right hn (sqrt_nonneg _)

theorem sparse_cut_limit (p : ℕ → Set.Icc (0:ℝ) 1) (c : ℕ → ℕ) (V : ℕ → ℝ)
    (pos : ∀ n,0< V n) (g : Tendsto V atTop atTop) {x C : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-V n)/sqrt (V n)) atTop (𝓝 x))
    (bounded : ∀ᶠ n : ℕ in atTop,|(c n:ℝ)-V n|≤ C)
    (small : ∀ᶠ n : ℕ in atTop,(mark n (p n):ℝ)≤1/2)
    (err : Tendsto (fun n : ℕ => ((sites n).card:ℝ)*(mark n (p n):ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun n => below (vacancy n (p n)) n (c n)) atTop (𝓝 (normalCDF (-x))) := by
  let s (n : ℕ) := sqrt (hole_mean n (p n))
  have grows := (center_grows pos g center).2
  have big : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp grows
  have sq : ∀ᶠ n : ℕ in atTop,(s n)^2=((sites n).card:ℝ)*(mark n (p n):ℝ) := by
    filter_upwards [grows.eventually_ge_atTop 0] with n nn
    exact sq_sqrt nn
  have sh := count_shift pos g center (bounded_displacement g bounded)
  have weak := shifted_limit (fun n => (sites n).card) (fun n => mark n (p n)) s (fun n => (c n:ℝ)) big sq small err sh
  apply (cutoff_limit weak).congr'
  filter_upwards [big.eventually_gt_atTop 0] with n nn
  exact at_cut n (c n) (mark n (p n)) nn

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.bounded_displacement
#print axioms Green51FixedCodimensionFlats.sparse_cut_limit
