import Green51ShiftedBinomialLimits
import Green51CriticalBernoulliMarks
import Green51BinomialPlaneCutoff

/-! # Gaussian limits of all fixed shifts of the hyperplane count cutoff -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open Filter Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow
open scoped Topology

theorem below_limit (p : ℕ → Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-dimension n)/Real.sqrt (dimension n)) atTop (𝓝 x))
    (t : ℕ) :
    Tendsto (fun n => below (vacancy n (p n)) n (n+2+t)) atTop (𝓝 (normalCDF (-x))) := by
  let s (n : ℕ) := Real.sqrt (hole_mean n (p n))
  let c (n : ℕ) := ((n+2+t:ℕ):ℝ)
  have g : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp (mean_grows center)
  obtain ⟨live,small,err,_⟩ := critical_marks p center
  have sq : ∀ᶠ n : ℕ in atTop,(s n)^2=((sites n).card:ℝ)*(mark n (p n):ℝ) := by
    filter_upwards [live] with n h
    exact Real.sq_sqrt (zero_le_one.trans h)
  have sh : Tendsto (fun n => ((s n)^2-c n)/s n) atTop (𝓝 x) := by
    simpa only [s,c,Nat.cast_add,Nat.cast_ofNat,dimension] using shifted_scale center t
  have weak := shifted_limit (fun n => (sites n).card) (fun n => mark n (p n)) s c g sq small err sh
  apply (cutoff_limit weak).congr'
  filter_upwards [g.eventually_gt_atTop 0] with n pos
  exact at_cut n (n+2+t) (mark n (p n)) pos

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.below_limit
