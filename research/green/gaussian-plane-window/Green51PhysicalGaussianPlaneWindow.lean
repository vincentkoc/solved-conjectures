import Green51GaussianPlaneCDF

/-! # Transfer from independent counts to the physical sumset -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open Filter Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow
open scoped Topology

theorem physical_limit (p : ℕ → Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-dimension n)/Real.sqrt (dimension n)) atTop (𝓝 x)) :
    Tendsto (fun n => source_probability n (p n)) atTop (𝓝 (normalCDF (-x))) := by
  obtain ⟨live,_,_,decay⟩ := critical_marks p center
  have err : Tendsto (fun n => 32*Real.sqrt (budget n (p n))) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp decay).const_mul (32:ℝ)
  have tails : Tendsto (fun t : ℕ => 4/(2:ℝ)^t) atTop (𝓝 0) := by
    simpa only [Nat.floor_natCast] using floor_error_decay (fun n : ℕ => (n:ℝ)) tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε ep
  obtain ⟨t,ht⟩ := (tails.eventually (gt_mem_nhds (show 0<ε/4 by linarith))).exists
  have lower := (below_limit p center 0).eventually (lt_mem_nhds (show normalCDF (-x)-ε/4< normalCDF (-x) by linarith))
  have upper := (below_limit p center t).eventually (gt_mem_nhds (show normalCDF (-x)< normalCDF (-x)+ε/4 by linarith))
  filter_upwards [live,decay.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1024)),lower,upper,
    err.eventually (gt_mem_nhds (show 0<ε/4 by linarith))] with n h b lo hi e
  have bounds := finite_window (p n).2.1 (p n).2.2 h b.le t
  change 4/(2:ℝ)^t<ε/4 at ht
  change normalCDF (-x)-ε/4< below (vacancy n (p n)) n (n+2) at lo
  change below (vacancy n (p n)) n (n+2+t)< normalCDF (-x)+ε/4 at hi
  change 32*Real.sqrt (budget n (p n))<ε/4 at e
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [bounds.1,bounds.2]

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.physical_limit
