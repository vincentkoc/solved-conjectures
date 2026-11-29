import Erdos478EndpointPrimeCount

/-! Ordinary density one for the two-scale valuation estimate. -/
namespace Erdos478.EndpointSpacing
open Real Filter Topology Finset PrimeSpacing
open scoped Classical
noncomputable section

theorem grid_density {c : ℝ} (hc : 3<c) :
    Tendsto (fun X => primeFraction X (GridGood c)) atTop (𝓝 1) := by
  have grow : Tendsto (fun X : ℕ => log X) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have decay : Tendsto (fun X : ℕ => ((216/(log 2)^2)*(2:ℝ)^c)/(log X)^(c-3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith : 0<c-3)).comp grow)
  have neg : Tendsto (fun X : ℕ => ((exceptions c X).card:ℝ)/X.primeCounting) atTop (𝓝 0) := by
    apply density_zero_of_count (W:=cost c)
    · filter_upwards [eventually_ge_atTop 2] with X h
      exact exception_count h (by linarith)
    · apply decay.congr'
      filter_upwards [eventually_ge_atTop 2] with X hx
      have xx : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
      have ll := log_pos xx
      rw [cost, Real.div_rpow ll.le (by norm_num),Real.rpow_sub ll,
        show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
      field_simp [Real.rpow_pos_of_pos ll c |>.ne', (by linarith : (X:ℝ)≠0),
        Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) c |>.ne',ll.ne']
  apply (show Tendsto (fun X : ℕ => 1-((exceptions c X).card:ℝ)/X.primeCounting) atTop (𝓝 1)
    from by simpa using tendsto_const_nhds.sub neg).congr'
  filter_upwards [fraction_complement (GridGood c)] with X e
  have same : ((exceptions c X).card:ℝ)/X.primeCounting=primeFraction X (fun p => ¬GridGood c p) := by
    apply congrArg (fun s : Finset ℕ => (s.card:ℝ)/X.primeCounting)
    ext p
    simp only [exceptions,mem_filter]
  rw [same]
  linarith only [e]

#print axioms grid_density
end
end Erdos478.EndpointSpacing
