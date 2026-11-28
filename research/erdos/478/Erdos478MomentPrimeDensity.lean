import Erdos478MomentPrimeCount
import Erdos478JointSpacingDensity

/-! # Density one for the simultaneous dyadic valuation bound -/
namespace Erdos478.PrimeSpacing
open Filter Topology Real Finset
open scoped Classical
noncomputable section

private theorem normalized_cost {X c : ℝ} (x : 1<X) :
    ((384/log 2)*X*(log X)^2/(log X/2)^c)/X=((384/log 2)*(2:ℝ)^c)/(log X)^(c-2) := by
  have ll := Real.log_pos x
  rw [Real.div_rpow ll.le (by norm_num),Real.rpow_sub ll,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
  field_simp [Real.rpow_pos_of_pos ll c |>.ne', (by linarith : X≠0),
    Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) c |>.ne',ll.ne']

theorem moment_exceptional_zero {c : ℝ} (hc : 2<c) :
    Tendsto (fun X : ℕ => ((momentExceptions c X).card:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  have grow : Tendsto (fun X : ℕ => log X) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have cost : Tendsto (fun X : ℕ => ((384/log 2)*(2:ℝ)^c)/(log X)^(c-2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith : 0<c-2)).comp grow)
  apply density_zero_of_count (W:=momentCost c)
  · filter_upwards [eventually_ge_atTop 2] with X hx
    exact exception_count (by linarith) hx
  · apply cost.congr'
    filter_upwards [eventually_ge_atTop 2] with X hx
    exact (normalized_cost (c:=c) (by exact_mod_cast hx : (1:ℝ)<X)).symm

theorem moment_good_density {c : ℝ} (hc : 2<c) :
    Tendsto (fun X => primeFraction X (MomentGood c)) atTop (𝓝 1) := by
  apply (show Tendsto (fun X : ℕ => 1-((momentExceptions c X).card:ℝ)/X.primeCounting) atTop (𝓝 1)
      from by simpa using tendsto_const_nhds.sub (moment_exceptional_zero hc)).congr'
  filter_upwards [fraction_complement (MomentGood c)] with X eq
  have same : ((momentExceptions c X).card:ℝ)/X.primeCounting=primeFraction X (fun p => ¬MomentGood c p) := by
    apply congrArg (fun s : Finset ℕ => (s.card:ℝ)/X.primeCounting)
    ext p
    simp only [momentExceptions,mem_filter]
  rw [same]
  linarith only [eq]

#print axioms moment_exceptional_zero
#print axioms moment_good_density
end
end Erdos478.PrimeSpacing
