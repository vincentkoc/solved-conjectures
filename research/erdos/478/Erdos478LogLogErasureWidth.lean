import Erdos478SubcriticalErasureDensity

/-! An explicit diameter asymptotically larger than p / (log p)^c for each fixed c > 1. -/
namespace Erdos478.CriticalErasures
open Real Filter Topology
noncomputable section

def logLogDiameter (p : ℕ) := ⌊(p:ℝ)/(log p*log (log p))⌋₊

theorem log_log_subcritical : Subcritical logLogDiameter := by
  apply subcritical_of_limit
  have logs : Tendsto (fun p : ℕ => log p) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have twice : Tendsto (fun p : ℕ => log (log p)) atTop atTop := Real.tendsto_log_atTop.comp logs
  have inv := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop twice
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds inv
  · filter_upwards [logs.eventually_gt_atTop 0] with p pos
    positivity
  · filter_upwards [logs.eventually_gt_atTop 0,twice.eventually_gt_atTop 0,eventually_gt_atTop 0]
      with p lp ll pp
    have x : 0<(p:ℝ) := Nat.cast_pos.mpr pp
    have floor : (logLogDiameter p:ℝ) ≤ p/(log p*log (log p)) := Nat.floor_le (by positivity)
    change _ ≤ 1/log (log p)
    calc
      _ ≤ ((p:ℝ)/(log p*log (log p)))*log p/p := by gcongr
      _ = _ := by field_simp

#print axioms log_log_subcritical
end
end Erdos478.CriticalErasures
