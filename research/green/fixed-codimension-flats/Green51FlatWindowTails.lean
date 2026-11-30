import Green51RoundedFlatThresholds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The two errors in the bounded count window tend to zero with its width -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Real Filter
open scoped Topology

noncomputable def lowerLoss (r t : ℕ) : ℝ :=
  (r:ℝ)*(2:ℝ)^(r*r)/(exp ((t:ℝ)*(-log (clear r))))^(1/(r:ℝ))
noncomputable def upperLoss (r t : ℕ) : ℝ :=
  (2:ℝ)^(r*(r+1))*exp ((t:ℝ)*log (clear r))

theorem tail_decay {r : ℕ} (hr : 0< r) :
    Tendsto (lowerLoss r) atTop (𝓝 0) ∧ Tendsto (upperLoss r) atTop (𝓝 0) := by
  have pos := neg_pos.mpr (log_clear_neg hr)
  have a : Tendsto (fun t : ℕ => (t:ℝ)*(-log (clear r))) atTop atTop := by
    simpa only [mul_comm] using (tendsto_const_nhds (x:= -log (clear r))).pos_mul_atTop pos (tendsto_natCast_atTop_atTop (R:=ℝ))
  have b : Tendsto (fun t : ℕ => (t:ℝ)*log (clear r)) atTop atBot := by
    rw [tendsto_atBot]
    intro y
    filter_upwards [a.eventually_ge_atTop (-y)] with t h
    change -y≤(t:ℝ)*(-log (clear r)) at h
    linarith
  constructor
  · exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (show (0:ℝ)<1/r by positivity)).comp (tendsto_exp_atTop.comp a))
  · change Tendsto (fun t : ℕ => (2:ℝ)^(r*(r+1))*exp ((t:ℝ)*log (clear r))) atTop (𝓝 0)
    simpa only [Function.comp_def,mul_zero] using (tendsto_exp_atBot.comp b).const_mul ((2:ℝ)^(r*(r+1)))

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.tail_decay
