import Green51FlatThresholdSlope
import Green51RankCutoffCalibration
import Green51BoundedCountDisplacements

/-! # The count cutoff associated with a positive logarithmic height -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Filter Real Green51FixedCodimensionFlats Green51GaussianPlaneWindow
open scoped Topology

noncomputable def gain (r : ℕ) := -log (clear r)
noncomputable def rawCut (r n : ℕ) (v : ℝ) := slope r*((n+2-r:ℕ):ℝ)-v/gain r
noncomputable def cut (r n : ℕ) (v : ℝ) := ⌈rawCut r n v⌉₊

theorem gain_pos {r : ℕ} (hr : 0< r) : 0< gain r := neg_pos.mpr (log_clear_neg hr)

theorem reference_cut {r n : ℕ} (hr : 0< r) {v : ℝ} (pos : 0< v) (k : ℕ) :
    v< log (max 1 (graphMean (n+2-r) r k)) ↔ k< cut r n v := by
  rw [cut,Nat.lt_ceil]
  have hp := gain_pos hr
  have s := expected_pos (n+2-r) k hr
  rw [show log (max 1 (graphMean (n+2-r) r k))=max 0 (log (graphMean (n+2-r) r k)) by
    rcases le_total 1 (graphMean (n+2-r) r k) with h|h
    · rw [max_eq_right h,max_eq_right (log_nonneg h)]
    · rw [max_eq_left h,log_one,max_eq_left (log_nonpos s.le h)]]
  rw [lt_max_iff,or_iff_right (not_lt.mpr pos.le),mean_exponential _ _ hr,log_exp,rawCut,lt_sub_comm,div_lt_iff₀ hp]
  unfold gain
  constructor <;> intro h <;> linarith

theorem raw_displacement {r : ℕ} (hr : 0< r) (u : ℕ → ℝ) {y : ℝ}
    (scale : Tendsto (fun n => u n/sqrt (flatTarget r n)) atTop (𝓝 y)) :
    Tendsto (fun n => (rawCut r n (u n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 (-y/gain r)) := by
  have tiny : Tendsto (fun n => (-(slope r*r))/sqrt (flatTarget r n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (target_grows hr))
  have both := tiny.sub (scale.div_const (gain r))
  rw [zero_sub,←neg_div] at both
  apply both.congr'
  filter_upwards [eventually_ge_atTop r] with n room
  change (-(slope r*r))/sqrt _-u n/sqrt _/gain r=_
  rw [rawCut,flatTarget,Nat.cast_sub (by omega : r≤ n+2),Nat.cast_add,Nat.cast_ofNat]
  unfold dimension
  ring

theorem ceil_displacement {V a : ℕ → ℝ} (pos : ∀ n,0< V n) (grow : Tendsto V atTop atTop)
    {z : ℝ} (lim : Tendsto (fun n => (a n-V n)/sqrt (V n)) atTop (𝓝 z)) :
    Tendsto (fun n => ((⌈a n⌉₊:ℝ)-V n)/sqrt (V n)) atTop (𝓝 z) := by
  have big := (center_grows pos grow lim).2
  have tiny : Tendsto (fun n => ((⌈a n⌉₊:ℝ)-a n)/sqrt (V n)) atTop (𝓝 0) := by
    have one : Tendsto (fun n => (1:ℝ)/sqrt (V n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp grow)
    apply squeeze_zero' _ _ one
    · exact Eventually.of_forall fun n => div_nonneg (sub_nonneg.mpr (Nat.le_ceil _)) (sqrt_nonneg _)
    · filter_upwards [big.eventually_ge_atTop 0] with n hn
      exact div_le_div_of_nonneg_right (by linarith [Nat.ceil_lt_add_one hn]) (sqrt_nonneg _)
  simpa only [sub_div,sub_add_sub_cancel,zero_add] using tiny.add lim

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.gain_pos
#print axioms Green51FlatMultiplicityLaw.reference_cut
#print axioms Green51FlatMultiplicityLaw.raw_displacement
#print axioms Green51FlatMultiplicityLaw.ceil_displacement
