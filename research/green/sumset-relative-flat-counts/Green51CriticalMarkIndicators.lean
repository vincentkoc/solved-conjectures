import Green51FlatPrecisionRegions
import Green51DeterministicLogMarks
import Green51AffineMultiplicativeScale

/-! # Approximating the logarithmic residual by the occurrence indicator -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Filter Real Green53BasisHoles Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51ConditionalPlaneRanks Green51FlatMultiplicityLaw
open scoped Classical Topology

theorem marked_model {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {x δ : ℝ} (dp : 0<δ)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x)) :
    Tendsto (fun n => tracking n (p n) (fun D => δ≤|markedGap (tally r D)
      (graphMean (n+2-r) r D.card) (carrierScale (n+2-r) r)|)) atTop (𝓝 0) := by
  let η : ℝ := min (δ/4) (1/4)
  have ep : 0<η := lt_min (by linarith) (by norm_num)
  have tiny : η≤1/4 := min_le_right _ _
  have good : 2*η<δ := by have h : η≤δ/4 := min_le_left _ _;linarith
  let P := fun (n k : ℕ) (D : Finset (Cube (n+2))) => δ≤|markedGap (tally r D)
    (graphMean (n+2-r) r k) (carrierScale (n+2-r) r)|
  apply critical_comparison hr p ep center P
  have grow : Tendsto (fun t : ℕ => exp ((t:ℝ)*(-log (clear r)))) atTop atTop :=
    tendsto_exp_atTop.comp (by simpa only [mul_comm] using
      (tendsto_const_nhds (x:= -log (clear r))).pos_mul_atTop (neg_pos.mpr (log_clear_neg hr)) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [grow.eventually_ge_atTop (1/η)] with t big
  apply Eventually.of_forall
  intro n space
  constructor
  · intro k hk D out
    by_contra hn
    have acc : |(tally r D:ℝ)/fullMean (n+2-r) r k-1|<η := lt_of_not_ge hn
    rw [scaled_mean] at acc
    have sl := (big.trans (below_mean hr space)).trans (mean_antitone _ hr hk.le)
    have h := early_log_error ep tiny (scale_one_le (n+2-r) r) sl (tally r D) acc
    exact (not_le.mpr (h.trans_lt good)) out
  · intro k hk D out
    by_contra h
    have z : tally r D=0 := Nat.eq_zero_of_not_pos (fun pos => h ((Green51FlatMultiplicityLaw.positive_iff D).mp pos))
    have sl := (mean_antitone _ hr hk).trans (above_mean _ t hr)
    have u : exp ((t:ℝ)*log (clear r))≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg t) (log_clear_neg hr).le)
    dsimp only [P] at out
    rw [z,late_log_error (sl.trans u),abs_zero] at out
    exact (not_le.mpr dp) out

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.marked_model
