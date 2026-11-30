import Green51RankCutoffCalibration
import Green51MovingCountThresholds

/-! # The displacement of the vacancy cutoff after reserving the observed coordinates -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Filter Real Green51FixedCodimensionFlats Green51GaussianPlaneWindow Green51FlatMultiplicityLaw
open scoped Topology

theorem remaining_grows {r : ℕ} (hr : 0< r) (h : ℕ → ℕ) {t : ℝ}
    (samples : Tendsto (fun n => (h n:ℝ)/sqrt (flatTarget r n)) atTop (𝓝 t)) :
    (∀ᶠ n : ℕ in atTop,h n≤ n) ∧ Tendsto (fun n => n-h n) atTop atTop := by
  have rel : Tendsto (fun n => (h n:ℝ)/flatTarget r n) atTop (𝓝 0) := by
    apply (samples.div_atTop (tendsto_sqrt_atTop.comp (target_grows hr))).congr'
    exact Eventually.of_forall fun n => by
      change (h n:ℝ)/sqrt (flatTarget r n)/sqrt (flatTarget r n)=_
      rw [div_div,←sq,sq_sqrt (target_pos hr n).le]
  have bound : ∀ᶠ n : ℕ in atTop,2*h n< n+2 := by
    filter_upwards [rel.eventually (gt_mem_nhds (show 0<1/(2*slope r) by exact one_div_pos.mpr (mul_pos (by norm_num) (slope_pos hr))))] with n hn
    have a := (div_lt_div_iff₀ (target_pos hr n) (mul_pos (by norm_num) (slope_pos hr))).mp hn
    change (h n:ℝ)*(2*slope r)<1*(slope r*((n:ℝ)+2)) at a
    have b : (2*(h n:ℝ))*(slope r)<((n:ℝ)+2)*(slope r) := by nlinarith only [a]
    exact_mod_cast (lt_of_mul_lt_mul_right b (slope_pos hr).le)
  refine ⟨?_,?_⟩
  · filter_upwards [bound,eventually_ge_atTop 2] with n hn hh;omega
  · rw [tendsto_atTop]
    intro m
    filter_upwards [bound,eventually_ge_atTop (2*m+2)] with n hn hh;omega

theorem remaining_target {r n h : ℕ} (le : h≤ n) :
    flatTarget r (n-h)=flatTarget r n-slope r*h := by
  unfold flatTarget dimension
  rw [Nat.cast_sub le]
  ring

theorem moving_cut {r : ℕ} (hr : 0< r) (h : ℕ → ℕ) {t : ℝ}
    (samples : Tendsto (fun n => (h n:ℝ)/sqrt (flatTarget r n)) atTop (𝓝 t)) (c : ℕ → ℕ) {C : ℝ}
    (bound : ∀ᶠ n : ℕ in atTop,|(c n:ℝ)-flatTarget r (n-h n)|≤ C) :
    Tendsto (fun n => ((c n:ℝ)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 (-(slope r*t))) := by
  let g := fun n => (c n:ℝ)+slope r*h n
  have b : ∀ᶠ n : ℕ in atTop,|g n-flatTarget r n|≤ C := by
    filter_upwards [(remaining_grows hr h samples).1,bound] with n room hn
    rw [remaining_target room] at hn
    rwa [show g n-flatTarget r n=(c n:ℝ)-(flatTarget r n-slope r*h n) by dsimp [g];ring]
  have quiet := bounded_displacement (target_grows hr) b
  have shift := quiet.sub (samples.const_mul (slope r))
  rw [zero_sub] at shift
  apply shift.congr'
  exact Eventually.of_forall fun n => by dsimp [g];ring

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.remaining_grows
#print axioms Green51HiddenQuotientExperiments.remaining_target
#print axioms Green51HiddenQuotientExperiments.moving_cut
