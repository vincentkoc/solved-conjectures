import Green43AlgebraicDyadicWeights

/-! # The dyadic population condition from a quantitative Bertrand estimate -/

namespace Green43AlgebraicBertrandTransfer

open Finset Filter Real Green43AlgebraicDyadicWeights
open scoped Classical Topology

theorem population_of_estimate (estimate : ∀ m : ℕ, 4 ≤ m →
    (m : ℝ)*log 4/(3*log (2*m))-1-sqrt (2*m) ≤ (integerBand m).card) : Population := by
  have lp := log_pos (by norm_num : (1:ℝ) < 4)
  let c := log 4 / 24
  have cp : 0 < c := div_pos lp (by norm_num)
  refine ⟨log 4/12, by positivity,?_⟩
  have grow : Tendsto (fun m : ℕ => 2*(m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have tiny := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).bound cp
  filter_upwards [eventually_ge_atTop 4,grow.eventually tiny] with m hm small
  let z : ℝ := 2*m
  have m4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have zp : 1 ≤ z := by dsimp [z]; linarith
  have zlog := log_nonneg zp
  change ‖log z‖ ≤ c*‖z^(1/2:ℝ)‖ at small
  rw [← sqrt_eq_rpow, Real.norm_of_nonneg zlog, Real.norm_of_nonneg (sqrt_nonneg z)] at small
  have sqp : 1 ≤ sqrt z := by simpa using (sqrt_le_sqrt zp)
  have err : (1+sqrt z)*log z ≤ (log 4/6)*m := by
    calc
      _ ≤ (2*sqrt z)*(c*sqrt z) := mul_le_mul (by linarith) small zlog (by positivity)
      _ = _ := by rw [show 2*sqrt z*(c*sqrt z) = 2*c*(sqrt z)^2 by ring, sq_sqrt (by linarith)]; dsimp [c,z]; ring
  have positive : 0 < log z := log_pos (by dsimp [z]; linarith)
  have base := estimate m hm
  change (m:ℝ)*log 4/(3*log z)-1-sqrt z ≤ _ at base
  have frac : (m:ℝ)*log 4/(3*log z) ≤ (integerBand m).card + 1 + sqrt z := by linarith
  have prod := (div_le_iff₀ (by positivity)).mp frac
  have logs : log z ≤ 2*log m := by
    rw [show z = 2*(m:ℝ) by rfl, log_mul (by norm_num) (by linarith : (m:ℝ) ≠ 0)]
    linarith [log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : (2:ℝ) ≤ m)]
  have cnt := mul_le_mul_of_nonneg_left logs (Nat.cast_nonneg (α := ℝ) (integerBand m).card)
  linarith

end Green43AlgebraicBertrandTransfer

#print axioms Green43AlgebraicBertrandTransfer.population_of_estimate
