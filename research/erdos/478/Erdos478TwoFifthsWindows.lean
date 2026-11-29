import Erdos478TwoFifthsCalibration

/-! Almost-full positive windows at every start below the two-fifths exponent. -/
namespace Erdos478.EndpointSpacing
open Real Filter Topology PrimeSpacing LocalSpacing WindowAverage
noncomputable section

theorem two_fifths_windows {u γ : ℝ} (pos : 0<γ) (first : γ<1/5) (second : u+γ<2/5) :
    Tendsto (fun X => primeFraction X (AccurateWindows u γ)) atTop (𝓝 1) := by
  let v := (max γ ((u+γ)/2)+1/5)/2
  have m : max γ ((u+γ)/2)<1/5 := max_lt first (by linarith)
  have v₁ : γ<v := by dsimp [v];linarith [le_max_left γ ((u+γ)/2)]
  have v₂ : u+γ<2*v := by dsimp [v];linarith [le_max_right γ ((u+γ)/2)]
  have v₃ : 5*v<1 := by dsimp [v];linarith
  apply eventual_prime_fraction (grid_density (by norm_num : (3:ℝ)<4))
  filter_upwards [power_calibration v₃ 4,rate_absorption v₁ v₂] with p cal rate
  intro prime good a H ha endpt size
  rcases eq_or_ne H 0 with rfl|hn
  · simp
  have hh := Nat.pos_of_ne_zero hn
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr prime.pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast prime.one_le
  have low := one_le_rpow p1 (pos.le.trans v₁.le)
  have high : (p:ℝ)^v≤p := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le p1 (by linarith : v≤1)
  have en := calibrated_energy prime good ha endpt hh low high cal
  have small := small_window_errors pp size rate
  have card : H+1≤(windowValues p a H).card+pairEnergy p a H := by
    have n := loss_le_energy p a H
    unfold loss at n
    omega
  have cast : (H:ℝ)+1≤((windowValues p a H).card:ℝ)+pairEnergy p a H := by exact_mod_cast card
  linarith only [en,cast,small]

#print axioms two_fifths_windows
end
end Erdos478.EndpointSpacing
