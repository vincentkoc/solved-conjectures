import Erdos722DenseGlobalSecondMoment
import Erdos722NormalizedCountingLimits

/-! Removing the points of one disjoint block pair changes the size of
the remaining orbit by a factor tending to one. -/

namespace Erdos722.DenseRegularCollisions
open Filter Topology HigherRegularPacking
noncomputable section

theorem orbit_power_limit (u k : ℕ) :
    HasPowerLimit (fun v : ℕ => (remainingOrbit v u k : ℝ)) (k+k:ℤ)
      ((1/(k.factorial:ℝ))*(1/(k.factorial:ℝ))) := by
  have both := (HasPowerLimit.choose u k).mul (HasPowerLimit.choose (u+k) k)
  simpa only [remainingOrbit, Nat.cast_mul, Nat.sub_sub] using both

theorem orbit_ratio_limit (k : ℕ) :
    Tendsto (fun v : ℕ => (remainingOrbit v 0 k:ℝ)/remainingOrbit v (2*k) k) atTop (𝓝 1) := by
  have nz : (1/(k.factorial:ℝ))*(1/(k.factorial:ℝ))≠0 := by positivity
  have rat := (orbit_power_limit 0 k).div (orbit_power_limit (2*k) k) nz
  rw [sub_self,div_self nz] at rat
  exact rat.degree_zero

theorem orbit_positive {v u k : ℕ} (room : u+2*k≤v) : 0<remainingOrbit v u k :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

#print axioms orbit_power_limit
#print axioms orbit_ratio_limit
#print axioms orbit_positive
end
end Erdos722.DenseRegularCollisions
