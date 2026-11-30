import Erdos722UniformRankMatchEnvelope
import Erdos722NormalizedCountingLimits

/-! Positive intersection ranks have vanishing total cost even at the odd boundary k = 2r+1. -/
namespace Erdos722.HigherRegularPacking
open Filter Topology
noncomputable section

theorem positive_rank_cost_vanish {r k j : ℕ} (two : 2≤k) (pos : 0<j) (jr : j≤r) (large : 2*r<k) :
    Tendsto (fun v : ℕ => (v:ℝ)*pairEnvelope v r k j) atTop (𝓝 0) := by
  have rk : r≤k := by omega
  have kr : 0<(k.choose r:ℝ) := by exact_mod_cast Nat.choose_pos rk
  have kj : 0<((k-j).choose (r-j):ℝ) := by exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right rk j)
  let C : ℝ := (k.choose r:ℝ)*(k-j).choose (r-j)
  have cn : 0<C := mul_pos kr kj
  have num := ((HasPowerLimit.choose 0 r).mul (HasPowerLimit.choose j (r-j))).mul
    (HasPowerLimit.order.mul (HasPowerLimit.choose 2 (k-2)))
  have den := ((HasPowerLimit.const C).mul (HasPowerLimit.choose 0 k)).mul (HasPowerLimit.choose k (k-j))
  have exact := HasPowerLimit.order.mul (num.div den (by positivity))
  have decay := exact.vanish (by
    omega)
  simpa only [pairEnvelope,overlapNumerator,if_neg pos.ne',Nat.sub_zero,Nat.cast_mul,C] using decay

theorem disjoint_rank_power_limit {r k : ℕ} (rk : r≤k) :
    HasPowerLimit (fun v : ℕ => (v:ℝ)*pairEnvelope v r k 0) ((2*r+1:ℕ)- (k:ℤ))
      ((k.factorial:ℝ)/((k.choose r:ℝ)*r.factorial)^2) := by
  have kr : 0<(k.choose r:ℝ) := by exact_mod_cast Nat.choose_pos rk
  let C : ℝ := (k.choose r:ℝ)*k.choose r
  have cn : 0<C := mul_pos kr kr
  have num := ((HasPowerLimit.choose 0 r).mul (HasPowerLimit.choose 0 r)).mul (HasPowerLimit.choose 0 k)
  have den := ((HasPowerLimit.const C).mul (HasPowerLimit.choose 0 k)).mul (HasPowerLimit.choose k k)
  have eq := HasPowerLimit.order.mul (num.div den (by positivity))
  convert eq using 1
  · funext v
    simp [pairEnvelope,overlapNumerator,C]
  · push_cast
    ring
  · dsimp [C]
    field_simp

#print axioms positive_rank_cost_vanish
#print axioms disjoint_rank_power_limit
end
end Erdos722.HigherRegularPacking
