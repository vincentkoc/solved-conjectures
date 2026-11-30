import Erdos722PartialDesignSelfEnvelope
import Erdos722NormalizedCountingLimits

/-! The self-match term vanishes in odd block size and has an explicit involution term in even block size. -/
namespace Erdos722.HigherRegularPacking
open Filter Topology
noncomputable section

theorem odd_self_cost_vanish {r k : ℕ} (rank : 2≤r) (large : 2*r<k) (odd : ¬2∣k) :
    Tendsto (fun v : ℕ => (v:ℝ)*selfEnvelope v r k) atTop (𝓝 0) := by
  have rk : r≤k := by omega
  have kr : 0<(k.choose r:ℝ) := by exact_mod_cast Nat.choose_pos rk
  have num := (HasPowerLimit.choose 0 r).mul (HasPowerLimit.choose 0 (k/3))
  have den := (HasPowerLimit.const (k.choose r:ℝ)).mul (HasPowerLimit.choose 0 k)
  have h := HasPowerLimit.order.mul (num.div den (by positivity))
  have decay := h.vanish (by omega)
  simpa only [selfEnvelope,selfNumerator,if_neg odd,Nat.sub_zero] using decay

theorem even_self_power_limit {r k : ℕ} (rk : r≤k) (even : 2∣k) :
    HasPowerLimit (fun v : ℕ => (v:ℝ)*selfEnvelope v r k) ((1+r+k/2:ℕ)-(k:ℤ))
      ((k.factorial:ℝ)/((k.choose r:ℝ)*r.factorial*(k/2).factorial*2^(k/2))) := by
  have kr : 0<(k.choose r:ℝ) := by exact_mod_cast Nat.choose_pos rk
  have num := (HasPowerLimit.choose 0 r).mul (HasPowerLimit.half_choose (k/2))
  have den := (HasPowerLimit.const (k.choose r:ℝ)).mul (HasPowerLimit.choose 0 k)
  have eq := HasPowerLimit.order.mul (num.div den (by positivity))
  convert eq using 1
  · funext v
    simp [selfEnvelope,selfNumerator,even]
  · push_cast
    ring
  · rw [div_pow,one_pow]
    field_simp

#print axioms odd_self_cost_vanish
#print axioms even_self_power_limit
end
end Erdos722.HigherRegularPacking
