import Erdos722InvolutionLeadingTerm

/-! Multiplication and division of binomial estimates normalized by integer powers of the order. -/
namespace Erdos722.HigherRegularPacking
open Filter Topology
noncomputable section

def HasPowerLimit (f : ℕ → ℝ) (e : ℤ) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => f n/(n:ℝ)^e) atTop (𝓝 c)

namespace HasPowerLimit
variable {f g : ℕ → ℝ} {d e : ℤ} {a b : ℝ}

theorem mul (u : HasPowerLimit f d a) (v : HasPowerLimit g e b) :
    HasPowerLimit (fun n => f n*g n) (d+e) (a*b) := by
  apply (Filter.Tendsto.mul u v).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ne : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  simp only [zpow_add₀ ne,mul_div_mul_comm]

theorem div (u : HasPowerLimit f d a) (v : HasPowerLimit g e b) (nz : b≠0) :
    HasPowerLimit (fun n => f n/g n) (d-e) (a/b) := by
  apply (Filter.Tendsto.div u v nz).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ne : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  simp only [Pi.div_apply,zpow_sub₀ ne]
  ring

theorem const (c : ℝ) : HasPowerLimit (fun _ => c) 0 c := by simp [HasPowerLimit]
theorem order : HasPowerLimit (fun n : ℕ => (n:ℝ)) 1 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [ne_of_gt hn]

theorem choose (c k : ℕ) : HasPowerLimit (fun n : ℕ => ((n-c).choose k:ℝ)) k (1/(k.factorial:ℝ)) := by
  simpa only [HasPowerLimit,zpow_natCast] using normalized_shifted_choose c k

theorem half_choose (k : ℕ) : HasPowerLimit (fun n : ℕ => ((n/2).choose k:ℝ)) k ((1/2:ℝ)^k/k.factorial) := by
  simpa only [HasPowerLimit,zpow_natCast] using normalized_half_choose k

theorem vanish (u : HasPowerLimit f e a) (neg : e<0) : Tendsto f atTop (𝓝 0) := by
  have lim := Filter.Tendsto.mul u ((tendsto_zpow_atTop_zero (𝕜:=ℝ) neg).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change f n/(n:ℝ)^e*(n:ℝ)^e=f n
  exact div_mul_cancel₀ _ (zpow_ne_zero _ (by exact_mod_cast hn.ne'))

theorem degree_zero (u : HasPowerLimit f 0 a) : Tendsto f atTop (𝓝 a) := by
  simpa only [HasPowerLimit,zpow_zero,div_one] using u

end HasPowerLimit
#print axioms HasPowerLimit.mul
#print axioms HasPowerLimit.div
#print axioms HasPowerLimit.const
#print axioms HasPowerLimit.order
#print axioms HasPowerLimit.choose
#print axioms HasPowerLimit.half_choose
#print axioms HasPowerLimit.vanish
#print axioms HasPowerLimit.degree_zero
end
end Erdos722.HigherRegularPacking
