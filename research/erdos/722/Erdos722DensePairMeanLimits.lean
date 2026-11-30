import Erdos722DensePairMeanDeficit
import Erdos722IntersectionCostLimits

/-! Normalize the pair mean and its uniform census error by the power
`2*r+1-k`. The main coefficient is the same for every finite group. -/

namespace Erdos722.DenseRegularCollisions
open Filter Topology HigherRegularPacking RegularPacking
noncomputable section

def denseDegree (r k : ℕ) := 2*r+1-k

def fullRate (r k : ℕ) : ℝ := ((k-r).factorial:ℝ)^2/(2*(k.factorial:ℝ))

def principalScale (v r k : ℕ) : ℝ :=
  ((v:ℝ)*pairEnvelope v r k 0/(v:ℝ)^(denseDegree r k))/2

theorem principal_scale_limit {r k : ℕ} (rk : r≤k) (dense : k≤2*r) :
    Tendsto (fun v => principalScale v r k) atTop (𝓝 (fullRate r k)) := by
  have step := disjoint_rank_power_limit rk
  have cast : (↑(2*r+1):ℤ)-(k:ℤ) = (denseDegree r k:ℤ) := by dsimp [denseDegree]; omega
  rw [cast] at step
  have kr : 0<(k.choose r:ℝ) := by exact_mod_cast Nat.choose_pos rk
  have fact : (k.factorial:ℝ)=(k.choose r:ℝ)*r.factorial*(k-r).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial rk).symm
  have val : ((k.factorial:ℝ)/((k.choose r:ℝ)*r.factorial)^2)/2 = fullRate r k := by
    unfold fullRate
    rw [fact]
    field_simp
  rw [←val]
  exact (show Tendsto (fun v : ℕ => (v:ℝ)*pairEnvelope v r k 0/(v:ℝ)^(denseDegree r k)) atTop
    (𝓝 ((k.factorial:ℝ)/((k.choose r:ℝ)*r.factorial)^2)) by
      simpa only [HasPowerLimit, zpow_natCast] using step).div_const 2

theorem power_monomial (a : ℕ) : HasPowerLimit (fun v : ℕ => (v:ℝ)^a) a 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with v hv
  simp [zpow_natCast, show (v:ℝ)≠0 by exact_mod_cast hv.ne']

theorem normalized_mean_remainder_zero {r k : ℕ} (size : 3≤k) (dense : k≤2*r) :
    Tendsto (fun v => meanRemainder v r k/(v:ℝ)^(denseDegree r k)) atTop (𝓝 0) := by
  let m := denseDegree r k
  have pos : (1/(k.factorial:ℝ))≠0 := by positivity
  have a := (((power_monomial (2*r)).div (HasPowerLimit.choose k k) pos).div
    (power_monomial m) (by norm_num)).vanish (by dsimp [m,denseDegree]; omega)
  have b := (((power_monomial (2*r+2+k/2)).div
    ((HasPowerLimit.choose 0 k).mul (HasPowerLimit.choose k k)) (mul_ne_zero pos pos)).div
    (power_monomial m) (by norm_num)).vanish (by dsimp [m,denseDegree]; omega)
  have lim := (a.const_mul (((k:ℝ)+k^2)/2)).add (b.const_mul (1/2))
  simp only [mul_zero, add_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (2*k), eventually_gt_atTop 0] with v fit vp
  have av : 0<(v.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k≤v)
  have bv : 0<((v-k).choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k≤v-k)
  have nv : 0<(v:ℝ) := by exact_mod_cast vp
  simp only [meanRemainder, Nat.sub_zero, m]
  field_simp

#print axioms denseDegree
#print axioms fullRate
#print axioms principalScale
#print axioms principal_scale_limit
#print axioms power_monomial
#print axioms normalized_mean_remainder_zero
end
end Erdos722.DenseRegularCollisions
