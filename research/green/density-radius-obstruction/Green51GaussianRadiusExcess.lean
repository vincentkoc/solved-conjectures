import Green51NormalHammingTail

/-! # Rounding a Gaussian threshold to an integer Hamming radius -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53MedianQuotientThreshold
namespace Green51DensityRadiusBound
open scoped Classical

noncomputable def normal_excess (z : ℝ) (n : ℕ) := 2*(normal_radius z n+1)-n

theorem normal_equation {z : ℝ} (hz : 0≤z) (n : ℕ) :
    n+normal_excess z n=2*(normal_radius z n+1) := by
  have h := Nat.lt_floor_add_one (((n:ℝ)+z*Real.sqrt n)/2)
  have nonneg := mul_nonneg hz (Real.sqrt_nonneg (n:ℝ))
  have dom : (n:ℝ)≤2*((normal_radius z n:ℝ)+1) := by dsimp [normal_radius]; linarith only [h,nonneg]
  have le : n≤2*(normal_radius z n+1) := by exact_mod_cast dom
  unfold normal_excess; omega

theorem excess_bounds {z : ℝ} (hz : 0≤z) (n : ℕ) :
    z*Real.sqrt n<(normal_excess z n:ℝ) ∧ (normal_excess z n:ℝ)≤z*Real.sqrt n+2 := by
  have eqn : (n:ℝ)+(normal_excess z n:ℝ)=2*((normal_radius z n:ℝ)+1) := by exact_mod_cast normal_equation hz n
  have lo := Nat.lt_floor_add_one (((n:ℝ)+z*Real.sqrt n)/2)
  have hi := Nat.floor_le (show 0≤((n:ℝ)+z*Real.sqrt n)/2 by positivity)
  dsimp [normal_radius] at eqn
  constructor <;> linarith only [eqn,lo,hi]

theorem excess_growth {z : ℝ} (hz : 0<z) : Tendsto (normal_excess z) atTop atTop := by
  have lim : Tendsto (fun n : ℕ => z*Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hz
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [lim.eventually_ge_atTop (m:ℝ)] with n hn
  exact_mod_cast (hn.trans (excess_bounds hz.le n).1.le)

theorem excess_sublinear {z : ℝ} (hz : 0≤z) :
    Tendsto (fun n : ℕ => (normal_excess z n:ℝ)/n) atTop (𝓝 0) := by
  have inf := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have roots : Tendsto (fun n : ℕ => z/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop inf
  have tail : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ (by simpa using roots.add tail)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have rt : 0<Real.sqrt n := Real.sqrt_pos.mpr pos
  calc
    (normal_excess z n:ℝ)/n ≤ (z*Real.sqrt n+2)/n := div_le_div_of_nonneg_right (excess_bounds hz n).2 pos.le
    _ = z/Real.sqrt n+2/n := by rw [add_div]; congr 1; field_simp; nlinarith only [congrArg (fun v => z*v) (Real.sq_sqrt pos.le)]

end Green51DensityRadiusBound

#print axioms Green51DensityRadiusBound.normal_excess
#print axioms Green51DensityRadiusBound.normal_equation
#print axioms Green51DensityRadiusBound.excess_bounds
#print axioms Green51DensityRadiusBound.excess_growth
#print axioms Green51DensityRadiusBound.excess_sublinear
