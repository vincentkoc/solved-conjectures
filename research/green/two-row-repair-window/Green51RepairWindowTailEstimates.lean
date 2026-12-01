import Green51SparseTraceMomentBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Explicit decay bounds above the two-row correction threshold -/

open scoped Pointwise

open Filter Green51SparseOrbitCounts Real
open scoped Topology

namespace Green51RepairCapacity

theorem fair_cutoff (v : ℝ) (pos : 0≤v) :
    let k := ⌊(8/5)*v⌋₊
    exp v/(2:ℝ)^k ≤ 2*exp (-v/15) := by
  let k := ⌊(8/5)*v⌋₊
  have floor : (8/5)*v<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have k0 : 0≤(k:ℝ)+1 := by positivity
  have log : 2/3<(Real.log 2) := by linarith [Real.log_two_gt_d9]
  have km := mul_le_mul_of_nonneg_left log.le k0
  have arg : v-(k:ℝ)*Real.log 2≤Real.log 2+(-v/15) := by nlinarith
  have pow : exp ((k:ℝ)*Real.log 2)=(2:ℝ)^k := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  change exp v/(2:ℝ)^k ≤ _
  calc
    _ = exp (v-(k:ℝ)*Real.log 2) := by rw [Real.exp_sub,pow]
    _ ≤ exp (Real.log 2+(-v/15)) := Real.exp_le_exp.mpr arg
    _ = _ := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]

theorem bad_cutoff_bound {v μ I : ℝ} (pos : 0<v) (lo : (7/4)*v≤μ) (hi : μ≤(7/2)*v)
    (scale : I≤2*exp v) :
    let k := ⌊(8/5)*v⌋₊
    (k:ℝ)<μ ∧ μ/(μ-k)^2+(1+2*I*μ)/(2:ℝ)^k ≤ 160/v+(2+28*v)*exp (-v/15) := by
  let k := ⌊(8/5)*v⌋₊
  have floor : (k:ℝ)≤(8/5)*v := Nat.floor_le (by positivity)
  have gap : (3/20)*v≤μ-k := by linarith
  have gp : 0<μ-k := by linarith
  refine ⟨by linarith,add_le_add ?_ ?_⟩
  · apply (div_le_div_iff₀ (sq_pos_of_pos gp) pos).mpr
    have sq : ((3/20)*v)^2≤(μ-k)^2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right hi pos.le]
  · have μp : 0≤μ := by linarith
    have ev := Real.add_one_le_exp v
    have numerator : 1+2*I*μ ≤ (1+14*v)*exp v := by
      nlinarith [mul_le_mul_of_nonneg_right scale μp, mul_le_mul_of_nonneg_right hi (Real.exp_pos v).le]
    have upper := div_le_div_of_nonneg_right numerator (show 0≤(2:ℝ)^k by positivity)
    rw [mul_div_assoc] at upper
    apply upper.trans
    have cap := mul_le_mul_of_nonneg_left (fair_cutoff v pos.le) (show 0≤1+14*v by linarith)
    linarith only [cap,show (1+14*v)*(2*exp (-v/15))=(2+28*v)*exp (-v/15) by ring]

theorem decay_profile : Tendsto (fun v : ℝ => 160/v+(2+28*v)*exp (-v/15)) atTop (𝓝 0) := by
  have scale : Tendsto (fun v : ℝ => -v/15) atTop atBot := by
    have up := (tendsto_id (α:=ℝ)).atTop_div_const (by norm_num : (0:ℝ)<15)
    simpa only [neg_div,Function.comp_def,id_eq] using tendsto_neg_atTop_atBot.comp up
  have small := Real.tendsto_exp_atBot.comp scale
  have lin : Tendsto (fun v : ℝ => v*exp (-v/15)) atTop (𝓝 0) := by
    convert tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) (1/15:ℝ) (by norm_num) using 1
    funext v
    rw [Real.rpow_one]
    congr 2
    ring
  have inv : Tendsto (fun v : ℝ => 160/v) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have rhs : Tendsto (fun v : ℝ => 160/v+(2*exp (-v/15)+28*(v*exp (-v/15)))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,Function.comp_def] using inv.add ((small.const_mul 2).add (lin.const_mul 28))
  apply rhs.congr'
  exact Eventually.of_forall (fun v => by dsimp;ring)

end Green51RepairCapacity

#print axioms Green51RepairCapacity.fair_cutoff
#print axioms Green51RepairCapacity.bad_cutoff_bound
#print axioms Green51RepairCapacity.decay_profile
