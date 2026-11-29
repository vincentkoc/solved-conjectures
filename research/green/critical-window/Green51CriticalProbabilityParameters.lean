import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The logarithmic critical window implies a vanishing cubic error -/

open scoped Pointwise

namespace Green51PoissonRows
open Filter Real
open scoped Topology

theorem critical_parameters (h p : ℕ → ℝ) (grow : Tendsto h atTop atTop)
    (positive : ∀ᶠ n in atTop, 0≤p n) {t : ℝ}
    (center : Tendsto (fun n => h n*(p n)^2/2-Real.log (h n)) atTop (𝓝 t)) :
    Tendsto (fun n => h n*Real.exp (-(h n)*(p n)^2/2)) atTop (𝓝 (Real.exp (-t))) ∧
    Tendsto (fun n => h n*(p n)^3) atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 0) := by
  have big := grow.eventually_gt_atTop 1
  have mean := (Real.continuous_exp.continuousAt.tendsto.comp center.neg)
  constructor
  · apply mean.congr'
    filter_upwards [big] with n hn
    change Real.exp (-(h n*p n^2/2-Real.log (h n)))=_
    rw [neg_sub,sub_eq_add_neg,Real.exp_add,Real.exp_log (by linarith)]
    congr 2 <;> ring
  have g := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp grow
  have lg := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).tendsto_div_nhds_zero.comp grow
  have normalized := ((center.div_atTop g).add lg).const_mul 2
  have cube := normalized.pow 3
  norm_num at cube
  have sq : Tendsto (fun n => (h n*(p n)^3)^2) atTop (𝓝 0) := by
    apply cube.congr'
    filter_upwards [big] with n hn
    have hn₀ : 0<h n := by linarith
    have rt : ((h n)^(1/3:ℝ))^3=h n := by
      rw [←Real.rpow_mul_natCast hn₀.le]
      norm_num
    change (2*((h n*(p n)^2/2-Real.log (h n))/(h n)^(1/3:ℝ) + Real.log (h n)/(h n)^(1/3:ℝ)))^3=_
    rw [←add_div,sub_add_cancel,show 2*(h n*p n^2/2 / h n^(1/3:ℝ)) =
      h n*p n^2 / h n^(1/3:ℝ) by ring,div_pow,rt]
    field_simp <;> ring
  have err : Tendsto (fun n => h n*(p n)^3) atTop (𝓝 0) := by
    have sr := sq.sqrt
    rw [Real.sqrt_zero] at sr
    apply sr.congr'
    filter_upwards [positive,big] with n hp hn
    exact Real.sqrt_sq (mul_nonneg (by linarith) (pow_nonneg hp _))
  refine ⟨err,?_⟩
  have po : Tendsto (fun n => (p n)^3) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ err
    · filter_upwards [positive] with n hn using pow_nonneg hn _
    · filter_upwards [positive,big] with n hp hn
      exact le_mul_of_one_le_left (pow_nonneg hp _) hn.le
  have pp := po.rpow_const (Or.inr (by norm_num : (0:ℝ)≤1/3))
  have eq₀ : (0:ℝ)^(1/3:ℝ)=0 := Real.zero_rpow (by norm_num)
  rw [eq₀] at pp
  apply pp.congr'
  filter_upwards [positive] with n hp
  change ((p n)^3)^(1/3:ℝ)=_
  rw [←Real.rpow_natCast_mul hp]
  norm_num

end Green51PoissonRows

#print axioms Green51PoissonRows.critical_parameters
