import Green51EmptyBinTilt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Strict decrease of the entropy cost across subtypical uncovered fractions -/

open scoped Pointwise

open Set Real Filter
namespace Green51EmptyBinFrontier
open scoped Topology

theorem cost_derivative {t : ℝ} (tp : 0<t) :
    HasDerivAt cost (deriv share t*log (penalty t)) t := by
  have pp : 0<penalty t := by rw [penalty_eq tp];positivity [share_pos tp]
  have hp : HasDerivAt penalty (t*exp t) t := by
    have h := (((hasDerivAt_id' t).sub_const 1).fun_mul (Real.hasDerivAt_exp t)).const_add 1
    change HasDerivAt (fun x : ℝ => 1+(x-1)*exp x) _ t
    simpa only [one_mul,show exp t+(t-1)*exp t=t*exp t by ring] using h
  have hh := ((hasDerivAt_const t (1:ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
    ((share_derivative tp).differentiableAt.hasDerivAt.fun_mul (hp.log pp.ne'))
  have eq : (0-1:ℝ)+(deriv share t*log (penalty t)+share t*(t*exp t/penalty t))=
      deriv share t*log (penalty t) := by
    rw [penalty_eq tp];field_simp [tp.ne',(share_pos tp).ne'];ring
  change HasDerivAt (fun x : ℝ => 1-x+share x*log (penalty x)) _ t
  simpa only [Function.comp_apply,eq] using hh

theorem cost_one : cost 1=0 := by norm_num [cost,penalty]

theorem cost_decreasing : StrictAntiOn cost (Ioc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
  · intro x hx;exact (cost_derivative hx.1).continuousAt.continuousWithinAt
  · intro x hx;rw [interior_Ioc] at hx
    rw [(cost_derivative hx.1).deriv]
    have range := penalty_range hx.1 hx.2.le
    have small : penalty x<1 := by
      unfold penalty
      linarith only [mul_neg_of_neg_of_pos (sub_neg.mpr hx.2) (exp_pos x)]
    exact mul_neg_of_pos_of_neg (derivative_pos hx.1) (log_neg range.1 small)

theorem cost_bounds {t : ℝ} (tp : 0<t) (tu : t<1) : 0<cost t ∧ cost t<1 := by
  have h := cost_decreasing (show t∈Ioc (0:ℝ) 1 from ⟨tp,tu.le⟩) (show (1:ℝ)∈Ioc 0 1 by simp) tu
  rw [cost_one] at h
  refine ⟨h,?_⟩
  have pr := penalty_range tp tu.le
  unfold cost
  linarith only [tp,mul_nonpos_of_nonneg_of_nonpos (share_pos tp).le (log_nonpos pr.1.le pr.2)]

end Green51EmptyBinFrontier

#print axioms Green51EmptyBinFrontier.cost_derivative
#print axioms Green51EmptyBinFrontier.cost_one
#print axioms Green51EmptyBinFrontier.cost_decreasing
#print axioms Green51EmptyBinFrontier.cost_bounds
