import Green51ConditionedCoverProbability

/-! # The universal threshold below entropy rate one -/

open scoped Pointwise

open Finset Filter Topology Real
namespace Green51ExactTilingMenus
open scoped Classical Pointwise

theorem correction_vanishes (a b : ℕ → ℕ) (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop) :
    Tendsto (fun r => log (distinct_draw (b r*a r) (b r))/(b r:ℝ)) atTop (𝓝 0) := by
  have low : Tendsto (fun r => log (1-1/(a r:ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat.comp ga)
    have l := h.log (by norm_num)
    simpa using l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [ga.eventually_gt_atTop 1,gb.eventually_gt_atTop 0] with r ar br
    exact (correction_bound ar br).2
  · filter_upwards [ga.eventually_gt_atTop 1,gb.eventually_gt_atTop 0] with r ar br
    have pos := (correction_bound ar br).1
    exact div_nonpos_of_nonpos_of_nonneg (log_nonpos pos.le (draw_upper (by positivity) _)) (by positivity)

variable {G : ℕ → Type*} [∀ r,AddGroup (G r)] [∀ r,DecidableEq (G r)] [∀ r,Fintype (G r)]

theorem subcritical_bound (a b : ℕ → ℕ) (D : (r : ℕ) → Finset (Finset (G r))) {ε : ℝ} (ep : 0<ε)
    (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (order : ∀ᶠ r in atTop,Fintype.card (G r)=b r*a r)
    (shape : ∀ᶠ r in atTop,∀ A∈D r,A.card=a r)
    (budget : ∀ᶠ r in atTop,log ((D r).card+1:ℝ)≤(1-ε)*b r) :
    ∀ᶠ r in atTop,success_fraction (D r) (b r)≤exp (-(ε/2)*(b r:ℝ)) := by
  have cost := (logarithmic_rate.comp gb).sub (correction_vanishes a b ga gb)
  have small := cost.eventually_lt_const (show (-1:ℝ)-0< -1+ε/2 by linarith)
  filter_upwards [ga.eventually_gt_atTop 1,gb.eventually_gt_atTop 0,order,shape,budget,small] with r ar br ord shapes ent gap
  have ap : 0<a r := by omega
  have dp := (correction_bound ar br).1
  have qp := hit_positive br
  have cap := uniform_estimate (D r) ap br ord shapes
  rw [ord] at cap
  have u : (D r).card*hit_rate (b r)≤((D r).card+1)*hit_rate (b r) := by linarith
  have lower : success_fraction (D r) (b r)≤((D r).card+1)*hit_rate (b r)/distinct_draw (b r*a r) (b r) := by
    apply (le_div_iff₀ dp).mpr
    simpa only [mul_comm (success_fraction _ _) _] using cap.trans u
  apply lower.trans
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_div (by positivity) dp.ne',log_mul (by positivity) qp.ne']
  change log (hit_rate (b r))/(b r:ℝ)-log (distinct_draw (b r*a r) (b r))/(b r:ℝ)< -1+ε/2 at gap
  rw [←sub_div,div_lt_iff₀ (by positivity)] at gap
  linarith only [gap,ent]

theorem subcritical (a b : ℕ → ℕ) (D : (r : ℕ) → Finset (Finset (G r))) {ε : ℝ} (ep : 0<ε)
    (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (order : ∀ᶠ r in atTop,Fintype.card (G r)=b r*a r)
    (shape : ∀ᶠ r in atTop,∀ A∈D r,A.card=a r)
    (budget : ∀ᶠ r in atTop,log ((D r).card+1:ℝ)≤(1-ε)*b r) :
    Tendsto (fun r => success_fraction (D r) (b r)) atTop (𝓝 0) := by
  have grow : Tendsto (fun r => (ε/2)*(b r:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp gb).const_mul_atTop (by linarith)
  have lim := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall (fun r => by unfold success_fraction;positivity)
  simpa only [Function.comp_apply,neg_mul] using subcritical_bound a b D ep ga gb order shape budget

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.correction_vanishes
#print axioms Green51ExactTilingMenus.subcritical_bound
#print axioms Green51ExactTilingMenus.subcritical
