import Green51NearCoverParameters
import Green51NearTilingFractions

/-! # A positive uncovered fraction below the exact tiling threshold -/

open scoped Pointwise

open Finset Real Filter Topology Green51ExactTilingMenus
namespace Green51NearTilingMenus
open scoped Classical Pointwise
variable {G : ℕ → Type*} [∀ r,AddGroup (G r)] [∀ r,DecidableEq (G r)] [∀ r,Fintype (G r)]

theorem eventual_holes (a b : ℕ → ℕ) (D : (r : ℕ) → Finset (Finset (G r))) {ε : ℝ} (ep : 0<ε)
    (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (order : ∀ᶠ r in atTop,Fintype.card (G r)=b r*a r)
    (shape : ∀ᶠ r in atTop,∀ A∈D r,A.card=a r)
    (budget : ∀ᶠ r in atTop,log ((D r).card+1:ℝ)≤(1-ε)*b r) :
    ∀ᶠ r in atTop,near_fraction (D r) (b r) (uncovered_share ε)≤exp (-(ε/2)*(b r:ℝ)) := by
  set t := activity ε
  set y := hole_penalty ε
  set δ := uncovered_share ε
  obtain ⟨tp,tu,_⟩ := activity_bounds ep
  change 0<t at tp
  change t≤1/2 at tu
  have yp : 0<y := by change 0<t^2;positivity
  have yu : y≤1 := by change t^2≤1;nlinarith [mul_nonneg tp.le (show 0≤1-t by linarith)]
  have fp := factor_positive tp yp δ
  have fc : log (near_factor t y δ)≤ε/4 := factor_cost ep
  have cost := (logarithmic_rate.comp gb).sub (correction_vanishes a b ga gb)
  have small := cost.eventually_lt_const (show (-1:ℝ)-0< -1+ε/4 by linarith)
  filter_upwards [ga.eventually_gt_atTop 1,gb.eventually_gt_atTop 0,order,shape,budget,small] with r ar br ord shapes ent gap
  have ap : 0<a r := by omega
  have dp := (correction_bound ar br).1
  have qp := hit_positive br
  have cap := probability_bound (D r) ap br ord shapes δ tp yp yu
  rw [ord] at cap
  have rhspos := mul_pos qp (pow_pos fp (b r))
  have upper : near_fraction (D r) (b r) δ≤((D r).card+1)*hit_rate (b r)*(near_factor t y δ)^(b r)/distinct_draw (b r*a r) (b r) := by
    apply (le_div_iff₀ dp).mpr
    rw [mul_comm (near_fraction _ _ _)]
    exact cap.trans (by nlinarith only [rhspos])
  apply upper.trans
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_div (by positivity) dp.ne',log_mul (by positivity) (pow_pos fp _).ne',
    log_mul (by positivity) qp.ne',log_pow]
  change log (hit_rate (b r))/(b r:ℝ)-log (distinct_draw (b r*a r) (b r))/(b r:ℝ)< -1+ε/4 at gap
  rw [←sub_div,div_lt_iff₀ (by positivity)] at gap
  linarith only [gap,ent,mul_le_mul_of_nonneg_left fc (show (0:ℝ)≤b r by positivity)]

theorem subcritical_fraction (a b : ℕ → ℕ) (D : (r : ℕ) → Finset (Finset (G r))) {ε : ℝ} (ep : 0<ε)
    (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (order : ∀ᶠ r in atTop,Fintype.card (G r)=b r*a r)
    (shape : ∀ᶠ r in atTop,∀ A∈D r,A.card=a r)
    (budget : ∀ᶠ r in atTop,log ((D r).card+1:ℝ)≤(1-ε)*b r) :
    Tendsto (fun r => near_fraction (D r) (b r) (uncovered_share ε)) atTop (𝓝 0) := by
  have grow : Tendsto (fun r => (ε/2)*(b r:ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop.comp gb).const_mul_atTop (by linarith)
  have lim := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall (fun r => by unfold near_fraction;positivity)
  simpa only [Function.comp_apply,neg_mul] using eventual_holes a b D ep ga gb order shape budget

end Green51NearTilingMenus

#print axioms Green51NearTilingMenus.eventual_holes
#print axioms Green51NearTilingMenus.subcritical_fraction
