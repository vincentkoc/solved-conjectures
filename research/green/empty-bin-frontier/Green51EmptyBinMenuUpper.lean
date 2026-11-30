import Green51EmptyBinParameters
import Green51RobustTilingThreshold

/-! # Uniform menu bound at the empty-bin rate -/

open scoped Pointwise

open Finset Real Filter Green51ExactTilingMenus Green51NearTilingMenus
namespace Green51EmptyBinFrontier
open scoped Classical Pointwise Topology
variable {G : ℕ → Type*} [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,AddGroup (G n)]

theorem exclusion (a b : ℕ → ℕ) (menu : (r : ℕ) → Finset (Finset (G r))) {t ε : ℝ}
    (tp : 0<t) (tu : t≤1) (ep : 0<ε) (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (order : ∀ᶠ r in atTop,Fintype.card (G r)=b r*a r)
    (shape : ∀ᶠ r in atTop,∀ A∈menu r,A.card=a r)
    (budget : ∀ᶠ r in atTop,log ((menu r).card+1:ℝ)≤(cost t-2*ε)*b r) :
    ∀ᶠ r in atTop,near_fraction (menu r) (b r) (share t)≤exp (-ε*b r) := by
  obtain ⟨yp,yu⟩ := penalty_range tp tu
  have fp := factor_positive tp yp (share t)
  have fc := exact_cost tp tu
  have rate := (logarithmic_rate.comp gb).sub (correction_vanishes a b ga gb)
  have small := rate.eventually_lt_const (show (-1:ℝ)-0< -1+ε by linarith)
  filter_upwards [ga.eventually_gt_atTop 1,gb.eventually_gt_atTop 0,order,shape,budget,small] with r ar br ord shapes ent gap
  have ap : 0<a r := by omega
  have dp := (correction_bound ar br).1
  have qp := hit_positive br
  have cap := probability_bound (menu r) ap br ord shapes (share t) tp yp yu
  rw [ord] at cap
  have rhspos := mul_pos qp (pow_pos fp (b r))
  have upper : near_fraction (menu r) (b r) (share t)≤((menu r).card+1)*hit_rate (b r)*
      (near_factor t (penalty t) (share t))^(b r)/distinct_draw (b r*a r) (b r) := by
    apply (le_div_iff₀ dp).mpr
    rw [mul_comm (near_fraction _ _ _)]
    exact cap.trans (by nlinarith only [rhspos])
  apply upper.trans
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_div (by positivity) dp.ne',log_mul (by positivity) (pow_pos fp _).ne',
    log_mul (by positivity) qp.ne',log_pow]
  change log (hit_rate (b r))/(b r:ℝ)-log (distinct_draw (b r*a r) (b r))/(b r:ℝ)< -1+ε at gap
  rw [←sub_div,div_lt_iff₀ (by positivity)] at gap
  rw [←fc] at ent
  linarith only [gap,ent]

end Green51EmptyBinFrontier

#print axioms Green51EmptyBinFrontier.exclusion
