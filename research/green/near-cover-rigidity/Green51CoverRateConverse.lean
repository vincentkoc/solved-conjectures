import Green51EmptyBinMenuUpper

/-! # A rate converse for menus whose near-cover probability stays positive -/

open scoped Pointwise

open Finset Real Filter Green51EmptyBinFrontier Green51NearTilingMenus Green51ExactTilingMenus
namespace Green51NearCoverRigidity
open scoped Topology
variable {G : ℕ → Type*} [∀ n,AddGroup (G n)] [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]

theorem converse_lower (a b L : ℕ → ℕ) (menu : (n : ℕ) → Finset (Finset (G n)))
    {t p : ℝ} (tp : 0<t) (tu : t≤1) (pp : 0<p) (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (order : ∀ᶠ n in atTop,Fintype.card (G n)=b n*a n)
    (shape : ∀ᶠ n in atTop,∀ A∈menu n,A.card=a n) (size : ∀ᶠ n in atTop,(menu n).card≤L n)
    (succ : ∀ᶠ n in atTop,p≤near_fraction (menu n) (b n) (share t))
    {u : ℝ} (less : u<cost t) :
    ∀ᶠ n in atTop,u<log (1+(L n:ℝ))/(b n:ℝ) := by
  let F := near_factor t (penalty t) (share t)
  have yp := penalty_range tp tu
  have fp : 0<F := factor_positive tp yp.1 _
  have z := (((tendsto_const_div_atTop_nhds_zero_nat (log p)).comp gb).sub (logarithmic_rate.comp gb)).add
    (correction_vanishes a b ga gb)
  have zb := z.sub_const (log F)
  have eq : 0-(-1:ℝ)+0-log F=cost t := by simpa only [sub_neg_eq_add,zero_add,add_zero] using exact_cost tp tu
  rw [eq] at zb
  filter_upwards [ga.eventually_gt_atTop 1,gb.eventually_gt_atTop 0,order,shape,size,succ,zb.eventually_const_lt less]
    with n an bn ord shapes lm hitting bound
  have cap := probability_bound (menu n) (by omega : 0<a n) bn ord shapes (share t) tp yp.1 yp.2
  rw [ord] at cap
  have dp := (correction_bound an bn).1
  have hp := hit_positive bn
  have cmp : distinct_draw (b n*a n) (b n)*p≤(1+(L n:ℝ))*hit_rate (b n)*F^(b n) := by
    apply (mul_le_mul_of_nonneg_left hitting dp.le).trans (cap.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (pow_pos fp _).le
    apply mul_le_mul_of_nonneg_right _ hp.le
    have : ((menu n).card:ℝ)≤L n := by exact_mod_cast lm
    linarith
  have lg := log_le_log (mul_pos dp pp) cmp
  rw [log_mul dp.ne' pp.ne',log_mul (by positivity) (pow_pos fp _).ne',
    log_mul (by positivity) hp.ne',log_pow] at lg
  change u<log p/b n-log (hit_rate (b n))/b n+log (distinct_draw (b n*a n) (b n))/b n-log F at bound
  have pos : (0:ℝ)<b n := by exact_mod_cast bn
  rw [←sub_div,←add_div,lt_sub_iff_add_lt,lt_div_iff₀ pos] at bound
  apply (lt_div_iff₀ pos).mpr
  linarith only [lg,bound]

end Green51NearCoverRigidity

#print axioms Green51NearCoverRigidity.converse_lower
