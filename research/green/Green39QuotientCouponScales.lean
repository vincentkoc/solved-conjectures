import Green39CouponWindowScale
import Green39RareCellLimit

/-! # Sampling at the first quotient occupancy transition -/

open Finset Filter Topology Real Green39CouponWindowScale Green39RareCellLimit

namespace Green39QuotientCouponScales

noncomputable def density (s : ℝ) (q k : ℕ) : ℝ := (k:ℝ)/q+s/log q
noncomputable def inclusion (s : ℝ) (q d k : ℕ) : ℝ := density s q k/d
noncomputable def displacement (q : ℕ) : ℝ := (q:ℝ)/log q

structure Window (q d k : ℕ → ℕ) (c : ℝ) : Prop where
  index : Tendsto q atTop atTop
  size : ∀ᶠ j in atTop,q j ≤ d j
  center : Tendsto (fun j => (k j:ℝ)/q j-log (q j)) atTop (𝓝 c)

variable {q d k : ℕ → ℕ} {c : ℝ}

theorem centered (W : Window q d k c) (s : ℝ) :
    Tendsto (fun j => density s (q j) (k j)-log (q j)) atTop (𝓝 c) := by
  have top := log_top.comp W.index
  have bias := tendsto_const_nhds.div_atTop (a:=s) top
  simpa only [density,add_sub_right_comm,add_zero,Function.comp_apply] using W.center.add bias

theorem ratio (W : Window q d k c) (s : ℝ) :
    Tendsto (fun j => density s (q j) (k j)/log (q j)) atTop (𝓝 1) := by
  have top := log_top.comp W.index
  have van := (centered W s).div_atTop top
  have h := van.add_const 1
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [top.eventually_gt_atTop (0:ℝ)] with j pos
  change (density s (q j) (k j)-log (q j))/log (q j)+1=_
  change 0 < log (q j:ℝ) at pos
  rw [sub_div,div_self pos.ne']
  ring

theorem log_weight (W : Window q d k c) (s : ℝ) (a b : ℕ) :
    Tendsto (fun j => (density s (q j) (k j))^a*(log (q j))^b/q j) atTop (𝓝 0) := by
  have first := (ratio W s).pow a
  have second := (log_loss (a+b)).comp W.index
  have h := first.mul second
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [(log_top.comp W.index).eventually_gt_atTop (0:ℝ)] with j p
  change (density s (q j) (k j)/log (q j))^a*((log (q j))^(a+b)/q j)=_
  change 0 < log (q j:ℝ) at p
  rw [div_pow,pow_add,←mul_div_assoc]
  congr 1
  field_simp [pow_ne_zero a p.ne']

theorem size_range (W : Window q d k c) (s : ℝ) :
    ∀ᶠ j in atTop,0 < (q j:ℝ) ∧ 0 < (d j:ℝ) ∧ 0 < density s (q j) (k j) ∧ 0 < log (q j) ∧
      inclusion s (q j) (d j) (k j) ≤ 1/2 := by
  have r := (ratio W s).eventually_const_lt zero_lt_one
  have z := (log_weight W s 1 0).eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [W.size,W.index.eventually_ge_atTop 1,r,z,(log_top.comp W.index).eventually_gt_atTop (0:ℝ)]
    with j leq qp pos small lp
  have qr : (0:ℝ) < q j := by exact_mod_cast qp
  have dq : (q j:ℝ) ≤ d j := by exact_mod_cast leq
  have dp := qr.trans_le dq
  have pos' := (div_pos_iff_of_pos_right lp).mp pos
  simp only [pow_one,pow_zero,mul_one] at small
  exact ⟨qr,dp,pos',lp,(div_le_div_of_nonneg_left pos'.le qr dq).trans small.le⟩

#print axioms centered
#print axioms ratio
#print axioms log_weight
#print axioms size_range

end Green39QuotientCouponScales
