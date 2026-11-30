import Green39CorrectedWidthWindow
import Green39LocalizedCoverTransport

/-! # Monotone comparison below the corrected interval scale -/

open Finset Filter Real Green39LocalizedCoverTransport Green39IndependentSliceProbability
open Green39LocalizedCouponExponent Green39ContainedSampleRooting Green39DirectedGapMarks
open scoped Topology Pointwise

namespace Green39IntervalReserveScale

noncomputable def cap (c : ℝ) (k : ℕ) : ℕ :=
  ⌈(k:ℝ)*(log k+log (log k)+c)⌉₊

theorem centered (k : ℕ → ℕ) (grow : Tendsto k atTop atTop) (c : ℝ) :
    Tendsto (fun u => (cap c (k u):ℝ)/k u-log (k u)-log (log (k u))) atTop (𝓝 c) := by
  have kt : Tendsto (fun u => (k u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have logs := Green39CouponWindowScale.log_top.comp grow
  have hi := (tendsto_const_nhds (x:=c)).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop kt)
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · filter_upwards [kt.eventually_gt_atTop 0] with u kp
    have h := Nat.le_ceil ((k u:ℝ)*(log (k u)+log (log (k u))+c))
    apply le_sub_iff_add_le.mpr (le_sub_iff_add_le.mpr ((le_div_iff₀ kp).mpr ?_))
    unfold cap
    linarith only [h]
  · filter_upwards [kt.eventually_gt_atTop 0,logs.eventually_ge_atTop 1,
      logs.eventually_ge_atTop (-c)] with u kp hl hc
    change 1 ≤ log (k u) at hl
    change -c ≤ log (k u) at hc
    have nn := log_nonneg hl
    have h := Nat.ceil_lt_add_one (mul_nonneg kp.le (show 0 ≤ log (k u)+log (log (k u))+c by linarith))
    apply sub_le_iff_le_add.mpr (sub_le_iff_le_add.mpr ((div_le_iff₀ kp).mpr ?_))
    have unit : 1/(k u:ℝ)*k u=1 := div_mul_cancel₀ _ kp.ne'
    unfold cap
    linarith only [h,unit]

theorem below (k m : ℕ → ℕ) (grow : Tendsto k atTop atTop)
    (deficit : Tendsto (fun u => (m u:ℝ)/k u-log (k u)-log (log (k u))) atTop atBot)
    (c : ℝ) : ∀ᶠ u in atTop, m u ≤ cap c (k u) := by
  have kt : Tendsto (fun u => (k u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  filter_upwards [kt.eventually_gt_atTop 0,deficit.eventually_le_atBot c] with u kp small
  have bound : (m u:ℝ)/k u ≤ log (k u)+log (log (k u))+c := by linarith only [small]
  have h := (div_le_iff₀ kp).mp bound
  have cast : (m u:ℝ) ≤ (cap c (k u):ℝ) := by
    unfold cap
    apply le_trans _ (Nat.le_ceil _)
    simpa only [mul_comm] using h
  exact_mod_cast cast

theorem growth : Tendsto intensity atBot atTop := by
  have h : Tendsto (fun c : ℝ => exp (-(c+1))) atBot atTop :=
    tendsto_exp_atTop.comp (((tendsto_const_nhds (x:=(-1:ℝ))).add_atTop tendsto_neg_atBot_atTop).congr (by intro c;ring))
  have pos : 0 < (1-exp (-1:ℝ))/2 := by
    have lt : exp (-1:ℝ)<1 := exp_lt_one_iff.mpr (by norm_num)
    linarith
  apply (h.atTop_mul_const pos).congr
  intro c
  unfold intensity
  rw [show -(c+2)=-(c+1)+(-1) by ring,exp_add]
  ring

theorem vanishing (p m : ℕ → ℕ) [∀ u, NeZero (p u)] (grow : Tendsto p atTop atTop) (B : ℕ)
    (deficit : Tendsto (fun u => (m u:ℝ)/(p u).sqrt-log ((p u).sqrt)-log (log ((p u).sqrt))) atTop atBot) :
    Tendsto (fun u => chance (movable (p:=p u) (m u) (B*(p u).sqrt)) (p u).sqrt) atTop (𝓝 0) := by
  let k := fun u => (p u).sqrt
  have kg := Green39AdaptiveAffineHoles.sqrt_top.comp grow
  have sql : ∀ᶠ u in atTop, (k u)^2 ≤ p u ∧ p u < (k u+1)^2 := Eventually.of_forall
    fun u => ⟨Nat.sqrt_le' _,Nat.lt_succ_sqrt' _⟩
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact Eventually.of_forall fun u => hr.trans_le (show 0 ≤ chance _ _ by unfold chance;positivity)
  · intro r hr
    have drop : Tendsto (fun c : ℝ => (B:ℝ)*log 2-intensity c/2) atBot atBot :=
      by
        simpa only [sub_eq_add_neg, Function.comp_apply] using (tendsto_const_nhds (x:=(B:ℝ)*log 2)).add_atBot
          (tendsto_neg_atTop_atBot.comp (growth.atTop_div_const (by norm_num : (0:ℝ)<2)))
    have kill := tendsto_exp_atBot.comp drop
    obtain ⟨c,hc⟩ := (kill.eventually_lt_const (half_pos hr)).exists
    have win := Green39CorrectedWidthWindow.at_window p k (fun u => cap c (k u)) kg sql (centered k kg c) B (half_pos hr)
    filter_upwards [below k m kg deficit c,win] with u fits bound
    have cmp := monotone (p:=p u) fits (le_refl (B*k u)) (k u)
    rw [probability (cap c (k u))] at cmp
    exact cmp.trans_lt (bound.trans_le (by dsimp at hc;linarith))

#print axioms centered
#print axioms below
#print axioms growth
#print axioms vanishing

end Green39IntervalReserveScale
