import Green39BinomialTemplateEntropy
import Green39TemplateBudgetScale
import Green39PrimeAffineThreshold

/-! # Entropy of the full fixed-size template slice at prime critical orders -/

open Real Filter Topology Green39CouponWindowScale Green39TemplateBudgetScale
open Green39AdaptiveAffineHoles Green39PrimeAffineThreshold

namespace Green39AllTemplateEntropy

noncomputable def normalizer (k : ℕ) : ℝ := (k:ℝ)*(log k)^2

private theorem rate (c a : ℝ) : Tendsto (fun k : ℕ =>
    (budget c k:ℝ)*(log k-log ((budget c k:ℝ)/k)+a)/normalizer k) atTop (𝓝 1) := by
  have sm := tendsto_const_nhds.div_atTop (a:=a) log_top
  have rhs := ((tendsto_const_nhds (x:=(1:ℝ))).sub (log_relative c)).add sm
  have g := (relative c).mul rhs
  simp only [sub_zero,add_zero,mul_one] at g
  apply g.congr'
  filter_upwards [range_budget c,log_top.eventually_gt_atTop (0:ℝ)] with k ⟨kp,_,_⟩ lg
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  change (budget c k:ℝ)/(k*log k)*(1-log ((budget c k:ℝ)/k)/log k+a/log k)=_
  unfold normalizer;field_simp

private theorem finite {k m p : ℕ} (kp : 0<k) (mp : 0 < m) (big : k^2≤p)
    (small : p≤2*k^2) (half : 2*m≤k^2) :
    (m:ℝ)*(log k-log ((m:ℝ)/k)-log 2) ≤ log (p.choose m) ∧
    log (p.choose m) ≤ (m:ℝ)*(log k-log ((m:ℝ)/k)+(1+log 2)) := by
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have mr : 0<(m:ℝ) := by exact_mod_cast mp
  have h : m≤p := by omega
  have lo : (k:ℝ)^2/2 ≤ ((p+1-m:ℕ):ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact_mod_cast (show k^2≤(p+1-m)*2 by omega)
  have hi : (p:ℝ)≤2*(k:ℝ)^2 := by exact_mod_cast small
  have kl := Real.log_le_log (show 0<((k:ℝ)^2/2)/m by positivity) (div_le_div_of_nonneg_right lo mr.le)
  have ku := Real.log_le_log (show 0<(p:ℝ)/(m:ℝ) by
    exact div_pos (mr.trans_le (by exact_mod_cast h)) mr) (div_le_div_of_nonneg_right hi mr.le)
  have two : (2:ℝ)≠0 := by norm_num
  rw [log_div (by positivity : (k:ℝ)^2/2 ≠ 0) mr.ne', log_div (pow_ne_zero _ kr.ne') two,log_pow] at kl
  rw [log_div (by positivity : 2*(k:ℝ)^2 ≠ 0) mr.ne',log_mul two (pow_ne_zero _ kr.ne'),log_pow] at ku
  rw [log_div mr.ne' kr.ne']
  refine ⟨(mul_le_mul_of_nonneg_left (by linarith only [kl]) mr.le).trans
    (Green39BinomialTemplateEntropy.lower mp h),?_⟩
  exact (Green39BinomialTemplateEntropy.upper mp h).trans
    (mul_le_mul_of_nonneg_left (by linarith only [ku]) mr.le)

theorem total (c : ℝ) : Tendsto (fun p : Prime => let k := p.val.sqrt
    log (p.val.choose (budget c k))/normalizer k) atTop (𝓝 1) := by
  let K := fun p : Prime => p.val.sqrt
  have kt : Tendsto K atTop atTop := sqrt_top.comp prime_order_top
  have lo := (rate c (-log 2)).comp kt
  have hi := (rate c (1+log 2)).comp kt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  all_goals
    filter_upwards [kt.eventually (range_budget c),kt.eventually_ge_atTop (4:ℕ)] with p ⟨kp,bk,hf⟩ four
    have sq : (K p)^2≤p.val := Nat.sqrt_le' _
    have ps := Nat.lt_succ_sqrt' p.val
    change p.val<(K p+1)^2 at ps
    have top : p.val≤2*(K p)^2 := by nlinarith only [ps,four,Nat.mul_le_mul_right (K p) four]
    have bd := finite kp (kp.trans_le bk) sq top hf
    have nn : 0≤normalizer (K p) := by unfold normalizer; positivity
  · simpa only [Function.comp_apply,sub_eq_add_neg] using div_le_div_of_nonneg_right bd.1 nn
  · exact div_le_div_of_nonneg_right bd.2 nn

#print axioms total

end Green39AllTemplateEntropy
