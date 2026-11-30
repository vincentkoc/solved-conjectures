import Green39PrivateBinBudget
import Green39LocalWidthNormalization

/-! # Exponential cost of a sample-adaptive subcover -/

open Filter Real Finset Green39DirectedGapMarks Green39PackedDeletionRate
open Green39ContainedSampleRooting Green39IndependentSliceProbability
open scoped Topology

namespace Green39SparseCatalogueLower

theorem damping (y : ℝ) (hy : 0 ≤ y) :
    (1+exp (-y))/2 ≤ exp (-(y/(2*(1+y)))) := by
  have pos : 0 < 1+y := by linarith
  have inv : exp (-y) ≤ 1/(1+y) := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le pos (by simpa only [add_comm] using add_one_le_exp y)
  refine le_trans ?_ (add_one_le_exp _)
  have id : (1+1/(1+y))/2 = -(y/(2*(1+y)))+1 := by field_simp;ring
  linarith only [id,inv]

theorem finite {p k m : ℕ} [NeZero p] (large : 2 ≤ k) (fit : k ≤ p) (short : m < p)
    (room : 2*(m+k-1) ≤ p-k) (B : ℕ) (nn : 0 ≤ cost k (p-k) (m+k-1) k) :
    chance (within (progression (1:ZMod p) m) (B*k)) k ≤
      exp ((B:ℝ)*log 2-((m/k:ℕ):ℝ)*cost k (p-k) (m+k-1) k/(2*(1+cost k (p-k) (m+k-1) k))) := by
  let y := cost k (p-k) (m+k-1) k
  have h := Green39PrivateBinBudget.bound large fit short (by omega : 0 < k) room B (x:=1) (by norm_num)
  change _ ≤ (1+1:ℝ)^B*((1+1*exp (-y))/(1+1))^(m/k) at h
  norm_num only [one_add_one_eq_two,one_mul] at h
  refine h.trans <| (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (damping y nn) (m/k))
    (by positivity : 0 ≤ (2:ℝ)^B)).trans_eq ?_
  rw [←exp_nat_mul,←show exp (B*log 2)=(2:ℝ)^B by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)],←exp_add]
  congr 1
  change _ = (B:ℝ)*log 2-((m/k:ℕ):ℝ)*y/(2*(1+y))
  ring

theorem quotient_error (k m : ℕ → ℕ) (grow : Tendsto k atTop atTop) :
    Tendsto (fun u => ((m u:ℝ)/k u-((m u/k u:ℕ):ℝ))/log (k u)) atTop (𝓝 0) := by
  have logs := Green39CouponWindowScale.log_top.comp grow
  apply squeeze_zero' _ _ ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop logs)
  · filter_upwards [grow.eventually_ge_atTop 1,logs.eventually_gt_atTop 0] with u hk hl
    have kp : 0 < (k u:ℝ) := by exact_mod_cast (show 0 < k u by omega)
    apply div_nonneg (sub_nonneg.mpr ((le_div_iff₀ kp).mpr ?_)) hl.le
    exact_mod_cast Nat.div_mul_le_self (m u) (k u)
  · filter_upwards [grow.eventually_ge_atTop 1,logs.eventually_gt_atTop 0] with u hk hl
    have kp : 0 < (k u:ℝ) := by exact_mod_cast (show 0 < k u by omega)
    apply div_le_div_of_nonneg_right _ hl.le
    apply sub_le_iff_le_add.mpr ((div_le_iff₀ kp).mpr ?_)
    have eq := Nat.div_add_mod (m u) (k u)
    have rm := Nat.mod_lt (m u) (show 0 < k u by omega)
    have total : m u ≤ k u+(m u/k u)*k u := by simpa only [Nat.mul_comm (k u)] using
      (show m u ≤ k u+k u*(m u/k u) by omega)
    push_cast
    nlinarith only [(show (m u:ℝ) ≤ k u+((m u/k u:ℕ):ℝ)*k u by exact_mod_cast total)]

#print axioms damping
#print axioms finite
#print axioms quotient_error

end Green39SparseCatalogueLower
