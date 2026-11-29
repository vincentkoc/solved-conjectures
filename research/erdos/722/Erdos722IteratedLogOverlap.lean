import Erdos722LogarithmicMomentRank
import Erdos722QuadraticOverlapScale

/-! # The logarithmic saving in the overlap cutoff on the full sequence of orders -/
namespace Erdos722.BlockRefinements
open Real Filter
open scoped Topology
noncomputable section

theorem log_div_tiltRank :
    Tendsto (fun d : ℕ => log (d:ℝ)/(tiltRank d:ℝ)) atTop (𝓝 (log 2)) := by
  have growth := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp tiltRank_grows
  have correction : Tendsto (fun d : ℕ => (5*log 2)/(tiltRank d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop growth
  have upper : Tendsto (fun d : ℕ => log 2+5*log 2/(tiltRank d:ℝ)) atTop (𝓝 (log 2)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=log 2)).add correction
  have bounds : ∀ᶠ d : ℕ in atTop,
      log 2≤log (d:ℝ)/(tiltRank d:ℝ) ∧
      log (d:ℝ)/(tiltRank d:ℝ)≤log 2+5*log 2/(tiltRank d:ℝ) := by
    filter_upwards [eventually_ge_atTop (32:ℕ)] with d hd
    obtain ⟨pos,lo,hi⟩ := tiltRank_bounds hd
    let k := tiltRank d
    have kp : 0<(k:ℝ) := by exact_mod_cast pos
    have dp : 0<(d:ℝ) := by exact_mod_cast (by omega : 0<d)
    have small : (2:ℝ)^(4+k)≤d := by rw [pow_add];exact_mod_cast lo
    have big : (d:ℝ)≤(2:ℝ)^(5+k) := by rw [pow_add];exact_mod_cast hi.le
    have l := log_le_log (by positivity) small
    have u := log_le_log dp big
    rw [log_pow] at l u
    push_cast at l u
    change log 2≤log (d:ℝ)/(k:ℝ) ∧ log (d:ℝ)/(k:ℝ)≤log 2+5*log 2/(k:ℝ)
    constructor
    · apply (le_div_iff₀ kp).mpr;linarith only [l,log_pos (by norm_num : (1:ℝ)<2)]
    · apply (div_le_iff₀ kp).mpr
      rw [add_mul,div_mul_cancel₀ _ kp.ne']
      linarith only [u]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper (bounds.mono fun _ h => h.1)
    (bounds.mono fun _ h => h.2)

theorem second_log_div_rank :
    Tendsto (fun d : ℕ => log (log ((16:ℝ)^d))/(tiltRank d:ℝ)) atTop (𝓝 (log 2)) := by
  have extra : Tendsto (fun d : ℕ => log (log 16)/(tiltRank d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp tiltRank_grows)
  have limit := log_div_tiltRank.add extra
  rw [add_zero] at limit
  apply limit.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have dp : (d:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have lp := (log_pos (by norm_num : (1:ℝ)<16)).ne'
  simp only [log_pow,log_mul dp lp,add_div]

/-- With v−1=16^d, the normalized cutoff converges to 1024. -/
theorem tilted_order_limit :
    Tendsto (fun d : ℕ => (16:ℝ)^d*tiltedOverlap d (tiltRank d) 1*
      log (log ((16:ℝ)^d))/log ((16:ℝ)^d)) atTop (𝓝 1024) := by
  have lp : 0<log 2 := log_pos (by norm_num)
  have l16 : log 16=4*log 2 := by rw [show (16:ℝ)=2^4 by norm_num,log_pow];norm_num
  have coeff : (4096/log 16)*log 2=1024 := by rw [l16];field_simp;norm_num
  have limit := (tendsto_const_nhds (x:=4096/log 16)).mul second_log_div_rank
  rw [coeff] at limit
  apply limit.congr'
  filter_upwards [eventually_ge_atTop (32:ℕ)] with d hd
  have kp : (tiltRank d:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (tiltRank_bounds hd).1
  have power : (1:ℝ)<16^d := one_lt_pow₀ (by norm_num) (by omega)
  have lv := (log_pos power).ne'
  have p16 : (16:ℝ)^d≠0 := (by positivity)
  simp only [tiltedOverlap,Nat.cast_one,quadratic_order_formula]
  field_simp

#print axioms log_div_tiltRank
#print axioms second_log_div_rank
#print axioms tilted_order_limit
end
end Erdos722.BlockRefinements
