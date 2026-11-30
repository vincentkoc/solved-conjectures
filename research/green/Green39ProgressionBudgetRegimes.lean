import Green39PrimeGapIntensity

/-! # The logarithmic and log-log regimes for the intensity of long gaps -/

open Filter Topology Real Green39DirectionScale Green39GapWindowScale Green39PrimeGapIntensity
open Green39CouponWindowScale Green39PrimeAffineThreshold

namespace Green39ProgressionBudgetRegimes

noncomputable def level (γ c : ℝ) (k : ℕ) : ℝ := log k-γ*log (log k)+c

theorem ratio (γ c : ℝ) :
    Tendsto (fun k : ℕ => level γ c k/log k) atTop (𝓝 1) := by
  have low := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_top
  have sm := tendsto_const_nhds.div_atTop (a:=c) log_top
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub (low.const_mul γ)).add sm
  simp only [mul_zero,sub_zero,add_zero] at h
  apply h.congr'
  filter_upwards [log_top.eventually_gt_atTop (0:ℝ)] with k pos
  change 1-γ*(log (log k)/log k)+c/log k=_;dsimp [level];field_simp

theorem growing (γ c : ℝ) : Tendsto (level γ c) atTop atTop := by
  have h := (ratio γ c).pos_mul_atTop zero_lt_one log_top
  apply h.congr'
  filter_upwards [log_top.eventually_gt_atTop (0:ℝ)] with k pos
  exact div_mul_cancel₀ _ pos.ne'

theorem intensity_ratio (γ c z : ℝ) : Tendsto (fun p : Prime =>
    intensity (level γ c) z p/(log (K p))^γ) atTop (𝓝 (exp (-c))) := by
  have h := (relative (growing γ c) (ratio γ c) z).mul_const (exp (-c))
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [sample_top.eventually (log_top.eventually_gt_atTop (0:ℝ)),sample_top.eventually_ge_atTop (1:ℕ)]
    with p pos k1
  let k := K p
  change 0<log k at pos
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k from k1)
  have eq : (k:ℝ)*exp (-level γ c k)=(log k)^γ*exp (-c) := by
    unfold level
    rw [show -(log k-γ*log (log k)+c) = -log k+(log (log k)*γ)+(-c) by ring,
      exp_add,exp_add,exp_neg (log k),exp_log kp,rpow_def_of_pos pos];field_simp
  change intensity (level γ c) z p/((k:ℝ)*exp (-level γ c k))*exp (-c)=_
  change intensity (level γ c) z p/((k:ℝ)*exp (-level γ c k))*exp (-c)=intensity (level γ c) z p/(log k)^γ
  rw [eq];field_simp [ne_of_gt (rpow_pos_of_pos pos γ)]

theorem fixed (c z : ℝ) :
    Tendsto (intensity (level 0 c) z) atTop (𝓝 (exp (-c))) := by simpa using intensity_ratio 0 c z

theorem sublog {γ : ℝ} (lt : γ<1) (c z : ℝ) :
    Tendsto (fun p : Prime => intensity (level γ c) z p/log (K p)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr lt)).comp (log_top.comp sample_top)
  have prod := (intensity_ratio γ c z).mul h
  simp only [mul_zero] at prod
  apply prod.congr'
  filter_upwards [sample_top.eventually (log_top.eventually_gt_atTop (0:ℝ))] with p pos
  change intensity _ _ p/(log (K p))^γ*(log (K p))^(-(1-γ))=_
  rw [show -(1-γ)=γ-1 by ring,rpow_sub_one pos.ne']
  field_simp [ne_of_gt (rpow_pos_of_pos pos γ)]

theorem budget (γ c : ℝ) : ∀ᶠ k : ℕ in atTop,
    length (level γ c) k≤cutoff k*k ∧ length (level γ c) k<k^2 := by
  have q := (ratio γ c).mul log_small
  simp only [mul_zero] at q
  have e := q.eventually_lt_const (by norm_num : (0:ℝ)<1)
  filter_upwards [e,(growing γ c).eventually_ge_atTop (0:ℝ),log_top.eventually_gt_atTop (0:ℝ),
    top.eventually_ge_atTop (2:ℕ)] with k h lp lg j2
  have jpos : 0<(cutoff k:ℝ) := by exact_mod_cast (show 0<cutoff k by omega)
  have J8 := (bounds k).1
  have jk : cutoff k<k := by
    have higher := Nat.pow_le_pow_right (by omega : 0<cutoff k) (by decide : 2≤8)
    nlinarith only [Nat.mul_le_mul_right (cutoff k) j2,higher,J8,j2]
  change level γ c k/log k*(log k/cutoff k)<1 at h
  have eq : level γ c k/log k*(log k/cutoff k)=level γ c k/cutoff k := by field_simp
  rw [eq] at h
  have hl := (div_lt_one jpos).mp h
  have B := Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) lp)
  have b : length (level γ c) k≤cutoff k*k := by
    exact_mod_cast (show (⌊(k:ℝ)*level γ c k⌋₊:ℝ)≤(cutoff k:ℝ)*k by
      rw [mul_comm (cutoff k:ℝ)];exact B.trans (mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg k)))
  refine ⟨b,b.trans_lt ?_⟩
  simpa only [pow_two] using Nat.mul_lt_mul_of_pos_right jk (by omega : 0<k)

#print axioms fixed
#print axioms sublog
#print axioms budget

end Green39ProgressionBudgetRegimes
