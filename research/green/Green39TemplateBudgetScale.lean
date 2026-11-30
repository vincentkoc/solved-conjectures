import Green39PrimeWindowScales

/-! # Rounding and logarithmic scales for counting prime-window templates -/

open Real Filter Topology Green39CouponWindowScale

namespace Green39TemplateBudgetScale

noncomputable def budget (c : ℝ) (k : ℕ) : ℕ := ⌊(k:ℝ)*(log k+c)⌋₊

theorem mono {a b : ℝ} (h : a≤b) (k : ℕ) : budget a k ≤ budget b k :=
  Nat.floor_le_floor (mul_le_mul_of_nonneg_left (by linarith : log k+a≤log k+b) (Nat.cast_nonneg k))

theorem range_budget (c : ℝ) : ∀ᶠ k : ℕ in atTop,
    0<k ∧ k≤budget c k ∧ 2*budget c k≤k^2 := by
  have sm := (Green39PrimeWindowScales.depleted c).eventually_lt_const (by norm_num : (0:ℝ)<1/2)
  filter_upwards [sm,log_top.eventually_ge_atTop (1-c),eventually_ge_atTop (1:ℕ)] with k tiny lg one
  have kr : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have lev : 1≤log k+c := by linarith
  refine ⟨by omega,Nat.le_floor (by simpa using mul_le_mul_of_nonneg_left lev kr.le),?_⟩
  have h := (div_lt_iff₀ kr).mp tiny
  change 1+(log k+c)<1/2*k at h
  have low := Nat.floor_le (mul_nonneg kr.le (zero_le_one.trans lev))
  change (budget c k:ℝ) ≤ (k:ℝ)*(log k+c) at low
  exact_mod_cast (show 2*(budget c k:ℝ)≤(k:ℝ)^2 by nlinarith only [low,mul_le_mul_of_nonneg_left h.le kr.le,kr.le])

theorem centered (c : ℝ) : Tendsto (fun k : ℕ => (budget c k:ℝ)/k-log k) atTop (𝓝 c) := by
  have v := (tendsto_const_nhds.div_atTop (a:=(1:ℝ)) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have lo : Tendsto (fun k : ℕ => c-1/(k:ℝ)) atTop (𝓝 c) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub v
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds _ _
  · filter_upwards [range_budget c] with k ⟨kp,_,_⟩
    have kr : 0<(k:ℝ) := by exact_mod_cast kp
    have h := Nat.lt_floor_add_one ((k:ℝ)*(log k+c))
    change c-1/(k:ℝ) ≤ (budget c k:ℝ)/k-log k
    apply le_of_mul_le_mul_right _ kr
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ kr.ne',div_mul_cancel₀ _ kr.ne']
    dsimp [budget];linarith only [h]
  · filter_upwards [range_budget c,log_top.eventually_ge_atTop (-c)] with k ⟨kp,_,_⟩ lg
    have kr : 0<(k:ℝ) := by exact_mod_cast kp
    have h := Nat.floor_le (mul_nonneg kr.le (show 0≤log k+c by linarith))
    change (budget c k:ℝ)/k-log k≤c
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ kr).mpr
    dsimp [budget];linarith only [h]

theorem relative (c : ℝ) : Tendsto (fun k : ℕ => (budget c k:ℝ)/(k*log k)) atTop (𝓝 1) := by
  have v := (centered c).div_atTop log_top
  have h := v.add_const 1
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [log_top.eventually_gt_atTop (0:ℝ)] with k lg
  change ((budget c k:ℝ)/k-log k)/log k+1=_
  field_simp [lg.ne'];ring

theorem difference {a b : ℝ} (h : a≤b) :
    Tendsto (fun k : ℕ => ((budget b k-budget a k:ℕ):ℝ)/k) atTop (𝓝 (b-a)) := by
  have v := (centered b).sub (centered a)
  apply v.congr
  intro k
  rw [Nat.cast_sub (mono h k)]
  ring

theorem log_relative (c : ℝ) :
    Tendsto (fun k : ℕ => log ((budget c k:ℝ)/k)/log k) atTop (𝓝 0) := by
  have rat := relative c
  have L := (Real.continuousAt_log one_ne_zero).tendsto.comp rat
  have van := L.div_atTop log_top
  have lg := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_top
  have sum := van.add lg
  simp only [add_zero] at sum
  apply sum.congr'
  filter_upwards [range_budget c,log_top.eventually_gt_atTop (0:ℝ)] with k ⟨kp,bk,_⟩ pos
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have bp : 0<(budget c k:ℝ) := by exact_mod_cast kp.trans_le bk
  change log ((budget c k:ℝ)/(k*log k))/log k+log (log k)/log k = _
  rw [log_div bp.ne' (mul_pos kr pos).ne', log_mul kr.ne' pos.ne', log_div bp.ne' kr.ne']
  ring

#print axioms centered
#print axioms log_relative

end Green39TemplateBudgetScale
