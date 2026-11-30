import Green39AdaptiveProgressionThreshold

/-! # Prime square-root parameters for the unrestricted interval obstruction -/

open Filter Topology Real Green39PrimeAffineThreshold Green39PrimeGapIntensity
open Green39DirectionScale Green39GapWindowScale Green39PrimeDirectionTails Green39ProgressionBudgetRegimes

namespace Green39ErosionPrimeWindow

theorem logarithms : Tendsto (fun p : Prime => log p.val/log (K p)) atTop (𝓝 2) := by
  have h := (continuousAt_log one_ne_zero).tendsto.comp modulus_ratio
  have go := (tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp sample_top))
  have small := h.div_atTop go
  have add := small.add_const 2
  simp only [zero_add] at add
  apply add.congr'
  filter_upwards [sample_top.eventually_ge_atTop (2:ℕ),go.eventually_gt_atTop (0:ℝ)] with p k2 lg
  have kp : 0 < (K p:ℝ) := by exact_mod_cast (show 0 < K p by omega)
  have pin : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  change log ((p.val:ℝ)/(K p:ℝ)^2)/log (K p)+2=log p.val/log (K p)
  rw [log_div pin.ne' (pow_ne_zero _ kp.ne'),log_pow]
  change 0<log (K p:ℝ) at lg
  field_simp [lg.ne'];ring

theorem parameters {c : ℝ} (low : c< -log 384) :
    ∀ᶠ p : Prime in atTop, 0 < K p ∧ 2 ≤ J p ∧ 2*width 1 c p ≤ p.val ∧
      0 < density 1 (K p) ∧ 0 < 1-density 1 (K p) ∧
      1/2 ≤ density 1 (K p)*((K p-1:ℕ):ℝ) ∧ 192*log p.val ≤ r 1 c 1 p := by
  have slope : Tendsto (fun p : Prime => r 1 c 1 p/log (K p)) atTop (𝓝 (exp (-c))) := by
    simpa only [r,rpow_one] using intensity_ratio 1 c 1
  have beyond : (384:ℝ) < exp (-c) := by
    have h := exp_lt_exp.mpr (by linarith only [low] : log 384< -c)
    rwa [exp_log (by norm_num : (0:ℝ) < 384)] at h
  obtain ⟨mid,hm,mt⟩ := exists_between beyond
  have lower := slope.eventually_const_lt mt
  have upper := (logarithms.const_mul 192).eventually_lt_const (show (192:ℝ)*2 < mid by linarith only [hm])
  have comp := upper.and lower
  have tiny := (density_top 1).comp sample_top
  have go := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp sample_top)
  filter_upwards [sample_top.eventually_ge_atTop (2:ℕ),admissible (γ:=1) le_rfl c 1,
    comp,tiny.eventually_lt_const (by norm_num : (0:ℝ) < 1),go.eventually_gt_atTop (0:ℝ)] with p k2 win pair slim lg
  have lr := pair.1.trans pair.2
  obtain ⟨j2,mk,_,_⟩ := win
  have kp : 0 < K p := by omega
  have kr : 0 < (K p:ℝ) := by exact_mod_cast kp
  have jr : 0 < (J p:ℝ) := by exact_mod_cast (show 0 < J p by omega)
  have j8 : (J p)^8 ≤ K p := (bounds (K p)).1
  have jmax := Nat.pow_le_pow_right (by omega : 0 < J p) (by decide : 2 ≤ 8)
  have jk : 2*J p ≤ K p := by nlinarith only [j2,jmax,j8,Nat.mul_le_mul_right (J p) j2]
  have room : 2*width 1 c p ≤ p.val := by
    calc
      _ ≤ 2*(J p*K p) := Nat.mul_le_mul_left 2 mk
      _ = (2*J p)*K p := (Nat.mul_assoc ..).symm
      _ ≤ K p*K p := Nat.mul_le_mul_right _ jk
      _ ≤ _ := by simpa [K,pow_two] using Nat.sqrt_le' p.val
  have s : 0 < density 1 (K p) := by dsimp [density,J] at jr ⊢;positivity
  refine ⟨kp,j2,room,s,sub_pos.mpr slim,?_,?_⟩
  · have kge : (2:ℝ) ≤ K p := by exact_mod_cast k2
    have adj : (1:ℝ) ≤ 1+1/(J p:ℝ) := le_add_of_nonneg_right (by positivity)
    have one : 1 ≤ K p := by omega
    change (1:ℝ)/2 ≤ (1+1/(J p:ℝ))/(K p:ℝ)*((K p-1:ℕ):ℝ)
    rw [Nat.cast_sub one,Nat.cast_one,div_mul_eq_mul_div]
    apply (le_div_iff₀ kr).mpr
    nlinarith only [kge,mul_le_mul_of_nonneg_right adj (by linarith only [kge] : 0 ≤ (K p:ℝ)-1)]
  · change 192*(log (p.val:ℝ)/log (K p)) < r 1 c 1 p/log (K p) at lr
    rw [←mul_div_assoc] at lr
    exact ((div_lt_div_iff_of_pos_right lg).mp lr).le

#print axioms logarithms
#print axioms parameters

end Green39ErosionPrimeWindow
