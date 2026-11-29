import ThetaPrefixCylinderMoment

/-! Uniform grid error at a fixed positive multiple of the logarithm of the denominator. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaLogarithmicDepthBudget
open ThetaPrefixCylinderMoment

def Admissible (c : ℝ) : Prop := 0 < c ∧ c*log factor < 1/4
def scale (c : ℝ) (p : ℕ) : ℕ := ⌊c*log p⌋₊
def gap (p t : ℕ) : ℝ := 1/(2*(p : ℝ)) + (2/(p : ℝ))^(1/4 : ℝ)*factor^t
def error (c : ℝ) (p : ℕ) : ℝ := (scale c p : ℝ)*gap p (scale c p)

theorem some_scale : Admissible (1/(8*log factor)) := by
  have h := log_pos (show 1 < factor by linarith [factor_ge])
  exact ⟨by positivity,by field_simp; linarith⟩

theorem log_top : Tendsto (fun p : ℕ => log p) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
theorem scale_top {c : ℝ} (hc : 0 < c) : Tendsto (scale c) atTop atTop :=
  tendsto_nat_floor_atTop.comp (log_top.const_mul_atTop hc)

lemma log_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ => log (scale c p) - log (log p)) atTop (𝓝 (log c)) := by
  have ratio : Tendsto (fun p : ℕ => (scale c p : ℝ)/(c*log p)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp (log_top.const_mul_atTop hc)
  have lr := (continuousAt_log one_ne_zero).tendsto.comp ratio
  rw [log_one] at lr
  have h := lr.add_const (log c)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [(scale_top hc).eventually_gt_atTop 0,log_top.eventually_gt_atTop 0] with p hp hl
  change log ((scale c p : ℝ)/(c*log p))+log c = _
  rw [log_div (by exact_mod_cast hp.ne' : (scale c p : ℝ) ≠ 0) (mul_pos hc hl).ne',
    log_mul hc.ne' hl.ne']
  ring

private lemma decay {d : ℝ} (hd : 0 < d) :
    Tendsto (fun u : ℝ => u/exp (d*u)) atTop (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ => d*u) atTop atTop := tendsto_id.const_mul_atTop hd
  have h := ((isLittleO_pow_exp_atTop (n := 1)).tendsto_div_nhds_zero.comp ht).div_const d
  rw [zero_div] at h
  apply h.congr
  intro u
  change (d*u)^1/exp (d*u)/d = _
  field_simp

private lemma cell_rate {c : ℝ} (hc : Admissible c) {p : ℕ} (hp : 1 < p) :
    (2/(p : ℝ))^(1/4 : ℝ)*factor^(scale c p) ≤
      (2 : ℝ)^(1/4 : ℝ)/exp ((1/4-c*log factor)*log p) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have lf := log_pos (show 1 < factor by linarith [factor_ge])
  have hfloor : (scale c p : ℝ) ≤ c*log p := Nat.floor_le (mul_pos hc.1 (log_pos hp')).le
  have hfac : factor^(scale c p) ≤ exp ((c*log p)*log factor) := by
    calc
      _ = (exp (log factor))^(scale c p) := by rw [exp_log (show 0 < factor by linarith [factor_ge])]
      _ ≤ _ := by
        rw [← exp_nat_mul,exp_le_exp]
        exact mul_le_mul_of_nonneg_right hfloor lf.le
  have hpos := zero_lt_one.trans hp'
  apply (mul_le_mul_of_nonneg_left hfac (show 0 ≤ (2/(p : ℝ))^(1/4 : ℝ) by positivity)).trans_eq
  rw [Real.div_rpow (by norm_num) hpos.le,Real.rpow_def_of_pos hpos]
  rw [div_eq_mul_inv,← exp_neg]
  rw [mul_assoc,← exp_add]
  conv_rhs => rw [div_eq_mul_inv,← exp_neg]
  congr 2
  ring

theorem vanishes {c : ℝ} (hc : Admissible c) : Tendsto (error c) atTop (𝓝 0) := by
  have h₁ := (decay (by norm_num : (0 : ℝ) < 1)).const_mul (c/2)
  have h₂ := (decay (sub_pos.mpr hc.2)).const_mul (c*(2 : ℝ)^(1/4 : ℝ))
  have h := (h₁.add h₂).comp log_top
  simp only [mul_zero,add_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun p => by
    unfold error gap
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity)
      (mul_nonneg (by positivity) (pow_nonneg (by linarith [factor_ge]) _)))) _ h
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with p hp
  have hp' : (1 : ℝ)<p := by exact_mod_cast hp
  have ht : (scale c p : ℝ) ≤ c*log p := Nat.floor_le (mul_pos hc.1 (log_pos hp')).le
  have hh := mul_le_mul ht (add_le_add (le_refl (1/(2*(p : ℝ)))) (cell_rate hc hp))
    (show 0 ≤ gap p (scale c p) by unfold gap; positivity [show 0 ≤ factor by linarith [factor_ge]])
    (mul_pos hc.1 (log_pos hp')).le
  apply hh.trans_eq
  simp only [Function.comp_apply,one_mul,exp_log (zero_lt_one.trans hp')]
  ring

theorem eligible {c : ℝ} (hc : 0 < c) : ∀ᶠ p : ℕ in atTop, scale c p * scale c p ≤ p := by
  have ht := ((isLittleO_pow_exp_atTop (n := 2)).tendsto_div_nhds_zero.const_mul (c^2)).comp log_top
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (by norm_num : (0 : ℝ)<1),eventually_gt_atTop (1 : ℕ)] with p hh hp
  have hp' : (1 : ℝ)<p := by exact_mod_cast hp
  have hf : (scale c p : ℝ) ≤ c*log p := Nat.floor_le (mul_pos hc (log_pos hp')).le
  change c^2*((log (p : ℝ))^2/exp (log p)) < 1 at hh
  rw [exp_log (zero_lt_one.trans hp'),← mul_div_assoc,div_lt_one (zero_lt_one.trans hp')] at hh
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (scale c p)) hf 2
  have he : (scale c p : ℝ)*(scale c p : ℝ) ≤ p := by linarith only [hs,hh]
  exact_mod_cast he

#print axioms eligible
#print axioms some_scale
#print axioms vanishes
#print axioms log_scale
end Arxiv.«2501.03234».ThetaLogarithmicDepthBudget
