import Mathlib

/-! Choice of the number and size of the factors in the shifting prime sieve. -/

namespace CunninghamChain.CyclicSieve

open Filter Real Topology

noncomputable def sites (B t : ℝ) : ℕ := ⌊t^B⌋₊
noncomputable def radius (B t : ℝ) : ℕ := 16*(sites B t)^2
noncomputable def depth (B t : ℝ) : ℕ := ⌊t/(2*log (radius B t))⌋₊

theorem sites_atTop {B : ℝ} (hB : 0 < B) : Tendsto (sites B) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hB)

private lemma log_budget (a b : ℝ) {c : ℝ} (pos : 0 < c) :
    ∀ᶠ t : ℝ in atTop, a+b*log t ≤ c*t := by
  have hl : Tendsto (fun t : ℝ => log t/t) atTop (𝓝 0) := isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have ha : Tendsto (fun t : ℝ => a/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have sum := ha.add (hl.const_mul b)
  simp only [mul_zero,add_zero] at sum
  filter_upwards [sum.eventually (gt_mem_nhds pos),eventually_gt_atTop 0] with t h ht
  apply (div_le_iff₀ ht).mp
  simpa only [Pi.add_apply,Pi.mul_apply,add_div,mul_div_assoc] using h.le

theorem radius_bounds {B : ℝ} (pos : 0<B) :
    ∀ᶠ t : ℝ in atTop, 1<t ∧ 0 < log (radius B t) ∧
      t^B/2 ≤ sites B t ∧ (sites B t:ℝ) ≤ t^B ∧
      log (radius B t) ≤ log 16 + 2*B*log t := by
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop pos).eventually_ge_atTop 2,
    (sites_atTop pos).eventually_ge_atTop 1] with t ht big one
  have tp : 0 < t := by linarith
  have kp : 0 < (sites B t:ℝ) := by exact_mod_cast (by omega : 0<sites B t)
  have upper : (sites B t:ℝ) ≤ t^B := Nat.floor_le (rpow_nonneg tp.le B)
  have low := Nat.lt_floor_add_one (t^B)
  change t^B < (sites B t:ℝ)+1 at low
  have logk := log_le_log kp upper
  rw [log_rpow tp] at logk
  have zf : (radius B t:ℝ) = 16*(sites B t:ℝ)^2 := by simp [radius]
  refine ⟨ht,log_pos (by rw [zf]; nlinarith [show (1:ℝ) ≤ sites B t by exact_mod_cast one]),
    by linarith,upper,?_⟩
  rw [zf,log_mul (by norm_num) (pow_ne_zero _ kp.ne'),log_pow]
  norm_num only [Nat.cast_ofNat]
  nlinarith only [logk]

theorem depth_atTop {B : ℝ} (pos : 0<B) : Tendsto (depth B) atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [radius_bounds pos,log_budget (2*R*log 16) (4*R*B) (by norm_num : (0:ℝ)<1)]
    with t h budget
  apply Nat.le_floor
  apply (le_div_iff₀ (mul_pos (by norm_num) h.2.1)).mpr
  have hle := mul_le_mul_of_nonneg_left h.2.2.2.2 (by positivity : 0≤2*(R:ℝ))
  nlinarith only [hle,budget]

end CunninghamChain.CyclicSieve

#print axioms CunninghamChain.CyclicSieve.sites_atTop
#print axioms CunninghamChain.CyclicSieve.radius_bounds
#print axioms CunninghamChain.CyclicSieve.depth_atTop
