import Green51ShearErasureEntropyVolume

/-! # Entropy rate of the ball of erased shear coordinates -/

open scoped Pointwise

open Finset Filter Real
open scoped Topology

namespace Green51ShearErasureCodes

theorem log_volume_bounds {n d : ℕ} (positive : 0<d) (room : d<n) (half : d≤n/2) :
    (n:ℝ)*binEntropy ((d:ℝ)/n)-log ((n:ℝ)+1)≤log (volume n d) ∧
    log (volume n d)≤(n:ℝ)*binEntropy ((d:ℝ)/n)+log ((n:ℝ)+1) := by
  have pv : 0<(volume n d:ℝ) := by
    exact_mod_cast (Nat.choose_pos room.le).trans_le (volume_sandwich half).1
  have pn : 0<(n:ℝ)+1 := by positivity
  have pd : 0<(d:ℝ) := by exact_mod_cast positive
  have pg : 0<((n-d:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt room
  have pn' : 0<(n:ℝ) := pd.trans (by exact_mod_cast room)
  have pt : 0<tilt n d := by unfold tilt; positivity
  have ⟨lower,upper⟩ := tilted_volume positive room half
  have one := log_le_log pt lower
  have two := log_le_log pv upper
  rw [log_mul pn.ne' pv.ne',tilt_entropy positive room] at one
  rw [log_mul pn.ne' pt.ne',tilt_entropy positive room] at two
  constructor <;> linarith

theorem log_successor_rate {n : ℕ → ℕ} (grow : Tendsto n atTop atTop) :
    Tendsto (fun i => log ((n i:ℝ)+1)/n i) atTop (𝓝 0) := by
  have gn : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have raw : Tendsto (fun i => log (n i:ℝ)/n i) atTop (𝓝 0) := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp gn
  have inv := gn.inv_tendsto_atTop
  have upper : Tendsto (fun i => log 2*(n i:ℝ)⁻¹+log (n i:ℝ)/n i) atTop (𝓝 0) := by simpa using (inv.const_mul (log 2)).add raw
  apply squeeze_zero' _ _ upper
  · filter_upwards [gn.eventually_ge_atTop 1] with i h
    exact div_nonneg (log_nonneg (by linarith : 1≤(n i:ℝ)+1)) (by positivity)
  · filter_upwards [gn.eventually_ge_atTop 1] with i h
    have pos : 0<(n i:ℝ) := by linarith
    have ub := log_le_log (by positivity : 0<(n i:ℝ)+1) (by linarith : (n i:ℝ)+1≤2*(n i:ℝ))
    rw [log_mul (by norm_num : (2:ℝ)≠0) pos.ne'] at ub
    calc
      _ ≤ (log 2+log (n i:ℝ))/n i := div_le_div_of_nonneg_right ub pos.le
      _ = _ := by rw [add_div,div_eq_mul_inv (log 2)]

theorem entropy_rate (n d : ℕ → ℕ) {δ : ℝ} (grow : Tendsto n atTop atTop)
    (interior : ∀ᶠ i in atTop,0<d i ∧ d i<n i ∧ d i≤n i/2)
    (fraction : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 δ)) :
    Tendsto (fun i => log (volume (n i) (d i))/(n i:ℝ)) atTop (𝓝 (binEntropy δ)) := by
  have H := binEntropy_continuous.continuousAt.tendsto.comp fraction
  have slip := log_successor_rate grow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun i => binEntropy ((d i:ℝ)/n i)-log ((n i:ℝ)+1)/n i)
    (h:=fun i => binEntropy ((d i:ℝ)/n i)+log ((n i:ℝ)+1)/n i)
  · simpa only [sub_zero,Function.comp_def] using H.sub slip
  · simpa only [add_zero,Function.comp_def] using H.add slip
  · filter_upwards [interior] with i cond
    have pos : 0<(n i:ℝ) := by exact_mod_cast cond.1.trans cond.2.1
    have h := (log_volume_bounds cond.1 cond.2.1 cond.2.2).1
    rw [le_div_iff₀ pos,sub_mul,div_mul_cancel₀ _ pos.ne',mul_comm (binEntropy _)]
    exact h
  · filter_upwards [interior] with i cond
    have pos : 0<(n i:ℝ) := by exact_mod_cast cond.1.trans cond.2.1
    have h := (log_volume_bounds cond.1 cond.2.1 cond.2.2).2
    rw [div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne',mul_comm (binEntropy _)]
    exact h

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.log_volume_bounds
#print axioms Green51ShearErasureCodes.log_successor_rate
#print axioms Green51ShearErasureCodes.entropy_rate
