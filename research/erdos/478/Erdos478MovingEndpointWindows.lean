import Erdos478CalibratedWindowLoss

/-! Convergence of the actual factorial images on calibrated moving windows. -/
namespace Erdos478.EndpointSpacing
open Real Filter Topology LocalSpacing WindowAverage
noncomputable section

private theorem window_card_le (p a h : ℕ) : (windowValues p a h).card≤h+1 := by
  apply Finset.card_image_le.trans
  rw [Nat.card_Icc];omega

theorem moving_window_image (c : ℝ) (P A H : ℕ → ℕ) (T : ℕ → ℝ)
    (valid : ∀ᶠ n in atTop, (P n).Prime ∧ GridGood c (P n) ∧ 1≤A n ∧ A n+H n<P n ∧
      1≤T n ∧ T n≤P n ∧ (T n)^5*(log (P n))^c≤P n)
    (wide : Tendsto H atTop atTop) (boxes : Tendsto T atTop atTop)
    (scale : Tendsto (fun n => (H n:ℝ)/(T n)^2) atTop (𝓝 0)) :
    Tendsto (fun n => ((windowValues (P n) (A n) (H n)).card:ℝ)/((H n:ℝ)+1))
      atTop (𝓝 1) := by
  have span := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp wide
  have denom : Tendsto (fun n => (H n:ℝ)+1) atTop atTop := span.atTop_add (tendsto_const_nhds (x:=1))
  have inv : Tendsto (fun n => 1/((H n:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop denom
  have w : Tendsto (fun n => 8/T n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop boxes
  have err := (inv.add w).add (scale.const_mul 20)
  simp only [mul_zero,add_zero] at err
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub err) tendsto_const_nhds
  · filter_upwards [valid,wide.eventually_ge_atTop 1] with n hn hn'
    obtain ⟨hp,g,ha,endpt,lo,hi,cal⟩ := hn
    have f := relative_loss hp g ha endpt hn' lo hi cal
    have upper : (windowValues (P n) (A n) (H n)).card≤H n+1 := window_card_le ..
    have sum : loss (P n) (A n) (H n)+(windowValues (P n) (A n) (H n)).card=H n+1 := Nat.sub_add_cancel upper
    have cast : (loss (P n) (A n) (H n):ℝ)+((windowValues (P n) (A n) (H n)).card:ℝ)=(H n:ℝ)+1 := by exact_mod_cast sum
    have den : (H n:ℝ)+1≠0 := by positivity
    have total : (loss (P n) (A n) (H n):ℝ)/((H n:ℝ)+1)+
        ((windowValues (P n) (A n) (H n)).card:ℝ)/((H n:ℝ)+1)=1 := by rw [←add_div,cast,div_self den]
    rw [mul_div_assoc 20] at f
    linarith only [f,total]
  · apply Eventually.of_forall
    intro n
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast window_card_le (P n) (A n) (H n)

#print axioms moving_window_image
end
end Erdos478.EndpointSpacing
