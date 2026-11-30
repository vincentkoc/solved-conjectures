import Green39SampledCentreFloor

/-! # Expected holes uniformly over centre maps at the square-root sample size -/

open Filter Topology Real Green39SampledCentreFloor Green39SampledHoleMeans
open scoped Classical

namespace Green39SampledCentreMeanLimit

theorem survival_limit (c h : ℕ) :
    Tendsto (survival c h) atTop (𝓝 (exp (-(c:ℝ)))) := by
  let F := fun v : ℝ => exp (-(h*v+(1-v)*c)/(1-v-h*v^2-2*c*v))
  have continuous : ContinuousAt F 0 := by dsimp [F]; fun_prop (disch := norm_num)
  have inv : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Pi.inv_def] using (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have val : F 0=exp (-(c:ℝ)) := by simp [F]
  rw [←val]
  apply (continuous.tendsto.comp inv).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  have nz : (k:ℝ)≠0 := by positivity
  change F (1/k)=survival c h k
  unfold F survival
  congr 1
  have num : -((h:ℝ)*(1/k)+(1-1/k)*c) = -(k*h+(k:ℝ)*(k-1)*c)/k^2 := by field_simp
  have den : 1-(1/(k:ℝ))-h*(1/(k:ℝ))^2-2*c*(1/(k:ℝ)) =
      (k^2-k-h-k*(2*c) : ℝ)/k^2 := by field_simp
  rw [num,den]
  field_simp

theorem uniform_mean_floor (c : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], k^2 ≤ Fintype.card G →
      ∀ F : Fin c → G ≃ G, exp (-(c:ℝ))-ε < meanHoles F k/Fintype.card G := by
  have inv : Tendsto (fun h : ℕ => 1/(h:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Pi.inv_def] using (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have hlim : Tendsto (fun h : ℕ => (1-(c:ℝ)/h)*exp (-(c:ℝ))) atTop (𝓝 (exp (-(c:ℝ)))) := by
    simpa only [div_eq_mul_inv,one_mul,mul_zero,sub_zero] using
      ((tendsto_const_nhds (x:=(1:ℝ))).sub (inv.const_mul (c:ℝ))).mul_const (exp (-(c:ℝ)))
  obtain ⟨h,hpos,hgood⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hlim.eventually_const_lt (sub_lt_self _ he))).exists
  have limit := (survival_limit c h).const_mul (1-(c:ℝ)/h)
  filter_upwards [limit.eventually_const_lt hgood,eventually_ge_atTop (h+2*c+3)] with k sk hk
  intro G _ _ order F
  have room : k+h+k*(2*c)<k^2 := by
    have strong := Nat.mul_le_mul_left k hk
    nlinarith [Nat.zero_le (k*h)]
  exact sk.trans_le (mean_floor F hpos room order)

#print axioms survival_limit
#print axioms uniform_mean_floor

end Green39SampledCentreMeanLimit
