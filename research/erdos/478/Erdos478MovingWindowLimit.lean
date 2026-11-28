import Erdos478UniformWindowImages

/-! # Asymptotically full images along moving factorial windows -/
namespace Erdos478.PrimeSpacing
open Filter Topology Real Finset LocalSpacing WindowAverage
open scoped Classical
noncomputable section

private theorem image_upper (p a H : ℕ) : (windowValues p a H).card≤H+1 := by
  apply card_image_le.trans
  rw [Nat.card_Icc];omega

/-- At a prime satisfying the uniform moment estimate the loss proportion
is bounded by the cube-root-scale expression at this exact span. -/
theorem relative_image_lower {p a H : ℕ} {c : ℝ} (hp : p.Prime) (good : AllWindowMoments c p)
    (ha : 1≤a) (endpt : a+H<p) :
    1-1/((H:ℝ)+1)-sqrt (2*(H:ℝ)^3*(log p)^c/p) ≤
      ((windowValues p a H).card:ℝ)/((H:ℝ)+1) := by
  let δ := sqrt (2*(H:ℝ)^3*(log p)^c/p)
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr hp.pos
  have lp : 0≤log (p:ℝ) := log_nonneg (by exact_mod_cast hp.one_le)
  have cost : 2*(H:ℝ)^3*(log p)^c≤p*δ^2 := by
    dsimp [δ];rw [sq_sqrt (by positivity)]
    field_simp
    exact le_rfl
  have bound := window_image_tolerance hp good ha endpt (sqrt_nonneg _) cost
  have hh : 0<(H:ℝ)+1 := by positivity
  apply (le_div_iff₀ hh).mpr
  change (1-1/((H:ℝ)+1)-δ)*((H:ℝ)+1)≤_
  have id : (1-1/((H:ℝ)+1)-δ)*((H:ℝ)+1)=(H:ℝ)-H*δ-δ := by field_simp;ring
  rw [id]
  linarith only [bound,sqrt_nonneg (2*(H:ℝ)^3*(log p)^c/p)]

/-- The quantifier over starting indices is uniform. The span may approach
the cube-root scale with a logarithmic saving rather than a fixed power gap. -/
theorem moving_window_limit (P A H : ℕ → ℕ) (c : ℝ)
    (law : ∀ᶠ n in atTop, (P n).Prime ∧ AllWindowMoments c (P n) ∧ 1≤A n ∧ A n+H n<P n)
    (wide : Tendsto H atTop atTop)
    (scale : Tendsto (fun n => (H n:ℝ)^3*(log (P n))^c/P n) atTop (𝓝 0)) :
    Tendsto (fun n => ((windowValues (P n) (A n) (H n)).card:ℝ)/((H n:ℝ)+1)) atTop (𝓝 1) := by
  have grows : Tendsto (fun n => (H n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp wide
  have shift : Tendsto (fun n => (H n:ℝ)+1) atTop atTop := grows.atTop_add (tendsto_const_nhds (x:=1))
  have inv : Tendsto (fun n => 1/((H n:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop shift
  have radial : Tendsto (fun n => sqrt (2*(H n:ℝ)^3*(log (P n))^c/P n)) atTop (𝓝 0) := by
    have t := (Real.continuous_sqrt.tendsto _).comp (scale.const_mul 2)
    simpa only [Function.comp_def,mul_zero,sqrt_zero,mul_div_assoc,mul_assoc] using t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using (tendsto_const_nhds.sub inv).sub radial) tendsto_const_nhds
  · filter_upwards [law] with n h
    exact relative_image_lower h.1 h.2.1 h.2.2.1 h.2.2.2
  · apply Eventually.of_forall
    intro n
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast image_upper (P n) (A n) (H n)

#print axioms relative_image_lower
#print axioms moving_window_limit
end
end Erdos478.PrimeSpacing
