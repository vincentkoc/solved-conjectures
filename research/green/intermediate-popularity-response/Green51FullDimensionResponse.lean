import Green51MixedDensityResponse

/-! # A density-dependent popularity bound in every sufficiently large dimension -/

open scoped Pointwise

open Finset Filter Real Green50Downsets Green51MixedHamming Green53ParityThreshold
open scoped Classical Topology
namespace Green51DensityResponse

def data (n : ℕ) := n-address_width n

theorem split {n : ℕ} (big : 64 ≤ n) : n=data n+address_width n := by
  have := width_fit big
  unfold data;omega

theorem response_upper {n : ℕ} (big : 64 ≤ n) {ε : ℝ}
    (enough : (data n:ℝ)*Green51HammingCapacity.central (data n) ≤ ε*(2:ℝ)^address_width n) :
    2*(data n:ℝ)*(value n ε:ℝ)/(2:ℝ)^n ≤
      max 0 (1-ε/Green51HammingCapacity.central (data n))+(data n:ℝ)/(2:ℝ)^address_width n := by
  have fit := width_fit big
  have shape : data n=2*(data n/2-1)+2 := by unfold data address_width at *;omega
  have cap := capacity_square (by omega : 0 < n)
  have low : data n ≤ n := Nat.sub_le ..
  apply finite_upper (split big) shape (low.trans (le_trans (by nlinarith : n ≤ n*n) cap)) enough

noncomputable def normalized (n : ℕ) (ε : ℝ) := 2*n*(value n ε:ℝ)/(2:ℝ)^n

theorem data_fraction : Tendsto (fun n : ℕ => (data n:ℝ)/n) atTop (𝓝 1) := by
  apply (show Tendsto (fun n : ℕ => 1-(address_width n:ℝ)/n) atTop (𝓝 1) from
    by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub width_small).congr'
  filter_upwards [eventually_ge_atTop 64] with n big
  have eq : (n:ℝ)=(data n:ℝ)+address_width n := by exact_mod_cast split big
  have ne : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  field_simp [ne];linarith only [eq]

theorem rounding {n : ℕ} (hn : 0 < n) : (data n:ℝ)/(2:ℝ)^address_width n ≤ 1/(n:ℝ) := by
  have cap : (n:ℝ)*n ≤ (2:ℝ)^address_width n := by exact_mod_cast capacity_square hn
  have low : (data n:ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n (address_width n))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [cap,mul_le_mul_of_nonneg_right low (Nat.cast_nonneg n)]

theorem central_ratio {ε : ℕ→ℝ} {c : ℝ} (loss : Tendsto (fun n : ℕ => sqrt (n:ℝ)*ε n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => ε n/Green51HammingCapacity.central (data n)) atTop (𝓝 (c/(1/sqrt (2*π)))) := by
  have c0 : 0 < 1/sqrt (2*π) := by positivity
  have lim := loss.div root_central c0.ne'
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp [data]
  rw [mul_div_mul_left _ _ (sqrt_pos.mpr (by positivity : (0:ℝ) < n)).ne']

theorem upper_for_scaled_loss {ε : ℕ→ℝ} {c : ℝ} (pos : 0 < c)
    (loss : Tendsto (fun n : ℕ => sqrt (n:ℝ)*ε n) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, (data n:ℝ)*Green51HammingCapacity.central (data n) ≤ ε n*(2:ℝ)^address_width n := by
  have rat := central_ratio loss
  have lt := (show Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_lt rat (by positivity)
  filter_upwards [lt,eventually_ge_atTop 1] with n step hn
  have le := (rounding hn).trans step.le
  have cpos := Green51MiddleMass.central_pos (data n)
  rwa [div_le_div_iff₀ (by positivity) cpos] at le

end Green51DensityResponse

#print axioms Green51DensityResponse.data
#print axioms Green51DensityResponse.split
#print axioms Green51DensityResponse.response_upper
#print axioms Green51DensityResponse.normalized
#print axioms Green51DensityResponse.data_fraction
#print axioms Green51DensityResponse.rounding
#print axioms Green51DensityResponse.central_ratio
#print axioms Green51DensityResponse.upper_for_scaled_loss
