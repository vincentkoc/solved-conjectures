import Erdos66AbelConvolutionApproximation

/-! A uniform approximation for the squared series throughout each disc
whose inverse distance to the unit circle is at most a fixed multiple of N. -/

open AdditiveCombinatorics Filter Real Erdos66AbelSquareIdentity
  Erdos66GeometricErrorBudget Erdos66AbelConvolutionApproximation
open scoped Topology

namespace Erdos66UniformDiscLaw

noncomputable def scale (N : ℕ) := (N:ℝ)*log N

theorem scaled {A : Set ℕ} {c : ℝ}
    (law : Tendsto (fun n : ℕ => (sumRep A n:ℝ)/log n) atTop (𝓝 c)) {K η : ℝ}
    (kp : 0<K) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℂ, ‖z‖<1 → (1-‖z‖)⁻¹≤K*N →
      ‖series A z^2-(c*log N:ℝ)/(1-z)‖ ≤ η*scale N := by
  let e := η/(2*K)
  have epos : 0<e := div_pos ep (by positivity)
  have ek : e*K=η/2 := by dsimp [e];field_simp
  obtain ⟨E,Epos,env⟩ := envelope law epos
  let B := E*K+(|c|+e)*(5+K^2)
  have logs : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [logs.eventually_ge_atTop (2*B/η),eventually_ge_atTop (2:ℕ)] with N hl large
  intro z unit size
  have np : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have lp : 0≤log N := log_nonneg (by exact_mod_cast (by omega : 1≤N))
  have pos : 0<1-‖z‖ := sub_pos.mpr unit
  have invsq := pow_le_pow_left₀ (inv_nonneg.mpr pos.le) size 2
  have tail : ‖z‖/(1-‖z‖)^2/N ≤ K^2*N := by
    apply (div_le_iff₀ np).mpr
    calc
      _ = ‖z‖*((1-‖z‖)⁻¹)^2 := by rw [div_eq_mul_inv,inv_pow]
      _ ≤ ((1-‖z‖)⁻¹)^2 := mul_le_of_le_one_left (sq_nonneg _) unit.le
      _ ≤ _ := by nlinarith only [invsq]
  have a := mul_le_mul_of_nonneg_left size (show 0≤E+e*log N by positivity)
  have b := mul_le_mul_of_nonneg_left (add_le_add_left tail (5*(N:ℝ))) (show 0≤|c|+e by positivity)
  have bl : B ≤ (η/2)*log N := by linarith only [(div_le_iff₀ ep).mp hl]
  have total : (E+e*log N)/(1-‖z‖)+(|c|+e)*(5*N+‖z‖/(1-‖z‖)^2/N) ≤
      (B+(e*K)*log N)*N := by
    rw [div_eq_mul_inv]
    dsimp [B]
    linarith only [a,b]
  apply (finite A (by omega) epos.le env unit).trans (total.trans ?_)
  rw [ek]
  dsimp [scale]
  nlinarith only [mul_le_mul_of_nonneg_right bl np.le]

theorem moving {A : Set ℕ} {c : ℝ}
    (law : Tendsto (fun n : ℕ => (sumRep A n:ℝ)/log n) atTop (𝓝 c))
    {z : ℕ → ℂ} {K : ℝ} (kp : 0<K)
    (inside : ∀ᶠ N : ℕ in atTop, ‖z N‖<1 ∧ (1-‖z N‖)⁻¹≤K*N) :
    Tendsto (fun N => ‖series A (z N)^2-(c*log N:ℝ)/(1-z N)‖/scale N) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η ep
  filter_upwards [scaled law kp (half_pos ep),inside,eventually_ge_atTop (2:ℕ)] with N est hz large
  have sp : 0<scale N := mul_pos (by exact_mod_cast (by omega : 0<N))
    (log_pos (by exact_mod_cast (by omega : 1<N)))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (norm_nonneg _) sp.le),div_lt_iff₀ sp]
  exact (est _ hz.1 hz.2).trans_lt (mul_lt_mul_of_pos_right (half_lt_self ep) sp)

theorem modulus {A : Set ℕ} {c : ℝ}
    (law : Tendsto (fun n : ℕ => (sumRep A n:ℝ)/log n) atTop (𝓝 c))
    {z : ℕ → ℂ} {K : ℝ} (kp : 0<K)
    (inside : ∀ᶠ N : ℕ in atTop, ‖z N‖<1 ∧ (1-‖z N‖)⁻¹≤K*N) :
    Tendsto (fun N => (‖series A (z N)‖/sqrt (scale N))^2-|c| * ‖1-z N‖⁻¹/N) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (moving law kp inside)
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N large
  have np : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have lp : 0<log N := log_pos (by exact_mod_cast (by omega : 1<N))
  have sp : 0<scale N := mul_pos np lp
  have R := abs_norm_sub_norm_le (series A (z N)^2) (((c*log N:ℝ):ℂ)/(1-z N))
  have form : ‖((c*log N:ℝ):ℂ)/(1-z N)‖=|c| * log N*‖1-z N‖⁻¹ := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos lp,div_eq_mul_inv]
  rw [norm_pow,form] at R
  rw [Real.norm_eq_abs,div_pow,sq_sqrt sp.le]
  have eq : ‖series A (z N)‖^2/scale N-|c| * ‖1-z N‖⁻¹/N =
       (‖series A (z N)‖^2-|c| * log N*‖1-z N‖⁻¹)/scale N := by
    dsimp [scale];field_simp
  rw [eq,abs_div,abs_of_pos sp]
  exact div_le_div_of_nonneg_right R sp.le

end Erdos66UniformDiscLaw
