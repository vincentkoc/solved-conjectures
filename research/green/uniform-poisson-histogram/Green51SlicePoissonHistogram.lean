import Green51SliceEventComparison
import Green51SliceExponentialTails

/-! # A Poisson law for the empirical representation histogram of a uniform subset -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51UniformSliceConcentration
namespace Green51SlicePoissonHistogram
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

theorem eventual_budget (d s : ℕ→ℕ) {lam : ℝ}
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) :
    ∀ᶠ k in atTop, (s k:ℝ)^2≤(2*(lam+1))*(2:ℝ)^(d k) := by
  filter_upwards [mass.eventually (gt_mem_nhds (show lam<lam+1 by linarith))] with k hk
  have pos : 0<2*(2:ℝ)^(d k) := by positivity
  have b := (div_lt_iff₀ pos).mp hk
  linarith only [b]

theorem exponential_rate (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop, s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) {ε : ℝ} (ep : 0<ε) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ k in atTop,
      ((atypical (d k) (s k) lam ε).card:ℝ)/((2^(d k)).choose (s k):ℝ)≤
      C*exp (-c*((2:ℝ)^(d k)/(s k:ℝ))) := by
  obtain ⟨δ,dp,transfer⟩ := comparison_event d s gd gs room hl mass ep
  let K := 2*(lam+1)
  have kp : 0<K := by dsimp [K];linarith
  let η := min 1 (δ/(2*K))
  have hp : 0<η := lt_min (by norm_num) (by positivity)
  have small : 2*η*K≤δ := by
    have h := (le_div_iff₀ (show 0<2*K by positivity)).mp (min_le_right 1 (δ/(2*K)))
    dsimp only [η];linarith only [h]
  obtain ⟨H,hH⟩ := exists_nat_ge (K/δ)
  have cut : K≤δ*H := by simpa [mul_comm] using (div_le_iff₀ dp).mp hH
  refine ⟨η*δ/2,2*((H+1:ℕ):ℝ),by positivity,by positivity,?_⟩
  filter_upwards [transfer,room,eventual_budget d s mass,(tendsto_atTop.mp gs) 1] with k sub rk sz sp
  have r : s k≤Fintype.card (Cube (d k)) := by simpa [Cube] using rk
  have size : (s k:ℝ)^2≤K*(Fintype.card (Cube (d k)):ℝ) := by simpa [Cube,K] using sz
  have b := exponential_all r dp sp hp (min_le_left ..) small size cut
  have total := div_le_div_of_nonneg_right (show ((atypical (d k) (s k) lam ε).card:ℝ)≤
    (full_failures (d k) (s k) (δ*(2:ℝ)^(d k))).card by exact_mod_cast card_le_card sub)
    (show (0:ℝ)≤((2^(d k)).choose (s k):ℝ) by positivity)
  apply total.trans
  have sc : -(η*δ*(2:ℝ)^(d k))/(2*s k)=-(η*δ/2)*((2:ℝ)^(d k)/s k) := by ring
  simpa [Cube,Green51UniformSliceSpectrum.slice_card,sc] using b

theorem original (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop, s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun k => ((atypical (d k) (s k) lam ε).card:ℝ)/((2^(d k)).choose (s k):ℝ)) atTop (𝓝 0) := by
  obtain ⟨c,C,cp,_,bound⟩ := exponential_rate d s gd gs room hl mass ep
  have gs' : Tendsto (fun k => (s k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp gs
  let K := 2*(lam+1)
  have kp : 0<K := by dsimp [K];linarith
  have lower : Tendsto (fun k => (s k:ℝ)/K) atTop atTop :=
    gs'.atTop_div_const kp
  have big : Tendsto (fun k => (2:ℝ)^(d k)/(s k:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ lower
    filter_upwards [eventual_budget d s mass,(tendsto_atTop.mp gs) 1] with k h sp
    rw [div_le_div_iff₀ kp (show (0:ℝ)< s k by exact_mod_cast sp)]
    dsimp [K];nlinarith only [h]
  have dec := Real.tendsto_exp_atBot.comp (big.const_mul_atTop_of_neg (neg_lt_zero.mpr cp))
  have lim := dec.const_mul C
  rw [mul_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim _ bound
  exact Eventually.of_forall fun k => by positivity

end Green51SlicePoissonHistogram

#print axioms Green51SlicePoissonHistogram.eventual_budget
#print axioms Green51SlicePoissonHistogram.exponential_rate
#print axioms Green51SlicePoissonHistogram.original
