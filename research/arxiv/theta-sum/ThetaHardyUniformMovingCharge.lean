import ThetaHardyUniformCutoffMaximum
import ThetaHardyPowerHeightAxis

/-! Uniformly controlled signed label charge with its exact moving logarithmic main term. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyUniformMovingCharge
open ThetaHardyPrimeExceptionFilter ThetaHardyLabelMoment ThetaHardyFullCharge ThetaHardySignedTailMesh

theorem remainder {l : Filter ℕ} (lpr : l≤primes) {H : ℕ → ℕ} {B : ℝ} (b : 0<B)
    (cap : ∀ᶠ p : ℕ in l,(H p:ℝ)≤B*√(p:ℝ)) :
    Tendsto (fun p : ℕ => weighted (H p) (H p) p/log p) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  have good : ∀ᶠ p : ℕ in primes,¬ThetaHardyUniformCutoffMaximum.exceptional B ε p :=
    show thin (fun p => ¬¬ThetaHardyUniformCutoffMaximum.exceptional B ε p) from
      mono (ThetaHardyUniformCutoffMaximum.original b e) (fun _ _ h => Classical.not_not.mp h)
  filter_upwards [good.filter_mono lpr,odd.filter_mono lpr,cap] with p no pr c
  have lp := log_pos (show (1:ℝ)<p by exact_mod_cast pr.1.one_lt)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos lp,div_lt_iff₀ lp]
  exact lt_of_not_ge fun high => no ⟨H p,c,high⟩

theorem original {l : Filter ℕ} (lpr : l≤primes) {H : ℕ → ℕ} (G : Tendsto H l atTop)
    {B : ℝ} (b : 0<B) (cap : ∀ᶠ p : ℕ in l,(H p:ℝ)≤B*√(p:ℝ)) :
    Tendsto (fun p : ℕ => (massCharge p (H p)-log (H p:ℝ)/2)/log p) l (𝓝 0) := by
  have P := top.mono_left lpr
  have D := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp P)
  have L := ((ThetaHardyPowerHeightAxis.centered.comp G).div_atTop D).add (remainder lpr b cap)
  rw [add_zero] at L
  apply L.congr
  intro p
  change (axisWeight (H p)-log (H p:ℝ)/2)/log (p:ℝ)+weighted (H p) (H p) p/log p=_
  rw [mass_eq,←add_div]
  congr 1
  unfold axisWeight
  ring

end Arxiv.«2501.03234».ThetaHardyUniformMovingCharge
#print axioms Arxiv.«2501.03234».ThetaHardyUniformMovingCharge.original
