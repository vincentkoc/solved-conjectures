import ThetaHardyPrimeExceptionFilter

/-! The signed hyperbola discrepancies vanish in the prime filter with a quantitative exception count. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyPrimeChargeLimits
open ThetaHardyFullCharge ThetaHardyMovingCharge ThetaHardyPrimeExceptionFilter ThetaHardyHeightScale
open ThetaPrimeDensity

theorem outside {t ε : ℝ} (ht : 1≤t) (he : 0<ε) : ∀ᶠ n in primes,¬exceptional t ε n := by
  change thin (fun n => ¬¬exceptional t ε n)
  exact mono (ThetaHardyMovingCharge.original ht he) (fun _ _ h => Classical.not_not.mp h)

theorem limits {t : ℝ} (ht : 1≤t) :
    Tendsto (fun p : ℕ => countCharge p (cap p t)/(√(p:ℝ)*log p)) primes (𝓝 0) ∧
    Tendsto (fun p : ℕ => massCharge p (cap p t)/(log p)^2) primes (𝓝 0) := by
  apply And.intro <;> apply Metric.tendsto_nhds.mpr <;> intro ε he
  all_goals
    filter_upwards [outside ht he,top.eventually_gt_atTop 1] with p go ph
    change 1<p at ph
    have lp := log_pos (show (1:ℝ)<p by exact_mod_cast ph)
    have rt := sqrt_pos.mpr (Nat.cast_pos.mpr (show 0<p by omega) : 0<(p:ℝ))
    have cnt := lt_of_not_ge (fun e => go (Or.inl e))
    have mass := lt_of_not_ge (fun e => go (Or.inr e))
    simp only [Real.dist_eq,sub_zero,abs_div]
  · rw [abs_of_pos (mul_pos rt lp),div_lt_iff₀ (mul_pos rt lp)]
    exact cnt.trans_eq (mul_assoc ..)
  · rw [abs_of_pos (sq_pos_of_pos lp),div_lt_iff₀ (sq_pos_of_pos lp)]
    exact mass

theorem exception_of_limit {f : ℕ → ℝ} {c : ℝ} (h : Tendsto f primes (𝓝 c)) {ε : ℝ} (he : 0<ε) :
    thin (fun p => ε≤|f p-c|) := by
  have hh := (Metric.tendsto_nhds.mp h) ε he
  change thin (fun p => ¬dist (f p) c<ε) at hh
  exact mono hh (fun p _ v => by simpa [Real.dist_eq] using v)

end Arxiv.«2501.03234».ThetaHardyPrimeChargeLimits
#print axioms Arxiv.«2501.03234».ThetaHardyPrimeChargeLimits.limits
#print axioms Arxiv.«2501.03234».ThetaHardyPrimeChargeLimits.exception_of_limit
